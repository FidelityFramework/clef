module ClefCompilerService.MultiFileSymbols

open System
open System.Runtime.CompilerServices
open System.Runtime.InteropServices
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgTypes

/// Symbol category stored in the zero-alloc UTF-8 symbol table.
module SymKind =
    let [<Literal>] Value      = 0uy
    let [<Literal>] Type       = 1uy
    let [<Literal>] Module     = 2uy
    let [<Literal>] UnionCase  = 3uy
    let [<Literal>] Field      = 4uy
    let [<Literal>] Measure    = 5uy
    let [<Literal>] Intrinsic  = 6uy

/// Flat 32-byte symbol entry indexing directly into source UTF-8 bytes (zero string allocations!).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type SymEntry =
    val Hash: uint64
    val FileIdx: int         // -1 for built-in intrinsics (bytes stored in BuiltinPool)
    val ByteStart: int
    val ByteLen: int
    val GlobalNodeId: int    // Global NodeId in PhgRevision (-1 for intrinsics)
    val TypeId: int          // Inferred/assigned TypeId in PhgTypeStore
    val GenLevel: int        // Generalization scope level (for HM Instantiate)
    val ScopeOrOwner: int    // Enclosing module symbol ID (-1 for top-level/local)
    val PrevInBucket: int
    val BucketIdx: int
    val Kind: byte
    val Flags: byte          // bit 0 = isMutable, bit 1 = isRec, bit 2 = isPrivate
    new(hash, fileIdx, byteStart, byteLen, globalNodeId, typeId, genLevel, scopeOrOwner, prevInBucket, bucketIdx, kind, flags) =
        { Hash = hash; FileIdx = fileIdx; ByteStart = byteStart; ByteLen = byteLen
          GlobalNodeId = globalNodeId; TypeId = typeId; GenLevel = genLevel
          ScopeOrOwner = scopeOrOwner; PrevInBucket = prevInBucket; BucketIdx = bucketIdx
          Kind = kind; Flags = flags }

/// Zero-allocation UTF-8 chained hash table with O(1) scope push/pop undo marks.
/// Supports both lexical scopes (undoable on scope exit) and cross-file module/type/member exports.
[<Sealed>]
type SymbolTable(?bucketPower: int, ?entryCap: int) =
    let bSize = 1 <<< (defaultArg bucketPower 12) // 4096 buckets (16 KiB, fits in L1!)
    let bMask = bSize - 1
    let buckets = Array.create bSize -1
    let mutable entries = GC.AllocateUninitializedArray<SymEntry>(defaultArg entryCap 1024)
    let mutable count = 0

    // Contiguous byte pool for pre-interned built-in intrinsic names (allocated once per workspace!)
    let mutable builtinBytes = GC.AllocateUninitializedArray<byte> 1024
    let mutable builtinLen = 0

    // Active file source buffers for zero-copy UTF-8 span equality checks
    let mutable fileSources : byte[][] = Array.empty

    member _.Count = count
    member _.Entries = entries

    member _.SetFileSources(sources: byte[][]) =
        fileSources <- sources

    /// Reset all symbols in O(count) without re-allocating the bucket array!
    member _.Reset() =
        while count > 0 do
            count <- count - 1
            let e = entries.[count]
            buckets.[e.BucketIdx] <- e.PrevInBucket
        builtinLen <- 0

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member private _.GrowEntries(need: int) =
        let mutable cap = max 512 (entries.Length * 2)
        while cap < need do cap <- cap * 2
        let next = GC.AllocateUninitializedArray<SymEntry> cap
        Array.Copy(entries, 0, next, 0, count)
        entries <- next

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member private _.GrowBuiltins(need: int) =
        let mutable cap = max 1024 (builtinBytes.Length * 2)
        while cap < need do cap <- cap * 2
        let next = GC.AllocateUninitializedArray<byte> cap
        Buffer.BlockCopy(builtinBytes, 0, next, 0, builtinLen)
        builtinBytes <- next

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member private _.GetNameSpan(e: inref<SymEntry>) : ReadOnlySpan<byte> =
        if e.FileIdx < 0 then ReadOnlySpan<byte>(builtinBytes, e.ByteStart, e.ByteLen)
        else ReadOnlySpan<byte>(fileSources.[e.FileIdx], e.ByteStart, e.ByteLen)

    /// Register a UTF-8 builtin/intrinsic name with its TypeId.
    member this.AddBuiltin(name: byte[], kind: byte, typeId: int, genLevel: int) : int =
        let s = builtinLen
        if s + name.Length > builtinBytes.Length then this.GrowBuiltins(s + name.Length)
        Buffer.BlockCopy(name, 0, builtinBytes, s, name.Length)
        builtinLen <- s + name.Length
        let h = hashBytes64 (ReadOnlySpan<byte>(name, 0, name.Length))
        let bi = int h &&& bMask
        let prev = buckets.[bi]
        let id = count
        if id >= entries.Length then this.GrowEntries(id + 1)
        entries.[id] <- SymEntry(h, -1, s, name.Length, -1, typeId, genLevel, -1, prev, bi, kind, 0uy)
        buckets.[bi] <- id
        count <- id + 1
        id

    /// Register a source-backed symbol directly from `(fileIdx, byteStart, byteLen)` with zero string allocation!
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.Add(fileIdx: int, byteStart: int, byteLen: int, globalNodeId: int, typeId: int, genLevel: int, scopeOrOwner: int, kind: byte, flags: byte) : int =
        let span = ReadOnlySpan<byte>(fileSources.[fileIdx], byteStart, byteLen)
        let h = hashBytes64 span
        let bi = int h &&& bMask
        let prev = buckets.[bi]
        let id = count
        if id >= entries.Length then this.GrowEntries(id + 1)
        entries.[id] <- SymEntry(h, fileIdx, byteStart, byteLen, globalNodeId, typeId, genLevel, scopeOrOwner, prev, bi, kind, flags)
        buckets.[bi] <- id
        count <- id + 1
        id

    /// Update the TypeId / GenLevel of an existing symbol in place (used after generalizing `let rec`).
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.UpdateType(symId: int, typeId: int, genLevel: int) =
        if symId >= 0 && symId < count then
            let e = entries.[symId]
            entries.[symId] <- SymEntry(e.Hash, e.FileIdx, e.ByteStart, e.ByteLen, e.GlobalNodeId, typeId, genLevel, e.ScopeOrOwner, e.PrevInBucket, e.BucketIdx, e.Kind, e.Flags)

    /// O(1) scope mark for undoable lexical scopes.
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.Mark() : int = count

    /// O(defs-in-scope) undo of every lexical symbol added since `mark`.
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.PopTo(mark: int) =
        while count > mark do
            count <- count - 1
            let e = entries.[count]
            buckets.[e.BucketIdx] <- e.PrevInBucket

    /// Zero-allocation lookup by UTF-8 byte span (returns nearest in-scope matching symbol ID, or -1).
    member this.TryFind(name: ReadOnlySpan<byte>, kindFilter: byte) : int =
        if name.Length = 0 then -1
        else
            let h = hashBytes64 name
            let mutable slot = buckets.[int h &&& bMask]
            let mutable found = -1
            while slot >= 0 && found < 0 do
                let e = entries.[slot]
                if e.Hash = h && e.ByteLen = name.Length &&
                   (kindFilter = 255uy || e.Kind = kindFilter) &&
                   this.GetNameSpan(&entries.[slot]).SequenceEqual(name) then
                    found <- slot
                else
                    slot <- e.PrevInBucket
            found

    /// Continue walking the same hash bucket after `prevSlot` for overloaded/shadowed symbols (e.g. record fields).
    member this.TryFindNext(prevSlot: int, name: ReadOnlySpan<byte>, kindFilter: byte) : int =
        if prevSlot < 0 || name.Length = 0 then -1
        else
            let h = entries.[prevSlot].Hash
            let mutable slot = entries.[prevSlot].PrevInBucket
            let mutable found = -1
            while slot >= 0 && found < 0 do
                let e = entries.[slot]
                if e.Hash = h && e.ByteLen = name.Length &&
                   (kindFilter = 255uy || e.Kind = kindFilter) &&
                   this.GetNameSpan(&entries.[slot]).SequenceEqual(name) then
                    found <- slot
                else
                    slot <- e.PrevInBucket
            found

    /// Zero-allocation lookup of a member/binding owned by a specific module or record symbol ID with optional kind filter.
    member this.TryFindOwned(ownerSymId: int, name: ReadOnlySpan<byte>, kindFilter: byte) : int =
        if name.Length = 0 then -1
        else
            let h = hashBytes64 name
            let mutable slot = buckets.[int h &&& bMask]
            let mutable found = -1
            while slot >= 0 && found < 0 do
                let e = entries.[slot]
                if e.Hash = h && e.ScopeOrOwner = ownerSymId && e.ByteLen = name.Length &&
                   (kindFilter = 255uy || e.Kind = kindFilter) &&
                   this.GetNameSpan(&entries.[slot]).SequenceEqual(name) then
                    found <- slot
                else
                    slot <- e.PrevInBucket
            found

    /// Zero-allocation lookup of a member/binding owned by a specific module or record symbol ID.
    member this.TryFindOwned(ownerSymId: int, name: ReadOnlySpan<byte>) : int =
        this.TryFindOwned(ownerSymId, name, 255uy)

    /// Lookup by token in a ParseArena (strips backticks ` ``id`` ` automatically, zero allocation!).
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.TryFindTok(a: inref<ParseArena>, tokIdx: int, kindFilter: byte) : int =
        if tokIdx < 0 || tokIdx >= a.TokenCount then -1
        else
            let t = a.Tokens.[tokIdx]
            let mutable s = t.Start
            let mutable l = t.Length
            if l >= 4 && a.Source.[s] = '`'B && a.Source.[s + 1] = '`'B then
                s <- s + 2; l <- l - 4
            this.TryFind(ReadOnlySpan<byte>(a.Source, s, l), kindFilter)
