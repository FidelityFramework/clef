module ClefCompilerService.NativeTypeChecker

open System
open System.Runtime.CompilerServices
open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds
open ClefArena.ArenaBuilder
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgCsrGraph
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.MultiFileSymbols

/// Pooled reusable workspace for ClefCompilerService (near-zero allocation per check!).
/// Pre-interns the Clef + NTU prelude once in its constructor and resets in O(userSymbols) per check.
[<Sealed>]
type CompilerWorkspace(?initialNodes: int) =
    let initN = max 512 (defaultArg initialNodes 2048)
    let bucketPower = if initN > 32768 then 15 elif initN > 8192 then 14 else 12
    let mutable arenaWsOpt : ArenaWorkspace option = None
    let revWs = PhgRevisionWorkspace(initN)
    let syms = SymbolTable(bucketPower, max 2048 (initN >>> 3))

    let mutable diags = GC.AllocateUninitializedArray<CompilerDiag> 64
    let mutable diagCount = 0
    let mutable hasErrors = false

    let mutable fileNodeBases = GC.AllocateUninitializedArray<int> 16
    let mutable fileNodeCounts = GC.AllocateUninitializedArray<int> 16
    let mutable rootNodes = GC.AllocateUninitializedArray<int> 16
    let mutable fileSources : byte[][] = Array.zeroCreate 16
    let singleArenaBuf : ParseArena[] = Array.zeroCreate 1
    let singleNameBuf : string[] = Array.zeroCreate 1

    // Reusable scratch stacks for iterative flattening, tuple/arg assembly, SIMD lane filters, and closure slots
    let mutable scratchInts = GC.AllocateUninitializedArray<int> 1024
    let mutable chainStack = GC.AllocateUninitializedArray<int> 1024
    let mutable workQueue = GC.AllocateUninitializedArray<int> 1024
    let mutable simdScratch = GC.AllocateUninitializedArray<int>(min initN 4096)
    let mutable simdScratch2 = GC.AllocateUninitializedArray<int>(min initN 4096)
    let mutable passInt0 = GC.AllocateUninitializedArray<int>(min initN 2048)
    let mutable passInt1 = GC.AllocateUninitializedArray<int>(min initN 2048)
    let mutable passInt2 = GC.AllocateUninitializedArray<int>(min initN 2048)
    let mutable passInt3 = GC.AllocateUninitializedArray<int>(min initN 2048)
    let mutable passInt4 = GC.AllocateUninitializedArray<int>(min initN 2048)
    let mutable passInt5 = GC.AllocateUninitializedArray<int>(min initN 2048)
    let mutable passBool0 = GC.AllocateUninitializedArray<bool>(min initN 2048)
    let mutable passBool1 = GC.AllocateUninitializedArray<bool>(min initN 2048)
    let mutable passBool2 = GC.AllocateUninitializedArray<bool>(min initN 2048)
    let mutable passBool3 = GC.AllocateUninitializedArray<bool>(min initN 2048)
    let mutable passBool4 = GC.AllocateUninitializedArray<bool>(min initN 2048)
    let mutable passBool5 = GC.AllocateUninitializedArray<bool>(min initN 2048)
    let mutable passBool6 = GC.AllocateUninitializedArray<bool>(min initN 2048)
    let mutable passBool7 = GC.AllocateUninitializedArray<bool>(min initN 2048)
    let mutable passLong0 = GC.AllocateUninitializedArray<int64>(min initN 2048)
    let mutable passLong1 = GC.AllocateUninitializedArray<int64>(min initN 2048)
    let passCallArgBuf = Array.zeroCreate<int> 32
    let passList0 = ResizeArray<int>(128)
    let passDictIntInt0 = System.Collections.Generic.Dictionary<int, int>(32)
    let passDictStrInt0 = System.Collections.Generic.Dictionary<string, int>(32, StringComparer.Ordinal)
    let passDictStrBool0 = System.Collections.Generic.Dictionary<string, bool>(32, StringComparer.Ordinal)
    let mutable convertApps = GC.AllocateUninitializedArray<int> 64
    let mutable convertAppCount = 0
    let mutable capNodesScratch = GC.AllocateUninitializedArray<int> 64
    let mutable capTypesScratch = GC.AllocateUninitializedArray<int> 64
    let mutable capMutScratch = GC.AllocateUninitializedArray<byte> 64
    let mutable capSeenBits = Array.zeroCreate<uint64> (Bitset.wordCount initN)
    let mutable openedMods = GC.AllocateUninitializedArray<int> 64
    let mutable openedModCount = 0

    let mutable revisionId = 0L

    // Pre-intern Clef / pure NTU prelude types & polymorphic intrinsics ONCE per workspace!
    let preludeSymCount, preludeTypeCount, preludeArgCount, regionTypeSym, placedArrayTypeSym, readOnlyTyId, writeOnlyTyId, readWriteTyId =
        let ts = revWs.Types
        let inline addTy (name: byte[]) (tyId: int) =
            syms.AddBuiltin(name, SymKind.Type, tyId, 0) |> ignore
        let inline addPhantomTy (name: byte[]) =
            let symId = syms.AddBuiltin(name, SymKind.Type, PrimType.Unknown, 0)
            let tyId = ts.MakeNamed(PhgTypeKind.NamedApp, symId, 0)
            syms.UpdateType(symId, tyId, 0)
            symId, tyId
        let inline addVal (name: byte[]) (tyId: int) =
            syms.AddBuiltin(name, SymKind.Intrinsic, tyId, 0) |> ignore
        let inline addCtor (name: byte[]) (tyId: int) =
            syms.AddBuiltin(name, SymKind.UnionCase, tyId, 0) |> ignore
        let inline addMod (name: byte[]) =
            syms.AddBuiltin(name, SymKind.Module, PrimType.Unit, 0) |> ignore

        // Pure NTU Primitive Types (`spec/ntu-types.md` §2.2, §4, §9.1: zero width-named numeric types!)
        addTy "unit"B PrimType.Unit
        addTy "bool"B PrimType.Bool
        addTy "char"B PrimType.Char
        addTy "string"B PrimType.String
        addTy "int"B PrimType.Int
        addTy "float"B PrimType.Float64
        addTy "decimal"B PrimType.Decimal
        addTy "void"B PrimType.Void
        addTy "obj"B PrimType.Unknown
        addTy "exn"B PrimType.Unknown

        // Clef Memory-Space / Access-Mode / Region phantom types (Ptr surface retired!)
        let regionTypeSym, _ = addPhantomTy "Region"B
        let placedArrayTypeSym, _ = addPhantomTy "__placed_array"B
        addPhantomTy "Stack"B |> ignore
        addPhantomTy "Sram"B |> ignore
        addPhantomTy "Flash"B |> ignore
        addPhantomTy "Peripheral"B |> ignore
        addPhantomTy "Heap"B |> ignore
        let _, readOnlyTyId = addPhantomTy "ReadOnly"B
        let _, writeOnlyTyId = addPhantomTy "WriteOnly"B
        let _, readWriteTyId = addPhantomTy "ReadWrite"B

        // Polymorphic Prelude Constructors & Functions (generalized at level 0, TypeVars at level 1!)
        let a0 = ts.FreshVar(1)
        let b0 = ts.FreshVar(1)
        let optA = ts.MakeUnary(PhgTypeKind.Option, a0, 0)
        addCtor "Some"B (ts.MakeFun(a0, optA))
        addCtor "None"B optA

        let a1 = ts.FreshVar(1)
        let b1 = ts.FreshVar(1)
        let resAB = ts.MakeResult(a1, b1)
        addCtor "Ok"B (ts.MakeFun(a1, resAB))
        addCtor "Error"B (ts.MakeFun(b1, resAB))

        let a2 = ts.FreshVar(1)
        addVal "id"B (ts.MakeFun(a2, a2))

        let a3 = ts.FreshVar(1)
        addVal "ignore"B (ts.MakeFun(a3, PrimType.Unit))

        let a4 = ts.FreshVar(1)
        let b4 = ts.FreshVar(1)
        let pairAB = ts.MakeTuple(ReadOnlySpan<int>([| a4; b4 |]))
        addVal "fst"B (ts.MakeFun(pairAB, a4))
        addVal "snd"B (ts.MakeFun(pairAB, b4))

        addVal "not"B (ts.MakeFun(PrimType.Bool, PrimType.Bool))

        let a5 = ts.FreshVar(1)
        addVal "abs"B (ts.MakeFun(a5, a5))
        addVal "sign"B (ts.MakeFun(a5, PrimType.Int))
        addVal "floor"B (ts.MakeFun(a5, a5))
        addVal "ceiling"B (ts.MakeFun(a5, a5))
        addVal "round"B (ts.MakeFun(a5, a5))
        addVal "truncate"B (ts.MakeFun(a5, PrimType.Int))
        let aSqrt = ts.FreshVar(1)
        addVal "sqrt"B (ts.MakeFun(aSqrt, ts.FreshVar(1)))
        let aAtan = ts.FreshVar(1)
        addVal "atan2"B (ts.MakeFun(aAtan, ts.MakeFun(aAtan, PrimType.Float64)))

        let a6 = ts.FreshVar(1)
        addVal "min"B (ts.MakeFun(a6, ts.MakeFun(a6, a6)))
        addVal "max"B (ts.MakeFun(a6, ts.MakeFun(a6, a6)))
        addVal "clamp"B (ts.MakeFun(a6, ts.MakeFun(a6, ts.MakeFun(a6, a6))))

        let a7 = ts.FreshVar(1)
        addVal "failwith"B (ts.MakeFun(PrimType.String, a7))
        addVal "invalidOp"B (ts.MakeFun(PrimType.String, a7))
        addVal "invalidArg"B (ts.MakeFun(PrimType.String, ts.MakeFun(PrimType.String, a7)))

        let a8 = ts.FreshVar(1)
        addVal "string"B (ts.MakeFun(a8, PrimType.String))
        addVal "int"B (ts.MakeFun(a8, PrimType.Int))
        addVal "float"B (ts.MakeFun(a8, PrimType.Float64))
        addVal "decimal"B (ts.MakeFun(a8, PrimType.Decimal))
        addVal "char"B (ts.MakeFun(a8, PrimType.Char))
        addVal "sizeof"B PrimType.Int
        addVal "box"B (ts.MakeFun(a8, PrimType.Unknown))
        addVal "unbox"B (ts.MakeFun(PrimType.Unknown, a8))
        addVal "ref"B (ts.MakeFun(a8, a8))
        addVal "incr"B (ts.MakeFun(PrimType.Int, PrimType.Unit))
        addVal "decr"B (ts.MakeFun(PrimType.Int, PrimType.Unit))

        // Print/format & Clef Console intrinsics
        let aFmt = ts.FreshVar(1)
        addVal "printfn"B (ts.MakeFun(PrimType.String, aFmt))
        addVal "printf"B (ts.MakeFun(PrimType.String, aFmt))
        addVal "eprintfn"B (ts.MakeFun(PrimType.String, aFmt))
        addVal "sprintf"B (ts.MakeFun(PrimType.String, aFmt))
        addVal "writeLine"B (ts.MakeFun(PrimType.String, PrimType.Unit))
        addVal "write"B (ts.MakeFun(PrimType.String, PrimType.Unit))

        // Common standard / Fidelity / 27 Clef intrinsic modules
        addMod "Sys"B
        addMod "NativeDefault"B
        addMod "Option"B
        addMod "Result"B
        addMod "List"B
        addMod "Array"B
        addMod "Seq"B
        addMod "SeqEnumerator"B
        addMod "Map"B
        addMod "Set"B
        addMod "String"B
        addMod "Math"B
        addMod "Unchecked"B
        addMod "Operators"B
        addMod "Parse"B
        addMod "Format"B
        addMod "Convert"B
        addMod "Crypto"B
        addMod "Bits"B
        addMod "DateTime"B
        addMod "TimeSpan"B
        addMod "FnPtr"B
        addMod "Mmio"B
        addMod "BorrowedView"B
        addMod "ReadOnlyView"B
        addMod "View"B
        addMod "Clifford"B
        addMod "Lazy"B
        addMod "Arena"B
        addMod "Region"B
        addMod "Console"B
        addMod "Environment"B
        addMod "System"B
        addMod "Fidelity"B
        addMod "Platform"B
        addMod "Span"B
        addMod "ReadOnlySpan"B
        addMod "MemoryMarshal"B
        addMod "BitOperations"B
        addMod "Vector128"B
        addMod "Vector256"B
        addMod "Signal"B
        addMod "Memo"B
        addMod "Incremental"B
        addMod "Effect"B
        addMod "Store"B
        addMod "Batch"B
        addMod "Untrack"B
        addMod "Owner"B
        addMod "AsyncSource"B
        addMod "Boundary"B
        addMod "MemoTable"B
        addMod "Ranvier"B
        addMod "Atomic"B
        addMod "Cryptography"B

        syms.Count, ts.Count, ts.ArgCount, regionTypeSym, placedArrayTypeSym, readOnlyTyId, writeOnlyTyId, readWriteTyId

    member _.RegionTypeSym = regionTypeSym
    member _.PlacedArrayTypeSym = placedArrayTypeSym
    member _.ReadOnlyTypeId = readOnlyTyId
    member _.WriteOnlyTypeId = writeOnlyTyId
    member _.ReadWriteTypeId = readWriteTyId

    member _.ArenaWs =
        match arenaWsOpt with
        | Some a -> a
        | None ->
            let a = ArenaWorkspace(initN)
            arenaWsOpt <- Some a
            a
    member _.RevWs = revWs
    member _.Symbols = syms
    member _.Diags = diags
    member _.DiagCount = diagCount
    member _.HasErrors = hasErrors
    member _.FileNodeBases = fileNodeBases
    member _.FileNodeCounts = fileNodeCounts
    member _.RootNodes = rootNodes
    member _.SingleArenaBuf = singleArenaBuf
    member _.SingleNameBuf = singleNameBuf
    member _.ScratchInts = scratchInts
    member _.ChainStack = chainStack
    member _.WorkQueue = workQueue
    member _.SimdScratch = simdScratch
    member _.SimdScratch2 = simdScratch2
    member _.PassInt0 = passInt0
    member _.PassInt1 = passInt1
    member _.PassInt2 = passInt2
    member _.PassInt3 = passInt3
    member _.PassInt4 = passInt4
    member _.PassInt5 = passInt5
    member _.PassBool0 = passBool0
    member _.PassBool1 = passBool1
    member _.PassBool2 = passBool2
    member _.PassBool3 = passBool3
    member _.PassBool4 = passBool4
    member _.PassBool5 = passBool5
    member _.PassBool6 = passBool6
    member _.PassBool7 = passBool7
    member _.PassLong0 = passLong0
    member _.PassLong1 = passLong1
    member _.PassCallArgBuf = passCallArgBuf
    member _.PassList0 = passList0
    member _.PassDictIntInt0 = passDictIntInt0
    member _.PassDictStrInt0 = passDictStrInt0
    member _.PassDictStrBool0 = passDictStrBool0

    member _.EnsurePassScratch(needed: int) =
        if needed > simdScratch.Length then
            let mutable cap = max needed (simdScratch.Length * 2)
            simdScratch <- GC.AllocateUninitializedArray<int> cap
            simdScratch2 <- GC.AllocateUninitializedArray<int> cap
        elif needed > simdScratch2.Length then
            simdScratch2 <- GC.AllocateUninitializedArray<int>(max needed (simdScratch2.Length * 2))
        if needed > passInt0.Length then
            let cap = max needed (passInt0.Length * 2)
            passInt0 <- GC.AllocateUninitializedArray<int> cap
            passInt1 <- GC.AllocateUninitializedArray<int> cap
            passInt2 <- GC.AllocateUninitializedArray<int> cap
            passInt3 <- GC.AllocateUninitializedArray<int> cap
            passInt4 <- GC.AllocateUninitializedArray<int> cap
            passInt5 <- GC.AllocateUninitializedArray<int> cap
            passBool0 <- GC.AllocateUninitializedArray<bool> cap
            passBool1 <- GC.AllocateUninitializedArray<bool> cap
            passBool2 <- GC.AllocateUninitializedArray<bool> cap
            passBool3 <- GC.AllocateUninitializedArray<bool> cap
            passBool4 <- GC.AllocateUninitializedArray<bool> cap
            passBool5 <- GC.AllocateUninitializedArray<bool> cap
            passBool6 <- GC.AllocateUninitializedArray<bool> cap
            passBool7 <- GC.AllocateUninitializedArray<bool> cap
            passLong0 <- GC.AllocateUninitializedArray<int64> cap
            passLong1 <- GC.AllocateUninitializedArray<int64> cap
    member _.ConvertApps = convertApps
    member _.ConvertAppCount = convertAppCount
    member _.AddConvertApp(globalNodeId: int) =
        if convertAppCount >= convertApps.Length then
            let next = GC.AllocateUninitializedArray<int>(convertApps.Length * 2)
            Array.Copy(convertApps, 0, next, 0, convertAppCount)
            convertApps <- next
        convertApps.[convertAppCount] <- globalNodeId
        convertAppCount <- convertAppCount + 1
    member _.CapNodesScratch = capNodesScratch
    member _.CapTypesScratch = capTypesScratch
    member _.CapMutScratch = capMutScratch
    member _.CapSeenBits = capSeenBits
    member _.EnsureSimdScratch(needed: int) =
        if simdScratch.Length < needed then
            let cap = max needed (simdScratch.Length * 2)
            simdScratch <- GC.AllocateUninitializedArray<int> cap
    member _.EnsureCapScratch(needed: int) =
        if capNodesScratch.Length < needed then
            let cap = max needed (capNodesScratch.Length * 2)
            capNodesScratch <- GC.AllocateUninitializedArray<int> cap
            capTypesScratch <- GC.AllocateUninitializedArray<int> cap
            capMutScratch <- GC.AllocateUninitializedArray<byte> cap
    member _.EnsureCapSeenBits(nodeCount: int) =
        let wc = Bitset.wordCount nodeCount
        if capSeenBits.Length < wc then
            capSeenBits <- Array.zeroCreate<uint64> (max wc (capSeenBits.Length * 2))
        else
            Array.Clear(capSeenBits, 0, wc)
    member _.OpenedMods = openedMods
    member _.OpenedModCount
        with get() = openedModCount
        and set v = openedModCount <- v

    member _.NextRevisionId() : int64 =
        revisionId <- revisionId + 1L
        revisionId

    member _.BeginCheck(fileCount: int) =
        revWs.Types.ResetTo(preludeTypeCount, preludeArgCount)
        revWs.Measures.Reset()
        revWs.Strings.Reset()
        revWs.ResetSrtp()
        revWs.Callables.Reset()
        revWs.Continuations.Reset()
        revWs.Decisions.Reset()
        revWs.Regions.Reset()
        revWs.Obligations.Reset()
        revWs.Boundaries.Reset()
        revWs.Grades.Reset()
        revWs.AccessRegions.Reset()
        syms.PopTo(preludeSymCount)
        diagCount <- 0
        hasErrors <- false
        openedModCount <- 0
        convertAppCount <- 0
        if fileNodeBases.Length < fileCount then
            let cap = max fileCount (fileNodeBases.Length * 2)
            fileNodeBases <- GC.AllocateUninitializedArray<int> cap
            fileNodeCounts <- GC.AllocateUninitializedArray<int> cap
            rootNodes <- GC.AllocateUninitializedArray<int> cap
            fileSources <- Array.zeroCreate cap

    member _.SetFileSources(arenas: ParseArena[], fileCount: int) =
        for i = 0 to fileCount - 1 do
            fileSources.[i] <- arenas.[i].Source
        syms.SetFileSources(fileSources)

    member _.EnsureScratch(needed: int, preserve: int) =
        if scratchInts.Length < needed then
            let mutable cap = max needed (scratchInts.Length * 2)
            let next = GC.AllocateUninitializedArray<int> cap
            if preserve > 0 then Array.Copy(scratchInts, 0, next, 0, min preserve scratchInts.Length)
            scratchInts <- next

    member _.EnsureChainStack(needed: int, preserve: int) =
        if chainStack.Length < needed then
            let mutable cap = max needed (chainStack.Length * 2)
            let next = GC.AllocateUninitializedArray<int> cap
            if preserve > 0 then Array.Copy(chainStack, 0, next, 0, min preserve chainStack.Length)
            chainStack <- next

    member _.EnsureWorkQueue(needed: int) =
        if workQueue.Length < needed then
            let cap = max needed (workQueue.Length * 2)
            let next = GC.AllocateUninitializedArray<int> cap
            Array.Copy(workQueue, 0, next, 0, workQueue.Length)
            workQueue <- next

    member _.PushOpenedMod(modSymId: int) =
        if modSymId >= 0 then
            let mutable exists = false
            let mutable i = 0
            while i < openedModCount && not exists do
                if openedMods.[i] = modSymId then exists <- true
                i <- i + 1
            if not exists then
                if openedModCount >= openedMods.Length then
                    let next = GC.AllocateUninitializedArray<int>(openedMods.Length * 2)
                    Array.Copy(openedMods, 0, next, 0, openedModCount)
                    openedMods <- next
                openedMods.[openedModCount] <- modSymId
                openedModCount <- openedModCount + 1

    member _.AddDiag(code: int, severity: byte, fileIdx: int, nodeId: int, aux: int) =
        if diagCount >= diags.Length then
            let next = GC.AllocateUninitializedArray<CompilerDiag>(diags.Length * 2)
            Array.Copy(diags, 0, next, 0, diagCount)
            diags <- next
        diags.[diagCount] <- CompilerDiag(code, severity, fileIdx, nodeId, aux)
        diagCount <- diagCount + 1
        if severity = CompilerSeverity.Error then hasErrors <- true

// ============================================================================
// Zero-allocation UTF-8 helpers for literals, operators, and attributes
// ============================================================================

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private spanEq (s: ReadOnlySpan<byte>) (lit: byte[]) : bool =
    s.Length = lit.Length && s.SequenceEqual(ReadOnlySpan<byte>(lit))

/// Pure NTU enforcement (`spec/ntu-types.md` §2.2, §9.1): returns true for forbidden width-named numeric types & conversions (`CCS8706`).
let private isForbiddenWidthType (s: ReadOnlySpan<byte>) : bool =
    match s.Length with
    | 4 ->
        spanEq s "int8"B || spanEq s "byte"B || spanEq s "uint"B
    | 5 ->
        spanEq s "sbyte"B || spanEq s "uint8"B || spanEq s "int16"B || spanEq s "int32"B || spanEq s "int64"B
    | 6 ->
        spanEq s "uint16"B || spanEq s "uint32"B || spanEq s "uint64"B || spanEq s "single"B || spanEq s "double"B || spanEq s "Posit8"B
    | 7 ->
        spanEq s "float32"B || spanEq s "float64"B || spanEq s "Posit16"B || spanEq s "Posit32"B || spanEq s "Posit64"B
    | 9 ->
        spanEq s "nativeint"B
    | 10 ->
        spanEq s "unativeint"B
    | _ -> false

/// Retired raw pointer surface (`spec/ffi-boundary.md`, `spec/ntu-types.md` §4): returns true for forbidden `Ptr`/`NativePtr`/`nativeptr`/`voidptr` (`CCS8209`).
let private isRetiredPtrName (s: ReadOnlySpan<byte>) : bool =
    match s.Length with
    | 3 -> spanEq s "Ptr"B
    | 7 -> spanEq s "voidptr"B
    | 9 -> spanEq s "NativePtr"B || spanEq s "nativeptr"B
    | _ -> false

/// Pure NTU enforcement (`spec/ntu-types.md` §2.2, §9.1): returns true iff a numeric/char literal token carries a forbidden width suffix (`CCS8018`).
let private hasForbiddenNumericSuffix (src: byte[]) (start: int) (len: int) (tokKind: byte) : bool =
    if len <= 0 || start < 0 || start + len > src.Length then false
    else
        let last = src.[start + len - 1]
        if tokKind = TokKind.Int then
            let isHex = len >= 2 && src.[start] = '0'B && (src.[start + 1] = 'x'B || src.[start + 1] = 'X'B)
            if last = 'y'B || last = 's'B || last = 'u'B || last = 'U'B || last = 'l'B || last = 'L'B || last = 'n'B || last = 'I'B then true
            elif not isHex && (last = 'f'B || last = 'F'B) then true
            else false
        elif tokKind = TokKind.Float then
            last = 'f'B || last = 'F'B
        elif tokKind = TokKind.Char then
            last = 'B'B
        else false

/// Zero-allocation UTF-8 classification for canonical Clef intrinsic modules (`Ptr` retired!).
let private classifyIntrinsicModule (s: ReadOnlySpan<byte>) : byte =
    match s.Length with
    | 2 ->
        if spanEq s "Js"B then PhgIntrinsicModule.Js
        elif spanEq s "Hw"B then PhgIntrinsicModule.Hw
        else 0uy
    | 3 ->
        if spanEq s "Sys"B then PhgIntrinsicModule.Sys
        elif spanEq s "Seq"B then PhgIntrinsicModule.Seq
        elif spanEq s "Map"B then PhgIntrinsicModule.Map
        elif spanEq s "Set"B then PhgIntrinsicModule.Set
        elif spanEq s "Mbs"B then PhgIntrinsicModule.Mbs
        elif spanEq s "Nss"B then PhgIntrinsicModule.Nss
        elif spanEq s "Gpu"B then PhgIntrinsicModule.Gpu
        elif spanEq s "Neg"B then PhgIntrinsicModule.Neg
        else 0uy
    | 4 ->
        if spanEq s "Math"B then PhgIntrinsicModule.Math
        elif spanEq s "Bits"B then PhgIntrinsicModule.Bits
        elif spanEq s "Mmio"B then PhgIntrinsicModule.Mmio
        elif spanEq s "Lazy"B then PhgIntrinsicModule.Lazy
        elif spanEq s "List"B then PhgIntrinsicModule.List
        elif spanEq s "View"B then PhgIntrinsicModule.View
        elif spanEq s "Memo"B then PhgIntrinsicModule.Reactive
        elif spanEq s "Frac"B then PhgIntrinsicModule.Frac
        else 0uy
    | 5 ->
        if spanEq s "Array"B then PhgIntrinsicModule.Array
        elif spanEq s "Parse"B then PhgIntrinsicModule.Parse
        elif spanEq s "FnPtr"B then PhgIntrinsicModule.FnPtr
        elif spanEq s "Arena"B then PhgIntrinsicModule.Arena
        elif spanEq s "Actor"B then PhgIntrinsicModule.Actor
        elif spanEq s "Ariel"B then PhgIntrinsicModule.Ariel
        elif spanEq s "Batch"B || spanEq s "Owner"B || spanEq s "Store"B then PhgIntrinsicModule.Reactive
        else 0uy
    | 6 ->
        if spanEq s "String"B then PhgIntrinsicModule.String
        elif spanEq s "Format"B then PhgIntrinsicModule.Format
        elif spanEq s "Crypto"B then PhgIntrinsicModule.Crypto
        elif spanEq s "Option"B then PhgIntrinsicModule.Option
        elif spanEq s "Result"B then PhgIntrinsicModule.Result
        elif spanEq s "Region"B then PhgIntrinsicModule.Region
        elif spanEq s "Atomic"B then PhgIntrinsicModule.Atomic
        elif spanEq s "Signal"B || spanEq s "Effect"B then PhgIntrinsicModule.Reactive
        else 0uy
    | 7 ->
        if spanEq s "Convert"B then PhgIntrinsicModule.Convert
        elif spanEq s "Untrack"B || spanEq s "Ranvier"B then PhgIntrinsicModule.Reactive
        else 0uy
    | 8 ->
        if spanEq s "DateTime"B then PhgIntrinsicModule.DateTime
        elif spanEq s "TimeSpan"B then PhgIntrinsicModule.TimeSpan
        elif spanEq s "Platform"B then PhgIntrinsicModule.Platform
        elif spanEq s "Clifford"B then PhgIntrinsicModule.Clifford
        elif spanEq s "Boundary"B then PhgIntrinsicModule.Reactive
        elif spanEq s "CredAuth"B then PhgIntrinsicModule.CredAuth
        elif spanEq s "Contract"B then PhgIntrinsicModule.Contract
        else 0uy
    | 9 ->
        if spanEq s "Unchecked"B then PhgIntrinsicModule.Unchecked
        elif spanEq s "Operators"B then PhgIntrinsicModule.Operators
        elif spanEq s "MemoTable"B then PhgIntrinsicModule.Reactive
        else 0uy
    | 10 ->
        if spanEq s "Observable"B then PhgIntrinsicModule.Observable
        else 0uy
    | 11 ->
        if spanEq s "AsyncSource"B || spanEq s "Incremental"B then PhgIntrinsicModule.Reactive
        else 0uy
    | 12 ->
        if spanEq s "BorrowedView"B || spanEq s "ReadOnlyView"B then PhgIntrinsicModule.BorrowedView
        elif spanEq s "Cryptography"B then PhgIntrinsicModule.Crypto
        elif spanEq s "Subscription"B then PhgIntrinsicModule.Subscription
        else 0uy
    | 13 ->
        if spanEq s "NativeDefault"B then PhgIntrinsicModule.NativeDefault
        elif spanEq s "SeqEnumerator"B then PhgIntrinsicModule.SeqEnumerator
        else 0uy
    | _ -> 0uy

/// Zero-allocation UTF-8 classification for common Clef intrinsic operations.
let private classifyIntrinsicOp (s: ReadOnlySpan<byte>) : byte =
    if s.Length = 0 then PhgIntrinsicOp.Generic
    else
        match s.[0] with
        | 'a'B -> if spanEq s "alloc"B || spanEq s "append"B then PhgIntrinsicOp.Alloc else PhgIntrinsicOp.Generic
        | 'b'B -> if spanEq s "bind"B then PhgIntrinsicOp.BindOp else PhgIntrinsicOp.Generic
        | 'c'B -> if spanEq s "create"B then PhgIntrinsicOp.Alloc else PhgIntrinsicOp.Generic
        | 'f'B ->
            if spanEq s "fold"B || spanEq s "foldBack"B then PhgIntrinsicOp.FoldOp
            elif spanEq s "float"B then PhgIntrinsicOp.CastFloat
            else PhgIntrinsicOp.Generic
        | 'i'B ->
            if spanEq s "int"B then PhgIntrinsicOp.CastInt
            else PhgIntrinsicOp.Generic
        | 'l'B -> if spanEq s "length"B then PhgIntrinsicOp.LengthOp else PhgIntrinsicOp.Generic
        | 'L'B -> if spanEq s "Length"B then PhgIntrinsicOp.LengthOp else PhgIntrinsicOp.Generic
        | 'm'B -> if spanEq s "map"B then PhgIntrinsicOp.MapOp else PhgIntrinsicOp.Generic
        | 'n'B ->
            if spanEq s "not"B then PhgIntrinsicOp.LogNot
            else PhgIntrinsicOp.Generic
        | 's'B ->
            if spanEq s "sizeof"B then PhgIntrinsicOp.SizeOfOp
            elif spanEq s "string"B then PhgIntrinsicOp.CastStr
            else PhgIntrinsicOp.Generic
        | 'w'B ->
            if spanEq s "write"B || spanEq s "writeLine"B || spanEq s "writeErr"B then PhgIntrinsicOp.Write
            else PhgIntrinsicOp.Generic
        | 'z'B ->
            if spanEq s "zeroCreate"B then PhgIntrinsicOp.Alloc
            else PhgIntrinsicOp.Generic
        | _ -> PhgIntrinsicOp.Generic

/// Zero-allocation classification for unqualified prelude intrinsics (`writeLine`, `sizeof`, casts, `not`, `printfn`).
let private classifyPreludeIdentTag (s: ReadOnlySpan<byte>) : uint16 =
    if s.Length = 0 then 0us
    else
        match s.[0] with
        | 'w'B ->
            if spanEq s "write"B || spanEq s "writeLine"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Sys PhgIntrinsicOp.Write
            else 0us
        | 'p'B ->
            if spanEq s "printfn"B || spanEq s "printf"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Format PhgIntrinsicOp.Write
            else 0us
        | 'e'B ->
            if spanEq s "eprintfn"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Format PhgIntrinsicOp.Write
            else 0us
        | 's'B ->
            if spanEq s "sizeof"B then PhgIntrinsicTag.pack PhgIntrinsicModule.NativeDefault PhgIntrinsicOp.SizeOfOp
            elif spanEq s "sprintf"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Format PhgIntrinsicOp.CastStr
            elif spanEq s "string"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Convert PhgIntrinsicOp.CastStr
            else 0us
        | 'i'B ->
            if spanEq s "int"B then
                PhgIntrinsicTag.pack PhgIntrinsicModule.Convert PhgIntrinsicOp.CastInt
            else 0us
        | 'n'B ->
            if spanEq s "not"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.LogNot
            else 0us
        | 'f'B ->
            if spanEq s "float"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Convert PhgIntrinsicOp.CastFloat
            else 0us
        | _ -> 0us

/// Zero-allocation classification for built-in infix operators -> packed `(PhgIntrinsicModule.Operators, PhgIntrinsicOp.*)`.
let private classifyInfixTag (ok: byte) (opSpan: ReadOnlySpan<byte>) : uint16 =
    match ok with
    | TokKind.Plus -> PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Add
    | TokKind.Minus -> PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Sub
    | TokKind.Star -> PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Mul
    | TokKind.Percent -> PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Rem
    | TokKind.Equals -> PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Eq
    | TokKind.Less -> PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Lt
    | TokKind.Greater -> PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Gt
    | TokKind.AmpAmp -> PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.LogAnd
    | TokKind.BarBar -> PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.LogOr
    | TokKind.ColonColon -> PhgIntrinsicTag.pack PhgIntrinsicModule.List PhgIntrinsicOp.Cons
    | TokKind.OpStarDivMod ->
        if spanEq opSpan "/"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Div
        elif spanEq opSpan "%"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Rem
        else PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Mul
    | TokKind.OpCompare ->
        if spanEq opSpan "<>"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Neq
        elif spanEq opSpan "<="B then PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Le
        elif spanEq opSpan ">="B then PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Ge
        elif spanEq opSpan "<|"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Pipe
        elif spanEq opSpan "<<<"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Bits PhgIntrinsicOp.Shl
        elif spanEq opSpan ">>>"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Bits PhgIntrinsicOp.Shr
        else 0us
    | TokKind.OpBar ->
        if spanEq opSpan "|>"B || spanEq opSpan "||>"B || spanEq opSpan "|||>"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Operators PhgIntrinsicOp.Pipe
        elif spanEq opSpan "|||"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Bits PhgIntrinsicOp.BitOr
        else 0us
    | TokKind.OpAmp ->
        if spanEq opSpan "&&&"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Bits PhgIntrinsicOp.BitAnd
        else 0us
    | TokKind.Caret ->
        if spanEq opSpan "^^^"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Bits PhgIntrinsicOp.BitXor
        else PhgIntrinsicTag.pack PhgIntrinsicModule.String PhgIntrinsicOp.Append
    | TokKind.OpAtHat ->
        if spanEq opSpan "@"B then PhgIntrinsicTag.pack PhgIntrinsicModule.List PhgIntrinsicOp.Append
        elif spanEq opSpan "^^^"B then PhgIntrinsicTag.pack PhgIntrinsicModule.Bits PhgIntrinsicOp.BitXor
        else 0us
    | _ -> 0us

/// Strip surrounding quotes (`"""..."""`, `@"..."`, `$"..."`, or `"..."`) as a zero-copy UTF-8 span slice.
let private unquoteStringSpan (src: byte[]) (start: int) (len: int) : ReadOnlySpan<byte> =
    if len <= 0 || start < 0 || start + len > src.Length then ReadOnlySpan<byte>.Empty
    elif len >= 6 && src.[start] = '"'B && src.[start + 1] = '"'B && src.[start + 2] = '"'B &&
         src.[start + len - 3] = '"'B && src.[start + len - 2] = '"'B && src.[start + len - 1] = '"'B then
        ReadOnlySpan<byte>(src, start + 3, len - 6)
    elif len >= 3 && (src.[start] = '@'B || src.[start] = '$'B) && src.[start + 1] = '"'B && src.[start + len - 1] = '"'B then
        ReadOnlySpan<byte>(src, start + 2, len - 3)
    elif len >= 2 && src.[start] = '"'B && src.[start + len - 1] = '"'B then
        let inner = ReadOnlySpan<byte>(src, start + 1, len - 2)
        if inner.IndexOf('\\'B) < 0 then inner
        else
            let out = Array.zeroCreate<byte> inner.Length
            let mutable i = 0
            let mutable o = 0
            while i < inner.Length do
                let b = inner.[i]
                if b = '\\'B && i + 1 < inner.Length then
                    let nb = inner.[i + 1]
                    match nb with
                    | 'n'B -> out.[o] <- 10uy; o <- o + 1; i <- i + 2
                    | 'r'B -> out.[o] <- 13uy; o <- o + 1; i <- i + 2
                    | 't'B -> out.[o] <- 9uy; o <- o + 1; i <- i + 2
                    | '"'B -> out.[o] <- '"'B; o <- o + 1; i <- i + 2
                    | '\\'B -> out.[o] <- '\\'B; o <- o + 1; i <- i + 2
                    | '\''B -> out.[o] <- '\''B; o <- o + 1; i <- i + 2
                    | '0'B -> out.[o] <- 0uy; o <- o + 1; i <- i + 2
                    | _ -> out.[o] <- nb; o <- o + 1; i <- i + 2
                else
                    out.[o] <- b; o <- o + 1; i <- i + 1
            ReadOnlySpan<byte>(out, 0, o)
    else
        ReadOnlySpan<byte>(src, start, len)

/// Zero-allocation positive integer parser for measure exponents (e.g. `2` in `s^2` or `s^-2`).
let private tryParseSmallIntUtf8 (src: byte[]) (start: int) (len: int) (outVal: outref<int>) : bool =
    if len <= 0 || start < 0 || start + len > src.Length then
        outVal <- 0; false
    else
        let mutable acc = 0
        let mutable ok = true
        let mutable i = start
        let stop = start + len
        while i < stop && ok do
            let c = src.[i]
            if c >= '0'B && c <= '9'B then
                if acc > 100000 then ok <- false
                else acc <- acc * 10 + int (c - '0'B)
            else ok <- false
            i <- i + 1
        if ok then outVal <- acc; true else outVal <- 0; false

/// Decode exact pure-NTU literal type directly from UTF-8 token bytes (0 bytes allocated!).
let private inferLiteralType (a: inref<ParseArena>) (tokIdx: int) : int =
    if tokIdx < 0 || tokIdx >= a.TokenCount then PrimType.Unknown
    else
        let t = a.Tokens.[tokIdx]
        match t.Kind with
        | TokKind.Int -> PrimType.Int
        | TokKind.Float ->
            let src = a.Source
            let s = t.Start
            let l = t.Length
            if l > 0 && (src.[s + l - 1] = 'm'B || src.[s + l - 1] = 'M'B) then PrimType.Decimal
            else PrimType.Float64
        | TokKind.Char -> PrimType.Char
        | TokKind.String | TokKind.InterpFull | TokKind.InterpStart | TokKind.InterpPart | TokKind.InterpEnd | TokKind.KeywordString ->
            PrimType.String
        | TokKind.ByteArray -> PrimType.ByteArray
        | TokKind.KwTrue | TokKind.KwFalse -> PrimType.Bool
        | _ -> PrimType.Unknown

/// Check whether an `AttributeList` node contains a specific attribute name (e.g. "Measure" or "EntryPoint").
let internal hasAttributeName (a: inref<ParseArena>) (attrListId: int) (targetName: byte[]) : bool =
    if attrListId < 0 || attrListId >= a.NodeCount then false
    else
        let al = a.Nodes.[attrListId]
        if byte (al.Header &&& 0xFF) <> NodeKind.AttributeList then false
        else
            let mutable hit = false
            let mutable i = 0
            while i < al.Right && not hit do
                let attrId = a.Extra.[al.Left + i]
                if attrId >= 0 && attrId < a.NodeCount then
                    let an = a.Nodes.[attrId]
                    let idNodeId = an.Left
                    if idNodeId >= 0 && idNodeId < a.NodeCount then
                        let idn = a.Nodes.[idNodeId]
                        if byte (idn.Header &&& 0xFF) = NodeKind.ExprLongIdent && idn.Right >= 1 then
                            let tokIdx = a.Extra.[idn.Left + idn.Right - 1]
                            if tokIdx >= 0 && tokIdx < a.TokenCount && spanEq (a.TokenSpan(tokIdx)) targetName then
                                hit <- true
                i <- i + 1
            hit

let private parseConstByte (a: inref<ParseArena>) (nid: int) : byte =
    let mutable v = 0
    if nid >= 0 && nid < a.NodeCount && byte (a.Nodes.[nid].Header &&& 0xFF) = NodeKind.ExprConst then
        let t = a.Tokens.[a.Nodes.[nid].Token]
        tryParseSmallIntUtf8 a.Source t.Start t.Length &v |> ignore
    byte (max 0 (min 6 v))

/// Extract integer arguments of `[<Algebra(p, q, r)>]` attribute if present (`spec/grade-discipline.md`).
let internal tryParseAlgebraAttr (a: inref<ParseArena>) (attrListId: int) : struct (bool * byte * byte * byte) =
    if attrListId < 0 || attrListId >= a.NodeCount then struct (false, 0uy, 0uy, 0uy)
    else
        let al = a.Nodes.[attrListId]
        if byte (al.Header &&& 0xFF) <> NodeKind.AttributeList then struct (false, 0uy, 0uy, 0uy)
        else
            let mutable found = false
            let mutable p, q, r = 0uy, 0uy, 0uy
            let mutable i = 0
            while i < al.Right && not found do
                let attrId = a.Extra.[al.Left + i]
                if attrId >= 0 && attrId < a.NodeCount then
                    let an = a.Nodes.[attrId]
                    let idNodeId = an.Left
                    if idNodeId >= 0 && idNodeId < a.NodeCount then
                        let idn = a.Nodes.[idNodeId]
                        if byte (idn.Header &&& 0xFF) = NodeKind.ExprLongIdent && idn.Right >= 1 then
                            let tokIdx = a.Extra.[idn.Left + idn.Right - 1]
                            if tokIdx >= 0 && tokIdx < a.TokenCount && spanEq (a.TokenSpan(tokIdx)) "Algebra"B then
                                // Unwrap paren/tuple arg `(p, q, r)`
                                let mutable argId = an.Right
                                if argId >= 0 && argId < a.NodeCount && byte (a.Nodes.[argId].Header &&& 0xFF) = NodeKind.ExprParen then
                                    argId <- a.Nodes.[argId].Left
                                if argId >= 0 && argId < a.NodeCount && byte (a.Nodes.[argId].Header &&& 0xFF) = NodeKind.ExprTuple then
                                    let tn = a.Nodes.[argId]
                                    if tn.Right >= 2 then
                                        p <- parseConstByte &a a.Extra.[tn.Left]
                                        q <- parseConstByte &a a.Extra.[tn.Left + 1]
                                        r <- if tn.Right >= 3 then parseConstByte &a a.Extra.[tn.Left + 2] else 0uy
                                        found <- (int p + int q + int r) > 0 && (int p + int q + int r) <= 6
                                elif argId >= 0 && argId < a.NodeCount then
                                    p <- parseConstByte &a argId
                                    found <- p > 0uy && p <= 6uy
                i <- i + 1
            struct (found, p, q, r)

// ============================================================================
// Direct-Arena Type Checker Context (zero ParsedInput DU materialization!)
// ============================================================================

[<Sealed>]
type private CheckerCtx(ws: CompilerWorkspace, arenas: ParseArena[], fileCount: int, platform: PlatformProfile) =
    let revWs = ws.RevWs
    let ts = revWs.Types
    let syms = ws.Symbols

    let mutable edgeCount = 0
    let mutable structuralEdgeCount = 0
    let mutable referenceEdgeCount = 0
    let mutable totalSyntaxNodes = 0

    // Current file state (updated per file so recursive checks only pass `int` nodeId!)
    let mutable curFileIdx = 0
    let mutable curBase = 0
    let mutable curNodes : Node[] = Array.empty
    let mutable curExtra : int[] = Array.empty
    let mutable curTokens : Tok[] = Array.empty
    let mutable curSource : byte[] = Array.empty
    let mutable curNodeCount = 0
    let mutable curTokenCount = 0
    let mutable curModSym = -1
    let mutable curLevel = 1
    let mutable pendingLambdaParamTy = -1
    let mutable scratchSp = 0
    let mutable compElemTy = -1
    let mutable curBindingRetTy = -1

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member private _.AddEdge(edgeClass: byte, role: byte, ordinal: int, targetNode: int, srcNode: int) =
        if edgeCount >= revWs.Edges.Length then
            revWs.EnsureEdgeCapacity(edgeCount + 1, edgeCount)
        revWs.Edges.[edgeCount] <- PhgEdge(edgeClass, role, ordinal, targetNode, srcNode, 1)
        edgeCount <- edgeCount + 1

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member private _.SetFile(f: int) =
        let a = arenas.[f]
        curFileIdx <- f
        curBase <- ws.FileNodeBases.[f]
        curNodes <- a.Nodes
        curExtra <- a.Extra
        curTokens <- a.Tokens
        curSource <- a.Source
        curNodeCount <- a.NodeCount
        curTokenCount <- a.TokenCount

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member private _.TokSpan(tokIdx: int) : ReadOnlySpan<byte> =
        if tokIdx < 0 || tokIdx >= curTokenCount then ReadOnlySpan<byte>.Empty
        else
            let t = curTokens.[tokIdx]
            let mutable s = t.Start
            let mutable l = t.Length
            if l >= 4 && curSource.[s] = '`'B && curSource.[s + 1] = '`'B then
                s <- s + 2; l <- l - 4
            ReadOnlySpan<byte>(curSource, s, l)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member private _.RecordType(localId: int, ty: int) : int =
        if localId >= 0 && localId < curNodeCount then
            revWs.NodeType.[curBase + localId] <- ty
        ty

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member private _.UnifyOrDiag(localNodeId: int, expectedTy: int, actualTy: int, diagCode: int) =
        let st = ts.UnifyEx(expectedTy, actualTy)
        if st <> UnifyStatus.Ok then
            let code =
                match st with
                | UnifyStatus.InfiniteType -> CompilerDiagCode.InfiniteType
                | UnifyStatus.TupleMismatch -> CompilerDiagCode.TupleMismatch
                | UnifyStatus.ByrefMismatch -> CompilerDiagCode.ByrefMismatch
                | UnifyStatus.MeasureMismatch -> CompilerDiagCode.MeasureMismatch
                | UnifyStatus.ParityMismatch -> CompilerDiagCode.GradeParityMismatch
                | UnifyStatus.AccessMismatch -> CompilerDiagCode.AccessKindWidening
                | _ -> diagCode
            ws.AddDiag(code, CompilerSeverity.Error, curFileIdx, localNodeId, 0)

    /// Look up an unqualified identifier: lexical/current-module/prelude table first, then opened modules!
    /// Never leak `SymKind.Value` definitions owned by a different, unopened module (e.g. `Parse.int` shadowing prelude `int`).
    member private this.LookupUnqualified(name: ReadOnlySpan<byte>, kindFilter: byte) : int =
        let opened = ws.OpenedMods
        let cnt = ws.OpenedModCount
        let isModuleVisible (modSym: int) : bool =
            if modSym < 0 || modSym = curModSym then true
            else
                let mutable ok = false
                let mutable k = cnt - 1
                while k >= 0 && not ok do
                    if opened.[k] = modSym then ok <- true
                    k <- k - 1
                ok
        let mutable slot = syms.TryFind(name, kindFilter)
        let mutable direct = -1
        while slot >= 0 && direct < 0 do
            let e = syms.Entries.[slot]
            if (kindFilter = 255uy && e.Kind = SymKind.Field) ||
               (e.Kind = SymKind.Value &&
                (e.FileIdx <> curFileIdx || (e.ScopeOrOwner >= 0 && e.ScopeOrOwner <> curModSym))) then
                slot <- syms.TryFindNext(slot, name, kindFilter)
            else
                direct <- slot
        if direct >= 0 then direct
        else
            let mutable found = -1
            let mutable i = cnt - 1
            while i >= 0 && found < 0 do
                let mSym = syms.TryFindOwned(opened.[i], name)
                if mSym >= 0 && (kindFilter = 255uy || syms.Entries.[mSym].Kind = kindFilter) then
                    found <- mSym
                i <- i - 1
            found

    /// Resolve a dotted token sequence `A.B.C` stored in `curExtra.[start .. start + count - 1]`.
    member private this.TryResolveBuiltinProperty(rTgt: int, propSpan: ReadOnlySpan<byte>) : int =
        let tk = ts.Kinds.[rTgt]
        if spanEq propSpan "Length"B then
            match tk with
            | PhgTypeKind.Array | PhgTypeKind.String | PhgTypeKind.ByteArray
            | PhgTypeKind.List | PhgTypeKind.View | PhgTypeKind.ReadOnlyView -> PrimType.Int
            | _ -> -1
        elif spanEq propSpan "Count"B then
            match tk with
            | PhgTypeKind.Map | PhgTypeKind.Set | PhgTypeKind.Array
            | PhgTypeKind.List | PhgTypeKind.ByteArray -> PrimType.Int
            | _ -> -1
        elif spanEq propSpan "IsSome"B || spanEq propSpan "IsNone"B then
            if tk = PhgTypeKind.Option then PrimType.Bool else -1
        elif spanEq propSpan "Value"B then
            if tk = PhgTypeKind.Option then ts.Data0.[rTgt] else -1
        elif spanEq propSpan "IsEmpty"B then
            match tk with
            | PhgTypeKind.Array | PhgTypeKind.List | PhgTypeKind.String | PhgTypeKind.ByteArray
            | PhgTypeKind.Map | PhgTypeKind.Set | PhgTypeKind.Seq
            | PhgTypeKind.View | PhgTypeKind.ReadOnlyView -> PrimType.Bool
            | _ -> -1
        elif spanEq propSpan "Head"B then
            if tk = PhgTypeKind.List then ts.Data0.[rTgt] else -1
        elif spanEq propSpan "Tail"B then
            if tk = PhgTypeKind.List then rTgt else -1
        else
            -1

    member private _.IsStrictDotType(tk: byte) : bool =
        match tk with
        | PhgTypeKind.Record
        | PhgTypeKind.Unit | PhgTypeKind.Bool | PhgTypeKind.Char | PhgTypeKind.String
        | PhgTypeKind.Int8 | PhgTypeKind.UInt8 | PhgTypeKind.Int16 | PhgTypeKind.UInt16
        | PhgTypeKind.Int32 | PhgTypeKind.UInt32 | PhgTypeKind.Int64 | PhgTypeKind.UInt64
        | PhgTypeKind.NativeInt | PhgTypeKind.UNativeInt | PhgTypeKind.Int | PhgTypeKind.UInt
        | PhgTypeKind.Float32 | PhgTypeKind.Float64 | PhgTypeKind.Decimal | PhgTypeKind.Void
        | PhgTypeKind.ByteArray | PhgTypeKind.Array | PhgTypeKind.List | PhgTypeKind.Seq
        | PhgTypeKind.Option | PhgTypeKind.Result | PhgTypeKind.Tuple | PhgTypeKind.Fun
        | PhgTypeKind.Map | PhgTypeKind.Set | PhgTypeKind.View | PhgTypeKind.ReadOnlyView
        | PhgTypeKind.Union | PhgTypeKind.Enum -> true
        | _ -> false

    member private this.ResolveLongIdentTokens(start: int, count: int, kindFilter: byte) : int =
        if count <= 0 then -1
        elif count = 1 then
            this.LookupUnqualified(this.TokSpan(curExtra.[start]), kindFilter)
        else
            // Walk prefix modules/types -> owned members.
            // Prefer SymKind.Module for prefix segments so `type X = string; module X = ...` resolves `X.Member` through the module!
            let seg0 = this.TokSpan(curExtra.[start])
            let mutable owner =
                let modOwner = this.LookupUnqualified(seg0, SymKind.Module)
                if modOwner >= 0 then modOwner
                else this.LookupUnqualified(seg0, 255uy)
            let mutable i = 1
            while i < count && owner >= 0 do
                let seg = this.TokSpan(curExtra.[start + i])
                let isLast = (i = count - 1)
                let next =
                    if isLast then
                        let kMatch = syms.TryFindOwned(owner, seg, kindFilter)
                        if kMatch >= 0 || kindFilter = 255uy then kMatch
                        else syms.TryFindOwned(owner, seg, 255uy)
                    else
                        let mMatch = syms.TryFindOwned(owner, seg, SymKind.Module)
                        if mMatch >= 0 then mMatch
                        else syms.TryFindOwned(owner, seg, 255uy)
                if next >= 0 then
                    owner <- next
                else
                    // Fallback: check if the segment is a record field when owner is a value of Record type!
                    let e = syms.Entries.[owner]
                    let rTy = ts.Find(e.TypeId)
                    if ts.Kinds.[rTy] = PhgTypeKind.Record then
                        owner <- syms.TryFindOwned(ts.Data0.[rTy], seg)
                    elif ts.Kinds.[rTy] = PhgTypeKind.TypeVar then
                        let fSym = syms.TryFind(seg, SymKind.Field)
                        if fSym >= 0 && syms.Entries.[fSym].ScopeOrOwner >= 0 then
                            let recSym = syms.Entries.[fSym].ScopeOrOwner
                            ts.UnifyEx(rTy, syms.Entries.[recSym].TypeId) |> ignore
                            owner <- fSym
                        else
                            owner <- -1
                    else
                        owner <- -1
                i <- i + 1
            if owner >= 0 then owner
            else
                // Graceful fallback: try last segment directly (e.g., external namespace/module prefix `System.Int32`)
                let last = this.TokSpan(curExtra.[start + count - 1])
                this.LookupUnqualified(last, kindFilter)

    // ------------------------------------------------------------------------
    // Pass 0: Multi-file Structural Lift + Reverse-Postorder ScopeOwner
    // ------------------------------------------------------------------------
    member private this.RunPass0() =
        let mutable totalN = 0
        for f = 0 to fileCount - 1 do
            ws.FileNodeBases.[f] <- totalN
            ws.FileNodeCounts.[f] <- arenas.[f].NodeCount
            ws.RootNodes.[f] <- if arenas.[f].Root >= 0 then totalN + arenas.[f].Root else -1
            totalN <- totalN + arenas.[f].NodeCount
        totalSyntaxNodes <- totalN

        if totalN > 0 then
            revWs.EnsureNodeCapacity(totalN + max 32 (totalN >>> 5), 0)
            revWs.EnsureEdgeCapacity(max 64 (totalN + (totalN >>> 2)), 0)
            Array.Fill(revWs.Parent, -1, 0, totalN)
            Array.Fill(revWs.RefTarget, -1, 0, totalN)
            Array.Fill(revWs.NodeType, PrimType.Unknown, 0, totalN)
            Array.Clear(revWs.EscapeClass, 0, totalN)
            Array.Clear(revWs.DemandClass, 0, totalN)
            Array.Clear(revWs.Placement, 0, totalN)
            Array.Clear(revWs.SsaVersion, 0, totalN)
            Array.Clear(revWs.IntrinsicTag, 0, totalN)
            Array.Fill(revWs.StringPoolId, -1, 0, totalN)
            Array.Clear(revWs.NumericMeet, 0, totalN)
            Array.Clear(revWs.SelectedWidth, 0, totalN)
            Array.Clear(revWs.SelectedFlags, 0, totalN)
            Array.Clear(revWs.ElemSelectedWidth, 0, totalN)
            let wc = Bitset.wordCount totalN
            Array.Clear(revWs.RangeValid, 0, wc)
            Array.Clear(revWs.RealRangeValid, 0, wc)
            Array.Clear(revWs.Reachable, 0, wc)

            let nkArr = revWs.NodeKind
            let nfArr = revWs.NodeFile
            let soArr = revWs.SyntaxOrigin
            let parArr = revWs.Parent
            let scArr = revWs.ScopeOwner

            for f = 0 to fileCount - 1 do
                let a = arenas.[f]
                let nCount = a.NodeCount
                let nodes = a.Nodes
                let extra = a.Extra
                let baseId = ws.FileNodeBases.[f]
                let fU16 = uint16 f

                // Copy any parser syntax diagnostics into CompilerWorkspace!
                for di = 0 to a.DiagCount - 1 do
                    let d = a.Diagnostics.[di]
                    ws.AddDiag(d.Code, CompilerSeverity.Error, f, -1, d.StartTok)

                // Structural edges + Parent[] via proved Rocq childLayoutTable
                for i = 0 to nCount - 1 do
                    let g = baseId + i
                    let n = nodes.[i]
                    let k = byte (n.Header &&& 0xFF)
                    nkArr.[g] <- k
                    nfArr.[g] <- fU16
                    soArr.[g] <- i
                    let layout = childLayoutTable.[int k]

                    let inline linkChild (childLocal: int) (ord: int) =
                        if childLocal >= 0 && childLocal < i then
                            let cg = baseId + childLocal
                            if parArr.[cg] = -1 then
                                parArr.[cg] <- g
                                this.AddEdge(PhgEdgeClass.Structural, PhgEdgeRole.Child, ord, g, cg)

                    match layout with
                    | 0uy -> ()
                    | 1uy -> linkChild n.Left 0
                    | 2uy -> linkChild n.Right 0
                    | 3uy ->
                        linkChild n.Left 0
                        linkChild n.Right 1
                    | 4uy ->
                        let start = n.Left
                        let count = n.Right
                        for j = 0 to count - 1 do
                            linkChild extra.[start + j] j
                    | 5uy ->
                        let start = n.Left
                        let count = n.Right
                        for j = 1 to count - 1 do
                            linkChild extra.[start + j] (j - 1)
                    | _ ->
                        let fl = byte ((n.Header >>> 8) &&& 0xFF)
                        if k = NodeKind.PatLongIdent then
                            if fl = 1uy || fl = 2uy then
                                for j = 0 to n.Right - 1 do linkChild extra.[n.Left + j] j
                        elif k = NodeKind.TypeParen then
                            if fl = 1uy then
                                for j = 0 to n.Right - 1 do linkChild extra.[n.Left + j] j
                            else linkChild n.Left 0
                        elif k = NodeKind.SignatureDecl then
                            for j = 0 to n.Right - 1 do linkChild extra.[n.Left + j] j
                        elif k = NodeKind.ValDecl then
                            if (fl &&& 192uy) <> 0uy then
                                for j = 0 to n.Right - 1 do linkChild extra.[n.Left + j] j
                            else
                                linkChild n.Left 0
                                linkChild n.Right 1
                        elif k = NodeKind.PatConst then
                            if fl = 0uy && n.Right >= 0 then linkChild n.Right 0

                // Reverse-postorder ScopeOwner[] via proved Rocq isScopeKindTable
                for i = nCount - 1 downto 0 do
                    let g = baseId + i
                    let p = parArr.[g]
                    if p < 0 then scArr.[g] <- g
                    else
                        let pk = nkArr.[p]
                        scArr.[g] <- if isScopeKindTable.[int pk] <> 0uy then p else scArr.[p]

        structuralEdgeCount <- edgeCount

    // ------------------------------------------------------------------------
    // Type Expression Resolver (`NodeKind.Type*` -> TypeId in PhgTypeStore)
    // ------------------------------------------------------------------------
    member private this.ResolveMeasureAbbrevSym(mSym: int, depth: int) : int =
        let e = syms.Entries.[mSym]
        if e.TypeId >= 0 then e.TypeId
        elif e.TypeId = -3 then
            // Active cycle detected!
            let loc = if e.FileIdx = curFileIdx then e.GlobalNodeId - curBase else -1
            ws.AddDiag(CompilerDiagCode.CyclicMeasure, CompilerSeverity.Error, curFileIdx, loc, 0)
            0
        elif e.TypeId = -2 && e.FileIdx = curFileIdx && depth < 32 then
            let tdId = e.GlobalNodeId - curBase
            if tdId >= 0 && tdId < curNodeCount then
                let td = curNodes.[tdId]
                if td.Right >= 2 then
                    let reprId = curExtra.[td.Left + 1]
                    if reprId >= 0 && reprId < curNodeCount && byte (curNodes.[reprId].Header &&& 0xFF) = NodeKind.ReprAbbrev then
                        syms.UpdateType(mSym, -3, 0)
                        let dimId = this.ResolveMeasureExpr(curNodes.[reprId].Left, depth + 1)
                        let settled = if dimId < 0 then 0 else dimId
                        syms.UpdateType(mSym, settled, 0)
                        settled
                    else
                        let d = revWs.Measures.AllocBaseDim()
                        syms.UpdateType(mSym, d, 0)
                        d
                else 0
            else 0
        else 0

    member private this.ResolveMeasureExpr(nodeId: int, depth: int) : int =
        if nodeId < 0 || nodeId >= curNodeCount || depth > 32 then 0
        else
            let n = curNodes.[nodeId]
            let k = byte (n.Header &&& 0xFF)
            match k with
            | NodeKind.TypeStaticConst -> 0 // `1` = dimensionless identity
            | NodeKind.TypeLongIdent ->
                let sym = this.ResolveLongIdentTokens(n.Left, n.Right, SymKind.Measure)
                if sym >= 0 then
                    let d = syms.Entries.[sym].TypeId
                    if d >= 0 then d
                    else this.ResolveMeasureAbbrevSym(sym, depth + 1)
                else
                    // Auto-allocate deterministic canonical base dimension if measure declared externally
                    let d = revWs.Measures.AllocBaseDim()
                    if n.Right >= 1 then
                        let tok = curTokens.[curExtra.[n.Left + n.Right - 1]]
                        syms.Add(curFileIdx, tok.Start, tok.Length, curBase + nodeId, d, 0, -1, SymKind.Measure, 0uy) |> ignore
                    d
            | NodeKind.TypeParen -> this.ResolveMeasureExpr(n.Left, depth + 1)
            | NodeKind.TypeMeasureProd ->
                let a = this.ResolveMeasureExpr(n.Left, depth + 1)
                let b = this.ResolveMeasureExpr(n.Right, depth + 1)
                let r = revWs.Measures.Mul(a, b)
                if r < 0 then
                    ws.AddDiag(CompilerDiagCode.MeasureExpOutOfRange, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                    0
                else r
            | NodeKind.TypeTuple | NodeKind.TypeApp | NodeKind.TypeLongIdentApp ->
                // `[<Measure>] type N = kg * m / s^2` parses `*` as `TypeTuple`,
                // and juxtaposition `kg m` or `s m` parses as `TypeApp` / `TypeLongIdentApp`!
                let mutable acc = 0
                for i = 0 to n.Right - 1 do
                    let d = this.ResolveMeasureExpr(curExtra.[n.Left + i], depth + 1)
                    let next = revWs.Measures.Mul(acc, d)
                    if next < 0 then
                        ws.AddDiag(CompilerDiagCode.MeasureExpOutOfRange, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                        acc <- 0
                    else acc <- next
                acc
            | NodeKind.TypeMeasureDivide ->
                let a = this.ResolveMeasureExpr(n.Left, depth + 1)
                let b = this.ResolveMeasureExpr(n.Right, depth + 1)
                let r = revWs.Measures.Div(a, b)
                if r < 0 then
                    ws.AddDiag(CompilerDiagCode.MeasureExpOutOfRange, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                    0
                else r
            | NodeKind.TypeMeasurePower ->
                let a = this.ResolveMeasureExpr(n.Left, depth + 1)
                let mutable isNeg = byte ((n.Header >>> 8) &&& 0xFF) <> 0uy
                let mutable expNode = n.Right
                if expNode >= 0 && expNode < curNodeCount && byte (curNodes.[expNode].Header &&& 0xFF) = NodeKind.TypeParen then
                    if byte ((curNodes.[expNode].Header >>> 8) &&& 0xFF) <> 0uy then isNeg <- not isNeg
                    expNode <- curNodes.[expNode].Left
                let mutable expVal = 1
                if expNode >= 0 && expNode < curNodeCount then
                    let en = curNodes.[expNode]
                    if en.Token >= 0 && en.Token < curTokenCount then
                        let et = curTokens.[en.Token]
                        let mutable parsed = 0
                        if tryParseSmallIntUtf8 curSource et.Start et.Length &parsed then
                            expVal <- if isNeg then -parsed else parsed
                        else
                            ws.AddDiag(CompilerDiagCode.MeasureExpOutOfRange, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                let r = revWs.Measures.Pow(a, expVal)
                if r < 0 then
                    ws.AddDiag(CompilerDiagCode.MeasureExpOutOfRange, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                    0
                else r
            | _ -> 0

    member private this.ResolveTypeNode(nodeId: int, depth: int) : int =
        if nodeId < 0 || nodeId >= curNodeCount || depth > 48 then PrimType.Unknown
        else
            let n = curNodes.[nodeId]
            let k = byte (n.Header &&& 0xFF)
            let ty =
                match k with
                | NodeKind.TypeLongIdent ->
                    if n.Right = 0 then PrimType.Unit
                    else
                        let lastSpan = this.TokSpan(curExtra.[n.Left + n.Right - 1])
                        if isForbiddenWidthType lastSpan then
                            ws.AddDiag(CompilerDiagCode.WidthNamedTypeForbidden, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                            PrimType.Error
                        elif spanEq lastSpan "null"B then
                            ws.AddDiag(CompilerDiagCode.NullLiteralForbidden, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                            PrimType.Error
                        elif isRetiredPtrName lastSpan then
                            ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                            PrimType.Error
                        else
                            let sym = this.ResolveLongIdentTokens(n.Left, n.Right, SymKind.Type)
                            if sym >= 0 then
                                let e = syms.Entries.[sym]
                                if e.GlobalNodeId >= 0 then
                                    revWs.RefTarget.[curBase + nodeId] <- e.GlobalNodeId
                                e.TypeId
                            else
                                if spanEq lastSpan "int"B then PrimType.Int
                                elif spanEq lastSpan "string"B then PrimType.String
                                elif spanEq lastSpan "bool"B then PrimType.Bool
                                elif spanEq lastSpan "unit"B then PrimType.Unit
                                elif spanEq lastSpan "Effect"B then ts.MakeNamed(PhgTypeKind.Effect, 0, 0)
                                elif spanEq lastSpan "Owner"B then ts.MakeNamed(PhgTypeKind.Owner, 0, 0)
                                elif spanEq lastSpan "JsValue"B then ts.MakeNamed(PhgTypeKind.JsValue, 0, 0)
                                elif spanEq lastSpan "CredToken"B then ts.MakeNamed(PhgTypeKind.CredToken, 0, 0)
                                elif spanEq lastSpan "Subscription"B then ts.MakeNamed(PhgTypeKind.Subscription, 0, 0)
                                else ts.FreshVar(curLevel)
                | NodeKind.TypeVar ->
                    let span = this.TokSpan(n.Token)
                    let sym = syms.TryFind(span, SymKind.Type)
                    if sym >= 0 then syms.Entries.[sym].TypeId
                    else
                        let fv = ts.FreshVar(curLevel)
                        let t = curTokens.[n.Token]
                        syms.Add(curFileIdx, t.Start, t.Length, curBase + nodeId, fv, curLevel, -1, SymKind.Type, 0uy) |> ignore
                        fv
                | NodeKind.TypeAnon -> ts.FreshVar(curLevel)
                | NodeKind.TypeParen ->
                    let fl = byte ((n.Header >>> 8) &&& 0xFF)
                    if fl = 1uy && n.Right >= 1 then
                        let baseSp = scratchSp
                        ws.EnsureScratch(baseSp + n.Right, baseSp)
                        scratchSp <- baseSp + n.Right
                        for i = 0 to n.Right - 1 do
                            ws.ScratchInts.[baseSp + i] <- this.ResolveTypeNode(curExtra.[n.Left + i], depth + 1)
                        let res = ts.MakeTuple(ReadOnlySpan<int>(ws.ScratchInts, baseSp, n.Right))
                        scratchSp <- baseSp
                        res
                    else
                        this.ResolveTypeNode(n.Left, depth + 1)
                | NodeKind.TypeFun ->
                    let a = this.ResolveTypeNode(n.Left, depth + 1)
                    let b = this.ResolveTypeNode(n.Right, depth + 1)
                    ts.MakeFun(a, b)
                | NodeKind.TypeTuple ->
                    let cnt = n.Right
                    if cnt <= 0 then PrimType.Unit
                    else
                        let baseSp = scratchSp
                        ws.EnsureScratch(baseSp + cnt, baseSp)
                        scratchSp <- baseSp + cnt
                        for i = 0 to cnt - 1 do
                            ws.ScratchInts.[baseSp + i] <- this.ResolveTypeNode(curExtra.[n.Left + i], depth + 1)
                        let res = ts.MakeTuple(ReadOnlySpan<int>(ws.ScratchInts, baseSp, cnt))
                        scratchSp <- baseSp
                        res
                | NodeKind.TypeArray ->
                    let elem = this.ResolveTypeNode(n.Left, depth + 1)
                    let rank = max 1 (int (byte ((n.Header >>> 8) &&& 0xFF)))
                    ts.MakeUnary(PhgTypeKind.Array, elem, rank)
                | NodeKind.TypeStaticConst ->
                    let mutable parsed = 0
                    if n.Token >= 0 && n.Token < curTokenCount then
                        let t = curTokens.[n.Token]
                        tryParseSmallIntUtf8 curSource t.Start t.Length &parsed |> ignore
                    ts.MakeNamed(PhgTypeKind.NamedApp, -1000 - parsed, 0)
                | NodeKind.TypeApp | NodeKind.TypeLongIdentApp ->
                    if n.Right >= 1 then
                        let headId = curExtra.[n.Left]
                        let headNode = curNodes.[headId]
                        let headSpan =
                            if byte (headNode.Header &&& 0xFF) = NodeKind.TypeLongIdent && headNode.Right >= 1 then
                                this.TokSpan(curExtra.[headNode.Left + headNode.Right - 1])
                            else ReadOnlySpan<byte>.Empty
                        let arg0 = if n.Right >= 2 then this.ResolveTypeNode(curExtra.[n.Left + 1], depth + 1) else ts.FreshVar(curLevel)
                        if spanEq headSpan "list"B then ts.MakeUnary(PhgTypeKind.List, arg0, 0)
                        elif spanEq headSpan "array"B then
                            if n.Right > 2 then
                                // Sized/placed Clef array: `array<int, 4, Stack>`
                                let argCnt = n.Right - 1
                                let baseSp = scratchSp
                                ws.EnsureScratch(baseSp + argCnt, baseSp)
                                scratchSp <- baseSp + argCnt
                                ws.ScratchInts.[baseSp] <- arg0
                                for i = 1 to argCnt - 1 do
                                    ws.ScratchInts.[baseSp + i] <- this.ResolveTypeNode(curExtra.[n.Left + 1 + i], depth + 1)
                                let res = ts.MakeNamedApp(ws.PlacedArrayTypeSym, ReadOnlySpan<int>(ws.ScratchInts, baseSp, argCnt))
                                scratchSp <- baseSp
                                res
                            else ts.MakeUnary(PhgTypeKind.Array, arg0, 1)
                        elif spanEq headSpan "seq"B then ts.MakeUnary(PhgTypeKind.Seq, arg0, 0)
                        elif spanEq headSpan "option"B || spanEq headSpan "voption"B then ts.MakeUnary(PhgTypeKind.Option, arg0, 0)
                        elif spanEq headSpan "byref"B then ts.MakeUnary(PhgTypeKind.ByRef, arg0, 0)
                        elif spanEq headSpan "inref"B then ts.MakeUnary(PhgTypeKind.ByRef, arg0, 1)
                        elif spanEq headSpan "outref"B then ts.MakeUnary(PhgTypeKind.ByRef, arg0, 2)
                        elif isRetiredPtrName headSpan then
                            ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                            PrimType.Error
                        elif isForbiddenWidthType headSpan then
                            ws.AddDiag(CompilerDiagCode.WidthNamedTypeForbidden, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                            PrimType.Error
                        elif spanEq headSpan "Result"B && n.Right >= 3 then
                            let arg1 = this.ResolveTypeNode(curExtra.[n.Left + 2], depth + 1)
                            ts.MakeResult(arg0, arg1)
                        elif spanEq headSpan "Map"B && n.Right >= 3 then
                            let arg1 = this.ResolveTypeNode(curExtra.[n.Left + 2], depth + 1)
                            ts.MakeMap(arg0, arg1)
                        elif spanEq headSpan "Set"B then ts.MakeUnary(PhgTypeKind.Set, arg0, 0)
                        elif spanEq headSpan "Async"B then ts.MakeUnary(PhgTypeKind.Async, arg0, 0)
                        elif spanEq headSpan "CHandle"B then ts.MakeUnary(PhgTypeKind.CHandle, arg0, 0)
                        elif spanEq headSpan "FnPtr"B then ts.MakeUnary(PhgTypeKind.FnPtr, arg0, 0)
                        elif spanEq headSpan "ReadOnlyView"B then ts.MakeUnary(PhgTypeKind.ReadOnlyView, arg0, 0)
                        elif spanEq headSpan "View"B then ts.MakeUnary(PhgTypeKind.View, arg0, 3)
                        elif spanEq headSpan "WriteOnlyView"B then ts.MakeUnary(PhgTypeKind.View, arg0, 2)
                        elif spanEq headSpan "Arena"B then ts.MakeUnary(PhgTypeKind.Arena, arg0, 0)
                        elif spanEq headSpan "Incremental"B || spanEq headSpan "Memo"B then ts.MakeUnary(PhgTypeKind.Incremental, arg0, 0)
                        elif spanEq headSpan "Signal"B then ts.MakeUnary(PhgTypeKind.Signal, arg0, 0)
                        elif spanEq headSpan "Store"B then ts.MakeUnary(PhgTypeKind.Store, arg0, 0)
                        elif spanEq headSpan "JsRef"B then ts.MakeUnary(PhgTypeKind.JsRef, arg0, 0)
                        elif spanEq headSpan "Handle"B then ts.MakeUnary(PhgTypeKind.MbsHandle, arg0, 0)
                        elif spanEq headSpan "MBS"B then ts.MakeUnary(PhgTypeKind.MbsHandle, arg0, 1)
                        elif spanEq headSpan "Observable"B then ts.MakeUnary(PhgTypeKind.Observable, arg0, 0)
                        elif spanEq headSpan "ActorRef"B then ts.MakeUnary(PhgTypeKind.ActorRef, arg0, 0)
                        elif spanEq headSpan "ReplyChannel"B then ts.MakeUnary(PhgTypeKind.ReplyChannel, arg0, 0)
                        elif spanEq headSpan "Neg"B then ts.MakeUnary(PhgTypeKind.Neg, arg0, 0)
                        elif spanEq headSpan "Frac"B then ts.MakeUnary(PhgTypeKind.Frac, arg0, 0)
                        elif spanEq headSpan "Multivector"B then
                            // `Multivector<'A, 'P>`: resolve algebra ID & parity measure (`1`=0, `parity`=dimId, `_`=-1)
                            let rAlg = ts.Find(arg0)
                            let algId =
                                if rAlg >= 0 && ts.Kinds.[rAlg] = PhgTypeKind.NamedApp then
                                    let symId = ts.Data0.[rAlg]
                                    if symId >= 0 && symId < syms.Count then
                                        let gDecl = syms.Entries.[symId].GlobalNodeId
                                        let mutable foundAlg = -1
                                        for ai = 0 to revWs.Grades.AlgebraCount - 1 do
                                            if revWs.Grades.Algebras.[ai].DeclNodeG = gDecl then foundAlg <- ai
                                        foundAlg
                                    else -1
                                else -1
                            let parDim =
                                if n.Right >= 3 then
                                    let pNode = curExtra.[n.Left + 2]
                                    if pNode >= 0 && pNode < curNodeCount && byte (curNodes.[pNode].Header &&& 0xFF) = NodeKind.TypeAnon then -1
                                    else this.ResolveMeasureExpr(pNode, 0)
                                else -1
                            ts.MakeUnary(PhgTypeKind.Multivector, algId, parDim)
                        elif spanEq headSpan "Expr"B then ts.MakeUnary(PhgTypeKind.ExprQuote, arg0, 0)
                        else
                            let baseTy = this.ResolveTypeNode(headId, depth + 1)
                            let rBase = ts.Find(baseTy)
                            let bk = ts.Kinds.[rBase]
                            if isNumericKind bk && n.Right >= 2 then
                                // Measured numeric type: `int<distance>`, `float<m/s>`!
                                let dimId = this.ResolveMeasureExpr(curExtra.[n.Left + 1], 0)
                                if dimId = 0 then baseTy else ts.MakeMeasure(baseTy, dimId)
                            elif bk = PhgTypeKind.NamedApp && n.Right >= 2 then
                                // Parameterized nominal / phantom type: `CHandle<FdTag, Owned>` / `MemView<int, ReadOnly>`
                                let argCnt = n.Right - 1
                                let baseSp = scratchSp
                                ws.EnsureScratch(baseSp + argCnt, baseSp)
                                scratchSp <- baseSp + argCnt
                                ws.ScratchInts.[baseSp] <- arg0
                                for i = 1 to argCnt - 1 do
                                    ws.ScratchInts.[baseSp + i] <- this.ResolveTypeNode(curExtra.[n.Left + 1 + i], depth + 1)
                                let res = ts.MakeNamedApp(ts.Data0.[rBase], ReadOnlySpan<int>(ws.ScratchInts, baseSp, argCnt))
                                scratchSp <- baseSp
                                res
                            else
                                baseTy
                    else PrimType.Unknown
                | NodeKind.TypeSigParam -> this.ResolveTypeNode(n.Left, depth + 1)
                | NodeKind.TypeWithConstraints ->
                    if n.Right >= 1 then this.ResolveTypeNode(curExtra.[n.Left], depth + 1) else PrimType.Unknown
                | NodeKind.TypeHashConstraint -> this.ResolveTypeNode(n.Left, depth + 1)
                | NodeKind.TypeWithNull ->
                    ws.AddDiag(CompilerDiagCode.NullLiteralForbidden, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                    this.ResolveTypeNode(n.Left, depth + 1)
                | _ -> PrimType.Unknown
            this.RecordType(nodeId, ty)

    // ------------------------------------------------------------------------
    // Pass 1: Cross-File Hoisting (Modules, Measures, Records, Unions, Enums, Vals)
    // ------------------------------------------------------------------------
    member private this.HoistTypeDefn(tdId: int, ownerModSym: int, fallbackAttrsId: int) =
        if tdId < 0 || tdId >= curNodeCount then ()
        else
            let td = curNodes.[tdId]
            if td.Right >= 2 then
                let nameId = curExtra.[td.Left]
                let reprId = curExtra.[td.Left + 1]
                let rawAttrsId = if td.Right >= 5 then curExtra.[td.Left + 4] else -1
                let attrsId = if rawAttrsId >= 0 then rawAttrsId else fallbackAttrsId
                if nameId >= 0 && nameId < curNodeCount then
                    let nn = curNodes.[nameId]
                    if byte (nn.Header &&& 0xFF) = NodeKind.ExprLongIdent && nn.Right >= 1 then
                        let tokIdx = curExtra.[nn.Left + nn.Right - 1]
                        let tok = curTokens.[tokIdx]
                        let isMeasure = hasAttributeName &arenas.[curFileIdx] attrsId "Measure"B
                        let struct (isAlg, algP, algQ, algR) = tryParseAlgebraAttr &arenas.[curFileIdx] attrsId
                        if isMeasure then
                            let isAbbrev = reprId >= 0 && reprId < curNodeCount && byte (curNodes.[reprId].Header &&& 0xFF) = NodeKind.ReprAbbrev
                            if isAbbrev then
                                let existing = syms.TryFindOwned(ownerModSym, ReadOnlySpan<byte>(curSource, tok.Start, tok.Length))
                                let mSym =
                                    if existing >= 0 && syms.Entries.[existing].Kind = SymKind.Measure then existing
                                    else syms.Add(curFileIdx, tok.Start, tok.Length, curBase + tdId, -2, 0, ownerModSym, SymKind.Measure, 0uy)
                                this.ResolveMeasureAbbrevSym(mSym, 0) |> ignore
                            else
                                let mName = ReadOnlySpan<byte>(curSource, tok.Start, tok.Length)
                                // `parity` measure generator carries Z_2 torsion (`parity * parity ≡ 1`, `grade-discipline.md` §2.2)
                                let dimId =
                                    if spanEq mName "parity"B then revWs.Measures.AllocTorsionBaseDim(2)
                                    else revWs.Measures.AllocBaseDim()
                                syms.Add(curFileIdx, tok.Start, tok.Length, curBase + tdId, dimId, 0, ownerModSym, SymKind.Measure, 0uy) |> ignore
                            this.RecordType(tdId, PrimType.Unit) |> ignore
                        elif isAlg then
                            let algName = System.Text.Encoding.UTF8.GetString(curSource, tok.Start, tok.Length)
                            // Ensure Z_2 torsion `parity` measure generator exists in scope (`spec/grade-discipline.md` §2.1)
                            let existingParity = syms.TryFind("parity"B, SymKind.Measure)
                            let parityDimId =
                                if existingParity >= 0 then syms.Entries.[existingParity].TypeId
                                else
                                    let pd = revWs.Measures.AllocTorsionBaseDim(2)
                                    syms.AddBuiltin("parity"B, SymKind.Measure, pd, 0) |> ignore
                                    pd
                            let _algId = revWs.Grades.AddAlgebra(algP, algQ, algR, curBase + tdId, parityDimId, algName)
                            let tySymId = syms.Add(curFileIdx, tok.Start, tok.Length, curBase + tdId, PrimType.Unknown, 0, ownerModSym, SymKind.Type, 0uy)
                            let typeId = ts.MakeNamed(PhgTypeKind.NamedApp, tySymId, 0)
                            syms.UpdateType(tySymId, typeId, 0)
                            this.RecordType(tdId, typeId) |> ignore
                        else
                            let rk = if reprId >= 0 && reprId < curNodeCount then byte (curNodes.[reprId].Header &&& 0xFF) else NodeKind.ReprNone
                            let tyKind =
                                match rk with
                                | NodeKind.ReprRecord -> PhgTypeKind.Record
                                | NodeKind.ReprUnion -> PhgTypeKind.Union
                                | NodeKind.ReprEnum -> PhgTypeKind.Enum
                                | _ -> PhgTypeKind.NamedApp
                            // Register type symbol first so recursive types resolve to themselves
                            let tySymId = syms.Add(curFileIdx, tok.Start, tok.Length, curBase + tdId, PrimType.Unknown, 0, ownerModSym, SymKind.Type, 0uy)
                            let typeId =
                                if rk = NodeKind.ReprAbbrev && reprId >= 0 then
                                    this.ResolveTypeNode(curNodes.[reprId].Left, 0)
                                elif rk = NodeKind.ReprRecord && reprId >= 0 && reprId < curNodeCount then
                                    ts.MakeNamed(tyKind, tySymId, curNodes.[reprId].Right)
                                else
                                    ts.MakeNamed(tyKind, tySymId, 0)
                            syms.UpdateType(tySymId, typeId, 0)
                            this.RecordType(tdId, typeId) |> ignore

                            // Register record fields / union cases / enum cases
                            if reprId >= 0 && reprId < curNodeCount then
                                let rn = curNodes.[reprId]
                                this.RecordType(reprId, typeId) |> ignore
                                match rk with
                                | NodeKind.ReprRecord ->
                                    for j = 0 to rn.Right - 1 do
                                        let rfId = curExtra.[rn.Left + j]
                                        if rfId >= 0 && rfId < curNodeCount then
                                            let rf = curNodes.[rfId]
                                            let fTokIdx = rf.Header >>> 16
                                            if fTokIdx >= 0 && fTokIdx < curTokenCount then
                                                let ft = curTokens.[fTokIdx]
                                                let fTy = this.ResolveTypeNode(rf.Left, 0)
                                                this.RecordType(rfId, fTy) |> ignore
                                                // Owned by record type symbol (for `r.Field` and `{ Field = v }`)
                                                syms.Add(curFileIdx, ft.Start, ft.Length, curBase + rfId, fTy, 0, tySymId, SymKind.Field, byte ((rf.Header >>> 8) &&& 0xFF)) |> ignore
                                | NodeKind.ReprUnion ->
                                    for j = 0 to rn.Right - 1 do
                                        let ucId = curExtra.[rn.Left + j]
                                        if ucId >= 0 && ucId < curNodeCount then
                                            let uc = curNodes.[ucId]
                                            let cTokIdx = uc.Header >>> 16
                                            if cTokIdx >= 0 && cTokIdx < curTokenCount then
                                                let ct = curTokens.[cTokIdx]
                                                let hasPayload = byte ((uc.Header >>> 8) &&& 0xFF) <> 0uy
                                                let ctorTy =
                                                    if hasPayload && uc.Left >= 0 then
                                                        let payTy = this.ResolveTypeNode(uc.Left, 0)
                                                        ts.MakeFun(payTy, typeId)
                                                    else typeId
                                                this.RecordType(ucId, ctorTy) |> ignore
                                                syms.Add(curFileIdx, ct.Start, ct.Length, curBase + ucId, ctorTy, 0, ownerModSym, SymKind.UnionCase, 0uy) |> ignore
                                                // Also register owned by union type itself for `UnionType.Case` qualified access!
                                                syms.Add(curFileIdx, ct.Start, ct.Length, curBase + ucId, ctorTy, 0, tySymId, SymKind.UnionCase, 0uy) |> ignore
                                | NodeKind.ReprEnum ->
                                    for j = 0 to rn.Right - 1 do
                                        let ecId = curExtra.[rn.Left + j]
                                        if ecId >= 0 && ecId < curNodeCount then
                                            let ec = curNodes.[ecId]
                                            let cTokIdx = ec.Header >>> 16
                                            if cTokIdx >= 0 && cTokIdx < curTokenCount then
                                                let ct = curTokens.[cTokIdx]
                                                this.RecordType(ecId, typeId) |> ignore
                                                syms.Add(curFileIdx, ct.Start, ct.Length, curBase + ecId, typeId, 0, tySymId, SymKind.Value, 0uy) |> ignore
                                | _ -> ()

    member private this.HoistDecls(start: int, count: int, ownerModSym: int, firstDeclAttrs: int) =
        for j = 0 to count - 1 do
            let dId = curExtra.[start + j]
            let fbAttrs = if j = 0 then firstDeclAttrs else -1
            if dId >= 0 && dId < curNodeCount then
                let dn = curNodes.[dId]
                match byte (dn.Header &&& 0xFF) with
                | NodeKind.TypesDecl ->
                    // Pre-register any measure abbreviations in this `type ... and ...` group for mutual cycle detection!
                    for ti = 0 to dn.Right - 1 do
                        let tdId = curExtra.[dn.Left + ti]
                        if tdId >= 0 && tdId < curNodeCount then
                            let td = curNodes.[tdId]
                            if td.Right >= 5 then
                                let rawAttrs = curExtra.[td.Left + 4]
                                let attrsId = if rawAttrs >= 0 then rawAttrs elif ti = 0 then fbAttrs else -1
                                if hasAttributeName &arenas.[curFileIdx] attrsId "Measure"B then
                                    let reprId = curExtra.[td.Left + 1]
                                    if reprId >= 0 && reprId < curNodeCount && byte (curNodes.[reprId].Header &&& 0xFF) = NodeKind.ReprAbbrev then
                                        let nameId = curExtra.[td.Left]
                                        if nameId >= 0 && nameId < curNodeCount then
                                            let nn = curNodes.[nameId]
                                            if byte (nn.Header &&& 0xFF) = NodeKind.ExprLongIdent && nn.Right >= 1 then
                                                let tok = curTokens.[curExtra.[nn.Left + nn.Right - 1]]
                                                syms.Add(curFileIdx, tok.Start, tok.Length, curBase + tdId, -2, 0, ownerModSym, SymKind.Measure, 0uy) |> ignore
                    for ti = 0 to dn.Right - 1 do
                        this.HoistTypeDefn(curExtra.[dn.Left + ti], ownerModSym, (if ti = 0 then fbAttrs else -1))
                | NodeKind.NestedModule ->
                    let nameTok = dn.Header >>> 16
                    let mSym =
                        if nameTok >= 0 && nameTok < curTokenCount then
                            let t = curTokens.[nameTok]
                            let span = ReadOnlySpan<byte>(curSource, t.Start, t.Length)
                            let existing =
                                if ownerModSym >= 0 then syms.TryFindOwned(ownerModSym, span, SymKind.Module)
                                else syms.TryFind(span, SymKind.Module)
                            if existing >= 0 then existing
                            else syms.Add(curFileIdx, t.Start, t.Length, curBase + dId, PrimType.Unit, 0, ownerModSym, SymKind.Module, 0uy)
                        else ownerModSym
                    if dn.Right > 1 then this.HoistDecls(dn.Left + 1, dn.Right - 1, mSym, -1)
                | NodeKind.ValDecl ->
                    let fl = byte ((dn.Header >>> 8) &&& 0xFF)
                    let nameTok = dn.Header >>> 16
                    if nameTok >= 0 && nameTok < curTokenCount then
                        let t = curTokens.[nameTok]
                        let vTy =
                            if (fl &&& 64uy) <> 0uy && dn.Right >= 4 then
                                // Pre-hoist callable foreign-extern `val`; full param/return types resolved in Pass 2 after all types are hoisted!
                                ts.FreshVar(0)
                            elif (fl &&& 128uy) <> 0uy && dn.Right >= 1 then
                                let retTy = this.ResolveTypeNode(curExtra.[dn.Left], 0)
                                let mutable fnTy = retTy
                                for pi = dn.Right - 1 downto 2 do
                                    let pTy = this.ResolveTypeNode(curExtra.[dn.Left + pi], 0)
                                    fnTy <- ts.MakeFun(pTy, fnTy)
                                fnTy
                            else
                                ts.FreshVar(0)
                        this.RecordType(dId, vTy) |> ignore
                        syms.Add(curFileIdx, t.Start, t.Length, curBase + dId, vTy, 0, ownerModSym, SymKind.Value, 0uy) |> ignore
                | NodeKind.ExceptionDecl ->
                    ws.AddDiag(CompilerDiagCode.ExceptionSyntaxDisallowed, CompilerSeverity.Error, curFileIdx, dId, 0)
                    let nameTok = dn.Header >>> 16
                    if nameTok >= 0 && nameTok < curTokenCount then
                        let t = curTokens.[nameTok]
                        let exTy =
                            if dn.Left >= 0 then ts.MakeFun(this.ResolveTypeNode(dn.Left, 0), PrimType.Unknown)
                            else PrimType.Unknown
                        syms.Add(curFileIdx, t.Start, t.Length, curBase + dId, exTy, 0, ownerModSym, SymKind.UnionCase, 0uy) |> ignore
                | _ -> ()

    member private this.RunPass1() =
        for f = 0 to fileCount - 1 do
            this.SetFile(f)
            let root = arenas.[f].Root
            if root >= 0 && root < curNodeCount then
                let rn = curNodes.[root]
                for i = 0 to rn.Right - 1 do
                    let topId = curExtra.[rn.Left + i]
                    if topId >= 0 && topId < curNodeCount then
                        let tn = curNodes.[topId]
                        let tk = byte (tn.Header &&& 0xFF)
                        if (tk = NodeKind.Module || tk = NodeKind.Namespace) && tn.Right >= 2 then
                            let nameId = curExtra.[tn.Left]
                            let mutable modSym = -1
                            if nameId >= 0 && nameId < curNodeCount then
                                let nn = curNodes.[nameId]
                                if byte (nn.Header &&& 0xFF) = NodeKind.ExprLongIdent && nn.Right >= 1 then
                                    for seg = 0 to nn.Right - 1 do
                                        let tok = curTokens.[curExtra.[nn.Left + seg]]
                                        let segSpan = ReadOnlySpan<byte>(curSource, tok.Start, tok.Length)
                                        let existing = if modSym >= 0 then syms.TryFindOwned(modSym, segSpan, SymKind.Module) else syms.TryFind(segSpan, SymKind.Module)
                                        if existing >= 0 then modSym <- existing
                                        else modSym <- syms.Add(f, tok.Start, tok.Length, curBase + topId, PrimType.Unit, 0, modSym, SymKind.Module, 0uy)
                            let fbAttrs = if nameId < 0 then curExtra.[tn.Left + 1] else -1
                            this.HoistDecls(tn.Left + 2, tn.Right - 2, modSym, fbAttrs)

    // ------------------------------------------------------------------------
    // Pattern Typing & Scoped Binding
    // ------------------------------------------------------------------------
    member private this.CheckPattern(patId: int, expectedTy: int, defNodeOverride: int, genLevel: int, ownerMod: int, depth: int) : int =
        if patId < 0 || patId >= curNodeCount || depth > 48 then expectedTy
        else
            let p = curNodes.[patId]
            let pk = byte (p.Header &&& 0xFF)
            let defGid = if defNodeOverride >= 0 then defNodeOverride else curBase + patId
            let ty =
                match pk with
                | NodeKind.PatWild -> expectedTy
                | NodeKind.PatUnit ->
                    this.UnifyOrDiag(patId, expectedTy, PrimType.Unit, CompilerDiagCode.TypeMismatch)
                    PrimType.Unit
                | NodeKind.PatNull -> expectedTy
                | NodeKind.PatConst ->
                    let fl = byte ((p.Header >>> 8) &&& 0xFF)
                    let litTok = if fl = 1uy && p.Left >= 0 then p.Left else p.Token
                    if litTok >= 0 && litTok < curTokenCount then
                        let t = curTokens.[litTok]
                        if hasForbiddenNumericSuffix curSource t.Start t.Length t.Kind then
                            ws.AddDiag(CompilerDiagCode.LiteralSuffixForbidden, CompilerSeverity.Error, curFileIdx, patId, 0)
                        elif t.Kind = TokKind.String || t.Kind = TokKind.InterpFull then
                            let inner = unquoteStringSpan curSource t.Start t.Length
                            revWs.StringPoolId.[curBase + patId] <- revWs.Strings.Intern(inner)
                    let litTy = inferLiteralType &arenas.[curFileIdx] litTok
                    this.UnifyOrDiag(patId, expectedTy, litTy, CompilerDiagCode.TypeMismatch)
                    litTy
                | NodeKind.PatNamed ->
                    let fl = byte ((p.Header >>> 8) &&& 0xFF)
                    if fl = 2uy then expectedTy // Active pattern
                    elif p.Token >= 0 && p.Token < curTokenCount then
                        let t = curTokens.[p.Token]
                        if t.Kind = TokKind.Ident && t.Length = 4 && spanEq (ReadOnlySpan<byte>(curSource, t.Start, t.Length)) "null"B then
                            ws.AddDiag(CompilerDiagCode.NullLiteralForbidden, CompilerSeverity.Error, curFileIdx, patId, 0)
                        elif t.Kind = TokKind.Ident && t.Length > 0 then
                            syms.Add(curFileIdx, t.Start, t.Length, defGid, expectedTy, genLevel, ownerMod, SymKind.Value, fl) |> ignore
                        expectedTy
                    else expectedTy
                | NodeKind.PatOptionalVal ->
                    let optTy = ts.MakeUnary(PhgTypeKind.Option, ts.FreshVar(curLevel), 0)
                    if p.Token >= 0 && p.Token < curTokenCount then
                        let t = curTokens.[p.Token]
                        syms.Add(curFileIdx, t.Start, t.Length, defGid, optTy, genLevel, ownerMod, SymKind.Value, 0uy) |> ignore
                    optTy
                | NodeKind.PatParen ->
                    this.CheckPattern(p.Left, expectedTy, defNodeOverride, genLevel, ownerMod, depth + 1)
                | NodeKind.PatTyped ->
                    let annTy = this.ResolveTypeNode(p.Right, 0)
                    this.UnifyOrDiag(patId, expectedTy, annTy, CompilerDiagCode.TypeMismatch)
                    this.CheckPattern(p.Left, annTy, defNodeOverride, genLevel, ownerMod, depth + 1)
                | NodeKind.PatAttrib ->
                    this.CheckPattern(p.Right, expectedTy, defNodeOverride, genLevel, ownerMod, depth + 1)
                | NodeKind.PatAs ->
                    let t1 = this.CheckPattern(p.Left, expectedTy, defNodeOverride, genLevel, ownerMod, depth + 1)
                    this.CheckPattern(p.Right, t1, -1, genLevel, ownerMod, depth + 1) |> ignore
                    t1
                | NodeKind.PatTuple ->
                    let cnt = p.Right
                    if cnt <= 0 then expectedTy
                    else
                        let baseSp = scratchSp
                        ws.EnsureScratch(baseSp + cnt, baseSp)
                        scratchSp <- baseSp + cnt
                        for i = 0 to cnt - 1 do
                            ws.ScratchInts.[baseSp + i] <- ts.FreshVar(curLevel)
                        let tupTy = ts.MakeTuple(ReadOnlySpan<int>(ws.ScratchInts, baseSp, cnt))
                        this.UnifyOrDiag(patId, expectedTy, tupTy, CompilerDiagCode.TypeMismatch)
                        for i = 0 to cnt - 1 do
                            let elemExpected = ts.Find(ws.ScratchInts.[baseSp + i])
                            this.CheckPattern(curExtra.[p.Left + i], elemExpected, -1, genLevel, ownerMod, depth + 1) |> ignore
                        scratchSp <- baseSp
                        tupTy
                | NodeKind.PatCons ->
                    let elemTy = ts.FreshVar(curLevel)
                    let listTy = ts.MakeUnary(PhgTypeKind.List, elemTy, 0)
                    this.UnifyOrDiag(patId, expectedTy, listTy, CompilerDiagCode.TypeMismatch)
                    this.CheckPattern(p.Left, elemTy, -1, genLevel, ownerMod, depth + 1) |> ignore
                    this.CheckPattern(p.Right, listTy, -1, genLevel, ownerMod, depth + 1) |> ignore
                    listTy
                | NodeKind.PatList | NodeKind.PatArray ->
                    let elemTy = ts.FreshVar(curLevel)
                    let colTy = if pk = NodeKind.PatList then ts.MakeUnary(PhgTypeKind.List, elemTy, 0) else ts.MakeUnary(PhgTypeKind.Array, elemTy, 1)
                    this.UnifyOrDiag(patId, expectedTy, colTy, CompilerDiagCode.TypeMismatch)
                    for i = 0 to p.Right - 1 do
                        this.CheckPattern(curExtra.[p.Left + i], elemTy, -1, genLevel, ownerMod, depth + 1) |> ignore
                    colTy
                | NodeKind.PatOr | NodeKind.PatAnds ->
                    let t1 = this.CheckPattern(p.Left, expectedTy, -1, genLevel, ownerMod, depth + 1)
                    this.CheckPattern(p.Right, t1, -1, genLevel, ownerMod, depth + 1)
                | NodeKind.PatLongIdent ->
                    let fl = byte ((p.Header >>> 8) &&& 0xFF)
                    if fl = 0uy then
                        // A bare single-identifier `let` binding head (`defNodeOverride >= 0`) ALWAYS introduces
                        // a new value binding (shadowing any outer union case or literal); only non-binding patterns
                        // (e.g. `match` clauses) resolve bare uppercase identifiers against existing constructors/literals.
                        let isBindingDefHead = defNodeOverride >= 0 && p.Right <= 1
                        let sym =
                            if isBindingDefHead then -1
                            elif p.Right >= 1 then this.ResolveLongIdentTokens(p.Left, p.Right, 255uy)
                            elif p.Token >= 0 && p.Token < curTokenCount then this.LookupUnqualified(this.TokSpan(p.Token), 255uy)
                            else -1
                        if sym >= 0 && (syms.Entries.[sym].Kind = SymKind.UnionCase || syms.Entries.[sym].Kind = SymKind.Value) then
                            let e = syms.Entries.[sym]
                            if e.GlobalNodeId >= 0 then
                                revWs.RefTarget.[curBase + patId] <- e.GlobalNodeId
                                this.AddEdge(PhgEdgeClass.Reference, PhgEdgeRole.LexicalRef, 0, e.GlobalNodeId, curBase + patId)
                                referenceEdgeCount <- referenceEdgeCount + 1
                            let cTy = ts.Instantiate(e.TypeId, e.GenLevel, curLevel)
                            this.UnifyOrDiag(patId, expectedTy, cTy, CompilerDiagCode.TypeMismatch)
                            cTy
                        else
                            // Treat as variable binding (e.g. capitalized var name)
                            let tokIdx = if p.Right >= 1 then curExtra.[p.Left + p.Right - 1] else p.Token
                            if tokIdx >= 0 && tokIdx < curTokenCount then
                                let t = curTokens.[tokIdx]
                                syms.Add(curFileIdx, t.Start, t.Length, defGid, expectedTy, genLevel, ownerMod, SymKind.Value, 0uy) |> ignore
                            expectedTy
                    else
                        // Constructor pattern `Some x` or `Node (l, r)`
                        let headId = if p.Right >= 1 then curExtra.[p.Left] else -1
                        let ctorSym =
                            if headId >= 0 && headId < curNodeCount then
                                let hn = curNodes.[headId]
                                if byte (hn.Header &&& 0xFF) = NodeKind.PatLongIdent && hn.Right >= 1 then
                                    this.ResolveLongIdentTokens(hn.Left, hn.Right, SymKind.UnionCase)
                                elif hn.Token >= 0 && hn.Token < curTokenCount then
                                    this.LookupUnqualified(this.TokSpan(hn.Token), SymKind.UnionCase)
                                else -1
                            else -1
                        if ctorSym >= 0 then
                            let e = syms.Entries.[ctorSym]
                            if e.GlobalNodeId >= 0 then
                                revWs.RefTarget.[curBase + patId] <- e.GlobalNodeId
                                this.AddEdge(PhgEdgeClass.Reference, PhgEdgeRole.LexicalRef, 0, e.GlobalNodeId, curBase + patId)
                                referenceEdgeCount <- referenceEdgeCount + 1
                            let instTy = ts.Instantiate(e.TypeId, e.GenLevel, curLevel)
                            let rTy = ts.Find(instTy)
                            if ts.Kinds.[rTy] = PhgTypeKind.Fun then
                                let payTy = ts.Data0.[rTy]
                                let unionTy = ts.Data1.[rTy]
                                this.UnifyOrDiag(patId, expectedTy, unionTy, CompilerDiagCode.TypeMismatch)
                                if p.Right = 2 then
                                    this.CheckPattern(curExtra.[p.Left + 1], payTy, -1, genLevel, ownerMod, depth + 1) |> ignore
                                else
                                    for j = 1 to p.Right - 1 do
                                        this.CheckPattern(curExtra.[p.Left + j], ts.FreshVar(curLevel), -1, genLevel, ownerMod, depth + 1) |> ignore
                                unionTy
                            else
                                this.UnifyOrDiag(patId, expectedTy, instTy, CompilerDiagCode.TypeMismatch)
                                instTy
                        else
                            for j = 1 to p.Right - 1 do
                                this.CheckPattern(curExtra.[p.Left + j], ts.FreshVar(curLevel), -1, genLevel, ownerMod, depth + 1) |> ignore
                            expectedTy
                | NodeKind.PatRecord ->
                    for i = 0 to p.Right - 1 do
                        let rfId = curExtra.[p.Left + i]
                        if rfId >= 0 && rfId < curNodeCount then
                            let rf = curNodes.[rfId]
                            let fTy =
                                if rf.Left >= 0 && rf.Left < curNodeCount then
                                    let idn = curNodes.[rf.Left]
                                    if idn.Right >= 1 then
                                        let fSym = this.LookupUnqualified(this.TokSpan(curExtra.[idn.Left + idn.Right - 1]), SymKind.Field)
                                        if fSym >= 0 then syms.Entries.[fSym].TypeId else ts.FreshVar(curLevel)
                                    else ts.FreshVar(curLevel)
                                else ts.FreshVar(curLevel)
                            this.CheckPattern(rf.Right, fTy, -1, genLevel, ownerMod, depth + 1) |> ignore
                    expectedTy
                | NodeKind.PatIsInst ->
                    this.ResolveTypeNode(p.Left, 0)
                | _ -> expectedTy
            this.RecordType(patId, ty)

    // ------------------------------------------------------------------------
    // Direct-Arena Binding Helper (supports `let`, `let rec`, functions, generalization!)
    // ------------------------------------------------------------------------
    member private this.ExtractBindingNameTok(bindingId: int) : int =
        if bindingId < 0 || bindingId >= curNodeCount then -1
        else
            let bn = curNodes.[bindingId]
            if byte (bn.Header &&& 0xFF) <> NodeKind.Binding || bn.Right < 1 then -1
            else
                let headPat = curExtra.[bn.Left]
                if headPat < 0 || headPat >= curNodeCount then -1
                else
                    let pn = curNodes.[headPat]
                    match byte (pn.Header &&& 0xFF) with
                    | NodeKind.PatNamed -> pn.Token
                    | NodeKind.PatLongIdent ->
                        let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                        if fl = 0uy && pn.Right >= 1 then curExtra.[pn.Left + pn.Right - 1]
                        elif (fl = 1uy || fl = 2uy) && pn.Right >= 1 then
                            let h = curExtra.[pn.Left]
                            if h >= 0 && h < curNodeCount then
                                let hn = curNodes.[h]
                                if byte (hn.Header &&& 0xFF) = NodeKind.PatNamed then hn.Token
                                elif byte (hn.Header &&& 0xFF) = NodeKind.PatLongIdent && hn.Right >= 1 then curExtra.[hn.Left + hn.Right - 1]
                                else hn.Token
                            else -1
                        else pn.Token
                    | _ -> -1

    member private this.HasForeignExternAttr(attrsId: int) : bool =
        if attrsId < 0 || attrsId >= curNodeCount then false
        else
            let al = curNodes.[attrsId]
            if byte (al.Header &&& 0xFF) <> NodeKind.AttributeList then false
            else
                let mutable found = false
                let mutable i = 0
                while i < al.Right && not found do
                    let attrId = curExtra.[al.Left + i]
                    if attrId >= 0 && attrId < curNodeCount then
                        let an = curNodes.[attrId]
                        let idNode = an.Left
                        let tokIdx =
                            if idNode >= 0 && idNode < curNodeCount then
                                let idn = curNodes.[idNode]
                                if byte (idn.Header &&& 0xFF) = NodeKind.ExprLongIdent && idn.Right >= 1 then
                                    curExtra.[idn.Left + idn.Right - 1]
                                else idn.Token
                            else an.Token
                        if tokIdx >= 0 && tokIdx < curTokenCount then
                            let sp = this.TokSpan(tokIdx)
                            if spanEq sp "FidelityExtern"B || spanEq sp "FidelityJsExtern"B then
                                found <- true
                    i <- i + 1
                found

    member private this.CheckSingleBinding(bindingId: int, preboundSym: int, ownerMod: int, depth: int) : int =
        if bindingId < 0 || bindingId >= curNodeCount then PrimType.Unit
        else
            let bn = curNodes.[bindingId]
            if byte (bn.Header &&& 0xFF) <> NodeKind.Binding || bn.Right < 2 then PrimType.Unit
            else
                let headPat = curExtra.[bn.Left]
                let rhsId = curExtra.[bn.Left + 1]
                let retTypeId = if bn.Right >= 3 then curExtra.[bn.Left + 2] else -1
                let rawAttrs = if bn.Right >= 4 then curExtra.[bn.Left + 3] else -1
                if this.HasForeignExternAttr(rawAttrs) then
                    // Spec (`ffi-boundary.md` §5.3): foreign-extern attributes on `let` are forbidden; use bodyless `val`!
                    ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, curFileIdx, bindingId, 0)
                let bFlags = byte ((bn.Header >>> 8) &&& 0xFF)
                let genLevel = curLevel
                let mutable bindingTy = PrimType.Unknown

                let isFunc =
                    if headPat >= 0 && headPat < curNodeCount then
                        let pn = curNodes.[headPat]
                        byte (pn.Header &&& 0xFF) = NodeKind.PatLongIdent &&
                        (let fl = byte ((pn.Header >>> 8) &&& 0xFF) in fl = 1uy || fl = 2uy) &&
                        pn.Right >= 2
                    else false

                // Standard ML/F# Value Restriction: only generalize syntactic values (functions, lambdas, identifiers/type apps);
                // non-value expressions like `let newData = Array.zeroCreate newSize` stay monomorphic so downstream uses refine their element type!
                // Must bump `curLevel` BEFORE resolving `retAnnTy` so type variables in `: 'a` annotations generalize!
                let canGeneralize =
                    isFunc ||
                    (rhsId >= 0 && rhsId < curNodeCount &&
                     let rk = byte (curNodes.[rhsId].Header &&& 0xFF)
                     rk = NodeKind.ExprLambda || rk = NodeKind.ExprMatchLambda || rk = NodeKind.ExprIdent || rk = NodeKind.ExprLongIdent || rk = NodeKind.ExprTypeApp)
                if canGeneralize then curLevel <- curLevel + 1
                let retAnnTy = if retTypeId >= 0 then this.ResolveTypeNode(retTypeId, 0) else -1

                if isFunc then
                    let pn = curNodes.[headPat]
                    let paramCount = pn.Right - 1
                    let mark = syms.Mark()
                    let baseSp = scratchSp
                    ws.EnsureScratch(baseSp + paramCount, baseSp)
                    scratchSp <- baseSp + paramCount
                    for j = 0 to paramCount - 1 do
                        let pTy = ts.FreshVar(curLevel)
                        ws.ScratchInts.[baseSp + j] <- this.CheckPattern(curExtra.[pn.Left + 1 + j], pTy, -1, curLevel, -1, 0)
                    let prevRetTy = curBindingRetTy
                    let expectedRetTy = if retAnnTy >= 0 then retAnnTy else ts.FreshVar(curLevel)
                    curBindingRetTy <- expectedRetTy
                    let rhsTy = this.CheckExpr(rhsId, depth + 1)
                    curBindingRetTy <- prevRetTy
                    this.UnifyOrDiag(bindingId, expectedRetTy, rhsTy, CompilerDiagCode.TypeMismatch)
                    let mutable fnTy = expectedRetTy
                    for j = paramCount - 1 downto 0 do
                        fnTy <- ts.MakeFun(ws.ScratchInts.[baseSp + j], fnTy)
                    scratchSp <- baseSp
                    syms.PopTo(mark)
                    bindingTy <- fnTy
                    this.RecordType(headPat, fnTy) |> ignore
                    // W-4: unconditional unsealed self-recursion over an integer parameter (`let rec run n = run (n + 1)`)
                    // has no observable converging range and no seal -> CCS8011.
                    if preboundSym >= 0 && retAnnTy < 0 && rhsId >= 0 && rhsId < curNodeCount then
                        let mutable h = rhsId
                        let mutable steps = 0
                        while h >= 0 && h < curNodeCount && steps < 8 && byte (curNodes.[h].Header &&& 0xFF) = NodeKind.ExprApp do
                            h <- curNodes.[h].Left
                            steps <- steps + 1
                        if steps > 0 && h >= 0 && h < curNodeCount && revWs.RefTarget.[curBase + h] = curBase + bindingId then
                            let mutable hasUnsealedIntParam = false
                            for j = 0 to paramCount - 1 do
                                let pp = curExtra.[pn.Left + 1 + j]
                                if pp >= 0 && pp < curNodeCount then
                                    let pk = byte (curNodes.[pp].Header &&& 0xFF)
                                    if pk = NodeKind.PatNamed then
                                        let rpt = ts.Find(revWs.NodeType.[curBase + pp])
                                        if isIntegerKind ts.Kinds.[rpt] then hasUnsealedIntParam <- true
                            if hasUnsealedIntParam then
                                ws.AddDiag(CompilerDiagCode.RangeOverflow, CompilerSeverity.Error, curFileIdx, bindingId, 0)
                else
                    let rhsTy = this.CheckExpr(rhsId, depth + 1)
                    if retAnnTy >= 0 then
                        this.UnifyOrDiag(bindingId, retAnnTy, rhsTy, CompilerDiagCode.TypeMismatch)
                    bindingTy <- if retAnnTy >= 0 then retAnnTy else rhsTy

                curLevel <- genLevel
                this.RecordType(bindingId, bindingTy) |> ignore

                if preboundSym >= 0 then
                    this.UnifyOrDiag(bindingId, syms.Entries.[preboundSym].TypeId, bindingTy, CompilerDiagCode.TypeMismatch)
                    syms.UpdateType(preboundSym, bindingTy, genLevel)
                else
                    if isFunc then
                        let nameTok = this.ExtractBindingNameTok(bindingId)
                        if nameTok >= 0 && nameTok < curTokenCount then
                            let t = curTokens.[nameTok]
                            if (t.Kind = TokKind.Ident || t.Kind = TokKind.KwBase) && t.Length > 0 then
                                syms.Add(curFileIdx, t.Start, t.Length, curBase + bindingId, bindingTy, genLevel, ownerMod, SymKind.Value, bFlags) |> ignore
                    else
                        // Value or destructuring pattern (`let x = ...`, `let (a, b) = ...`)
                        this.CheckPattern(headPat, bindingTy, curBase + bindingId, genLevel, ownerMod, 0) |> ignore

                bindingTy

    // ------------------------------------------------------------------------
    // Direct-Arena Expression Type Checker (Iterative Chain Flattening!)
    // ------------------------------------------------------------------------
    member private this.CheckInfixOp(nodeId: int, opTokIdx: int, lhsId: int, rhsId: int, depth: int) : int =
        let opTok = curTokens.[opTokIdx]
        let ok = opTok.Kind
        let opSpan = ReadOnlySpan<byte>(curSource, opTok.Start, opTok.Length)
        let lhsTy = this.CheckExpr(lhsId, depth + 1)
        let mutable rhsTy = PrimType.Unknown
        let mutable handledPipeApp = false
        // F#/Clef bidirectional `|>` propagation: in `xs |> hof (fun x -> ...)`, unify `hof`'s piped input
        // with `lhsTy` BEFORE checking the lambda so `x.Field` resolves against the concrete record type!
        if ok = TokKind.OpBar && spanEq opSpan "|>"B && rhsId >= 0 && rhsId < curNodeCount then
            let rn = curNodes.[rhsId]
            if byte (rn.Header &&& 0xFF) = NodeKind.ExprApp && rn.Left >= 0 && rn.Right >= 0 then
                let mutable argId = rn.Right
                while argId >= 0 && argId < curNodeCount && byte (curNodes.[argId].Header &&& 0xFF) = NodeKind.ExprParen do
                    argId <- curNodes.[argId].Left
                if argId >= 0 && argId < curNodeCount && byte (curNodes.[argId].Header &&& 0xFF) = NodeKind.ExprLambda && curNodes.[argId].Right = 2 then
                    let hofTy = this.CheckExpr(rn.Left, depth + 1)
                    let rHof = ts.Find(hofTy)
                    if ts.Kinds.[rHof] = PhgTypeKind.Fun then
                        let cbTy = ts.Find(ts.Data0.[rHof])
                        let pipeFnTy = ts.Find(ts.Data1.[rHof])
                        if ts.Kinds.[cbTy] = PhgTypeKind.Fun && ts.Kinds.[pipeFnTy] = PhgTypeKind.Fun then
                            // Pre-unify the piped collection parameter with `lhsTy` so `cbTy`'s domain becomes concrete!
                            if ts.UnifyEx(ts.Data0.[pipeFnTy], lhsTy) = UnifyStatus.Ok then
                                let prevPending = pendingLambdaParamTy
                                pendingLambdaParamTy <- ts.Find(ts.Data0.[cbTy])
                                let lamTy = this.CheckExpr(rn.Right, depth + 1)
                                pendingLambdaParamTy <- prevPending
                                this.UnifyOrDiag(rhsId, cbTy, lamTy, CompilerDiagCode.TypeMismatch)
                                rhsTy <- pipeFnTy
                                this.RecordType(rhsId, rhsTy) |> ignore
                                handledPipeApp <- true
        if not handledPipeApp then
            rhsTy <- this.CheckExpr(rhsId, depth + 1)

        let opTag = classifyInfixTag ok opSpan
        if opTag <> 0us then
            revWs.IntrinsicTag.[curBase + nodeId] <- opTag

        if ok = TokKind.OpBar && (spanEq opSpan "|>"B || spanEq opSpan "||>"B || spanEq opSpan "|||>"B) then
            let retTy = ts.FreshVar(curLevel)
            this.UnifyOrDiag(nodeId, rhsTy, ts.MakeFun(lhsTy, retTy), CompilerDiagCode.TypeMismatch)
            retTy
        elif ok = TokKind.OpCompare && (spanEq opSpan "<|"B || spanEq opSpan "<||"B || spanEq opSpan "<|||"B) then
            let retTy = ts.FreshVar(curLevel)
            this.UnifyOrDiag(nodeId, lhsTy, ts.MakeFun(rhsTy, retTy), CompilerDiagCode.TypeMismatch)
            retTy
        elif spanEq opSpan ">>"B then
            let a = ts.FreshVar(curLevel)
            let b = ts.FreshVar(curLevel)
            let c = ts.FreshVar(curLevel)
            this.UnifyOrDiag(nodeId, lhsTy, ts.MakeFun(a, b), CompilerDiagCode.OperatorMismatch)
            this.UnifyOrDiag(nodeId, rhsTy, ts.MakeFun(b, c), CompilerDiagCode.OperatorMismatch)
            ts.MakeFun(a, c)
        elif spanEq opSpan "<<"B then
            let a = ts.FreshVar(curLevel)
            let b = ts.FreshVar(curLevel)
            let c = ts.FreshVar(curLevel)
            this.UnifyOrDiag(nodeId, lhsTy, ts.MakeFun(b, c), CompilerDiagCode.OperatorMismatch)
            this.UnifyOrDiag(nodeId, rhsTy, ts.MakeFun(a, b), CompilerDiagCode.OperatorMismatch)
            ts.MakeFun(a, c)
        elif ok = TokKind.AmpAmp || ok = TokKind.BarBar then
            this.UnifyOrDiag(nodeId, lhsTy, PrimType.Bool, CompilerDiagCode.TypeMismatch)
            this.UnifyOrDiag(nodeId, rhsTy, PrimType.Bool, CompilerDiagCode.TypeMismatch)
            PrimType.Bool
        elif ok = TokKind.Equals || ok = TokKind.Less || ok = TokKind.Greater ||
             (ok = TokKind.OpCompare && (spanEq opSpan "<>"B || spanEq opSpan "<="B || spanEq opSpan ">="B)) then
            this.UnifyOrDiag(nodeId, lhsTy, rhsTy, CompilerDiagCode.TypeMismatch)
            revWs.AddSrtpWitness(PhgSrtpWitness(curBase + nodeId, ts.Find(lhsTy), -1, opTag, 1uy, 0uy))
            PrimType.Bool
        elif ok = TokKind.ColonColon then
            let listTy = ts.MakeUnary(PhgTypeKind.List, lhsTy, 0)
            this.UnifyOrDiag(nodeId, rhsTy, listTy, CompilerDiagCode.TypeMismatch)
            listTy
        elif ok = TokKind.OpAtHat && spanEq opSpan "@"B then
            let listTy = ts.MakeUnary(PhgTypeKind.List, ts.FreshVar(curLevel), 0)
            this.UnifyOrDiag(nodeId, lhsTy, listTy, CompilerDiagCode.TypeMismatch)
            this.UnifyOrDiag(nodeId, rhsTy, listTy, CompilerDiagCode.TypeMismatch)
            listTy
        elif ok = TokKind.ColonEquals then
            this.UnifyOrDiag(nodeId, lhsTy, rhsTy, CompilerDiagCode.TypeMismatch)
            PrimType.Unit
        elif spanEq opSpan "<<<"B || spanEq opSpan ">>>"B then
            this.UnifyOrDiag(nodeId, rhsTy, PrimType.Int, CompilerDiagCode.TypeMismatch)
            revWs.AddSrtpWitness(PhgSrtpWitness(curBase + nodeId, ts.Find(lhsTy), -1, opTag, 0uy, 0uy))
            lhsTy
        elif ok = TokKind.Star || (ok = TokKind.OpStarDivMod && spanEq opSpan "/"B) then
            let unwrapRef (t: int) =
                let rt = ts.Find(t)
                if ts.Kinds.[rt] = PhgTypeKind.ByRef then ts.Find(ts.Data0.[rt]) else rt
            let rL = unwrapRef lhsTy
            let rR = unwrapRef rhsTy
            if ok = TokKind.Star && ts.Kinds.[rL] = PhgTypeKind.Multivector && ts.Kinds.[rR] = PhgTypeKind.Multivector then
                // Geometric product parity composition: pi_out = pi_a * pi_b (Z_2 torsion, `grade-discipline.md` §2.2)
                if ts.Data0.[rL] <> ts.Data0.[rR] then
                    ws.AddDiag(CompilerDiagCode.TypeMismatch, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                let pL, pR = ts.Data1.[rL], ts.Data1.[rR]
                let resPar =
                    if pL < 0 || pR < 0 then -1
                    else revWs.Measures.Mul(pL, pR)
                ts.MakeUnary(PhgTypeKind.Multivector, ts.Data0.[rL], resPar)
            elif ts.Kinds.[rL] = PhgTypeKind.Measure || ts.Kinds.[rR] = PhgTypeKind.Measure then
                let baseL, dimL = if ts.Kinds.[rL] = PhgTypeKind.Measure then ts.Data0.[rL], ts.Data1.[rL] else rL, 0
                let baseR, dimR = if ts.Kinds.[rR] = PhgTypeKind.Measure then ts.Data0.[rR], ts.Data1.[rR] else rR, 0
                this.UnifyOrDiag(nodeId, baseL, baseR, CompilerDiagCode.TypeMismatch)
                // NS-1 dimensioning seam: an unbounded bare real variable/expr (not a numeric literal)
                // flowing into a dimensioned context (`bareInput * oneNewton`) fires at the seam.
                let isNumericLitNode (nid: int) =
                    if nid < 0 || nid >= curNodeCount then false
                    else
                        let k = byte (curNodes.[nid].Header &&& 0xFF)
                        k = NodeKind.ExprConst ||
                        ((k = NodeKind.ExprPrefix || k = NodeKind.ExprParen) && curNodes.[nid].Left >= 0 && curNodes.[nid].Left < curNodeCount &&
                         byte (curNodes.[curNodes.[nid].Left].Header &&& 0xFF) = NodeKind.ExprConst)
                let bLK = ts.Kinds.[ts.Find(baseL)]
                if (bLK = PhgTypeKind.Float64 || bLK = PhgTypeKind.Float32) &&
                   ((dimL = 0 && dimR <> 0 && not (isNumericLitNode lhsId)) ||
                    (dimR = 0 && dimL <> 0 && not (isNumericLitNode rhsId))) then
                    ws.AddDiag(CompilerDiagCode.MeasureMismatch, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                let resDim = if ok = TokKind.Star then revWs.Measures.Mul(dimL, dimR) else revWs.Measures.Div(dimL, dimR)
                let resTy =
                    if resDim < 0 then
                        ws.AddDiag(CompilerDiagCode.MeasureExpOutOfRange, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                        baseL
                    elif resDim = 0 then baseL
                    else ts.MakeMeasure(baseL, resDim)
                revWs.AddSrtpWitness(PhgSrtpWitness(curBase + nodeId, ts.Find(resTy), -1, opTag, 0uy, 0uy))
                resTy
            else
                let kL, kR = ts.Kinds.[rL], ts.Kinds.[rR]
                if kL = PhgTypeKind.TypeVar || kR = PhgTypeKind.TypeVar then
                    // Measure-polymorphic `*` / `/` (e.g. `let scale f v = f * v`): allow distinct measure/carrier arguments!
                    let resTy =
                        if kL <> PhgTypeKind.TypeVar && isNumericKind kL then rL
                        elif kR <> PhgTypeKind.TypeVar && isNumericKind kR then rR
                        else ts.FreshVar(curLevel)
                    revWs.AddSrtpWitness(PhgSrtpWitness(curBase + nodeId, ts.Find(resTy), -1, opTag, 0uy, 0uy))
                    resTy
                else
                    this.UnifyOrDiag(nodeId, lhsTy, rhsTy, CompilerDiagCode.TypeMismatch)
                    revWs.AddSrtpWitness(PhgSrtpWitness(curBase + nodeId, ts.Find(lhsTy), -1, opTag, 0uy, 0uy))
                    lhsTy
        elif ok = TokKind.Plus || ok = TokKind.Minus || ok = TokKind.Percent ||
             ok = TokKind.OpPlusMinus || ok = TokKind.OpStarDivMod || ok = TokKind.OpStarStar ||
             ok = TokKind.OpAmp || ok = TokKind.OpBar || ok = TokKind.Caret then
            let unwrapRef (t: int) =
                let rt = ts.Find(t)
                if ts.Kinds.[rt] = PhgTypeKind.ByRef then ts.Find(ts.Data0.[rt]) else rt
            let eL = unwrapRef lhsTy
            let eR = unwrapRef rhsTy
            if ok = TokKind.Caret && ts.Kinds.[eL] = PhgTypeKind.Multivector && ts.Kinds.[eR] = PhgTypeKind.Multivector then
                if ts.Data0.[eL] <> ts.Data0.[eR] then
                    ws.AddDiag(CompilerDiagCode.TypeMismatch, CompilerSeverity.Error, curFileIdx, nodeId, 0)
                let pL, pR = ts.Data1.[eL], ts.Data1.[eR]
                let resPar = if pL < 0 || pR < 0 then -1 else revWs.Measures.Mul(pL, pR)
                ts.MakeUnary(PhgTypeKind.Multivector, ts.Data0.[eL], resPar)
            else
                this.UnifyOrDiag(nodeId, eL, eR, CompilerDiagCode.TypeMismatch)
                revWs.AddSrtpWitness(PhgSrtpWitness(curBase + nodeId, ts.Find(eL), -1, opTag, 0uy, 0uy))
                eL
        else
            // Custom user-defined operator: try symbol table lookup
            let opSym = this.LookupUnqualified(opSpan, SymKind.Value)
            if opSym >= 0 then
                let e = syms.Entries.[opSym]
                let instTy = ts.Instantiate(e.TypeId, e.GenLevel, curLevel)
                let retTy = ts.FreshVar(curLevel)
                this.UnifyOrDiag(nodeId, instTy, ts.MakeFun(lhsTy, ts.MakeFun(rhsTy, retTy)), CompilerDiagCode.OperatorMismatch)
                revWs.AddSrtpWitness(PhgSrtpWitness(curBase + nodeId, ts.Find(lhsTy), e.GlobalNodeId, opTag, 2uy, 0uy))
                retTy
            else
                lhsTy

    member private this.CheckExpr(nodeId: int, depth: int) : int =
        if nodeId < 0 || nodeId >= curNodeCount then PrimType.Unknown
        elif depth > 120 then
            // Depth guard for adversarial deep nesting: mark as Unknown without risking StackOverflow
            this.RecordType(nodeId, ts.FreshVar(curLevel))
        else
            let mutable cur = nodeId
            let mutable k = byte (curNodes.[cur].Header &&& 0xFF)

            // Iterative flattening for right-leaning `ExprSeq` chains (handles 2,000+ statements in O(1) stack!)
            if k = NodeKind.ExprSeq then
                let mutable lastTy = PrimType.Unit
                let mutable cont = true
                let checkMark = scratchSp
                while cont do
                    let n = curNodes.[cur]
                    let lTy = this.CheckExpr(n.Left, depth + 1)
                    if n.Left >= 0 && n.Left < curNodeCount &&
                       byte (curNodes.[n.Left].Header &&& 0xFF) = NodeKind.ExprCheck &&
                       curNodes.[n.Left].Right >= 0 then
                        ws.EnsureScratch(scratchSp + 1, scratchSp)
                        ws.ScratchInts.[scratchSp] <- lTy
                        scratchSp <- scratchSp + 1
                    let next = n.Right
                    if next >= 0 && next < curNodeCount && byte (curNodes.[next].Header &&& 0xFF) = NodeKind.ExprSeq then
                        cur <- next
                    else
                        lastTy <- this.CheckExpr(next, depth + 1)
                        this.RecordType(cur, lastTy) |> ignore
                        cont <- false
                for ci = checkMark to scratchSp - 1 do
                    this.UnifyOrDiag(nodeId, lastTy, ws.ScratchInts.[ci], CompilerDiagCode.TypeMismatch)
                scratchSp <- checkMark
                this.RecordType(nodeId, lastTy)

            // Iterative flattening for nested `ExprLetOrUse` / `ExprLetBang` blocks!
            elif k = NodeKind.ExprLetOrUse || k = NodeKind.ExprLetBang then
                let outerMark = syms.Mark()
                let mutable resTy = PrimType.Unit
                let mutable cont = true
                while cont do
                    let n = curNodes.[cur]
                    let isRec = (byte ((n.Header >>> 8) &&& 0xFF) &&& 1uy) <> 0uy
                    let bindCount = n.Right - 1
                    let baseSp = scratchSp
                    if isRec && bindCount > 0 then
                        ws.EnsureScratch(baseSp + bindCount, baseSp)
                        scratchSp <- baseSp + bindCount
                        for j = 0 to bindCount - 1 do
                            let bId = curExtra.[n.Left + j]
                            let tokIdx = this.ExtractBindingNameTok(bId)
                            if tokIdx >= 0 && tokIdx < curTokenCount then
                                let t = curTokens.[tokIdx]
                                let fv = ts.FreshVar(curLevel)
                                ws.ScratchInts.[baseSp + j] <- syms.Add(curFileIdx, t.Start, t.Length, curBase + bId, fv, curLevel, -1, SymKind.Value, 2uy)
                            else
                                ws.ScratchInts.[baseSp + j] <- -1
                    let isLetBang = byte (n.Header &&& 0xFF) = NodeKind.ExprLetBang
                    for j = 0 to bindCount - 1 do
                        let bId = curExtra.[n.Left + j]
                        let preSym = if isRec then ws.ScratchInts.[baseSp + j] else -1
                        let actualB =
                            if bId >= 0 && bId < curNodeCount && byte (curNodes.[bId].Header &&& 0xFF) = NodeKind.ExprAndBang then
                                curNodes.[bId].Left
                            else bId
                        if isLetBang && actualB >= 0 && actualB < curNodeCount && byte (curNodes.[actualB].Header &&& 0xFF) = NodeKind.Binding && curNodes.[actualB].Right >= 2 then
                            let bn = curNodes.[actualB]
                            let hp = curExtra.[bn.Left]
                            let rhsId = curExtra.[bn.Left + 1]
                            let rhsTy = this.CheckExpr(rhsId, depth + 1)
                            let rRhs = ts.Find(rhsTy)
                            let elemTy =
                                if ts.Kinds.[rRhs] = PhgTypeKind.Async ||
                                   ts.Kinds.[rRhs] = PhgTypeKind.Incremental ||
                                   ts.Kinds.[rRhs] = PhgTypeKind.Signal ||
                                   ts.Kinds.[rRhs] = PhgTypeKind.Store ||
                                   ts.Kinds.[rRhs] = PhgTypeKind.Observable then ts.Data0.[rRhs]
                                elif ts.Kinds.[rRhs] = PhgTypeKind.TypeVar then
                                    let ev = ts.FreshVar(curLevel)
                                    ts.Unify(rRhs, ts.MakeUnary(PhgTypeKind.Async, ev, 0)) |> ignore
                                    ev
                                else rhsTy
                            this.RecordType(actualB, elemTy) |> ignore
                            this.CheckPattern(hp, elemTy, curBase + actualB, curLevel, -1, 0) |> ignore
                        else
                            this.CheckSingleBinding(actualB, preSym, -1, depth + 1) |> ignore
                    if isRec && bindCount > 0 then scratchSp <- baseSp

                    let bodyId = if n.Right >= 1 then curExtra.[n.Left + n.Right - 1] else -1
                    if bodyId >= 0 && bodyId < curNodeCount then
                        let bk = byte (curNodes.[bodyId].Header &&& 0xFF)
                        if bk = NodeKind.ExprLetOrUse || bk = NodeKind.ExprLetBang then
                            cur <- bodyId
                        else
                            resTy <- this.CheckExpr(bodyId, depth + 1)
                            this.RecordType(cur, resTy) |> ignore
                            cont <- false
                    else
                        resTy <- PrimType.Unit
                        this.RecordType(cur, resTy) |> ignore
                        cont <- false
                syms.PopTo(outerMark)
                this.RecordType(nodeId, resTy)

            // Iterative flattening for left-leaning `ExprApp` chains!
            elif k = NodeKind.ExprApp then
                let baseSp = scratchSp
                let mutable count = 0
                let mutable fnNode = cur
                while fnNode >= 0 && fnNode < curNodeCount && byte (curNodes.[fnNode].Header &&& 0xFF) = NodeKind.ExprApp do
                    ws.EnsureScratch(baseSp + count + 1, baseSp + count)
                    ws.ScratchInts.[baseSp + count] <- fnNode
                    count <- count + 1
                    fnNode <- curNodes.[fnNode].Left
                scratchSp <- baseSp + count
                let mutable fnTy = this.CheckExpr(fnNode, depth + 1)
                let headTag = if fnNode >= 0 && fnNode < curNodeCount then revWs.IntrinsicTag.[curBase + fnNode] else 0us
                let headIdentSpan =
                    if fnNode >= 0 && fnNode < curNodeCount then
                        let hn = curNodes.[fnNode]
                        let hk = byte (hn.Header &&& 0xFF)
                        if hk = NodeKind.ExprIdent then this.TokSpan(hn.Token)
                        elif hk = NodeKind.ExprLongIdent && hn.Right >= 1 then this.TokSpan(curExtra.[hn.Left + hn.Right - 1])
                        elif hk = NodeKind.ExprTypeApp && hn.Right >= 1 then
                            let innerId = curExtra.[hn.Left]
                            if innerId >= 0 && innerId < curNodeCount then
                                let inn = curNodes.[innerId]
                                if byte (inn.Header &&& 0xFF) = NodeKind.ExprLongIdent && inn.Right >= 1 then
                                    this.TokSpan(curExtra.[inn.Left + inn.Right - 1])
                                else ReadOnlySpan<byte>.Empty
                            else ReadOnlySpan<byte>.Empty
                        else ReadOnlySpan<byte>.Empty
                    else ReadOnlySpan<byte>.Empty
                let headModId =
                    let m0 = PhgIntrinsicTag.moduleOf headTag
                    if m0 <> 0uy then m0
                    elif fnNode >= 0 && fnNode < curNodeCount && byte (curNodes.[fnNode].Header &&& 0xFF) = NodeKind.ExprTypeApp && curNodes.[fnNode].Right >= 1 then
                        let innerId = curExtra.[curNodes.[fnNode].Left]
                        if innerId >= 0 && innerId < curNodeCount then PhgIntrinsicTag.moduleOf revWs.IntrinsicTag.[curBase + innerId] else 0uy
                    else 0uy
                for i = count - 1 downto 0 do
                    let appId = ws.ScratchInts.[baseSp + i]
                    if i = count - 1 && PhgIntrinsicTag.moduleOf headTag = PhgIntrinsicModule.Convert then
                        let gApp = curBase + appId
                        revWs.IntrinsicTag.[gApp] <- headTag
                        ws.AddConvertApp(gApp)
                    let argId = curNodes.[appId].Right
                    let argTy = this.CheckExpr(argId, depth + 1)
                    let retTy = ts.FreshVar(curLevel)
                    let rFn = ts.Find(fnTy)
                    let rArg = ts.Find(argTy)
                    // Special Clef dimensional/memory intrinsic checks on first argument:
                    let mutable handledSpecial = false
                    if i = count - 1 then
                        if headModId = PhgIntrinsicModule.FnPtr && spanEq headIdentSpan "ofFunction"B then
                            // `ffi-boundary.md §3.4`: FnPtr.ofFunction MUST take a closed top-level module function
                            // (lambdas and local bindings/closures are rejected at compile time).
                            let mutable rawArg = argId
                            while rawArg >= 0 && rawArg < curNodeCount && byte (curNodes.[rawArg].Header &&& 0xFF) = NodeKind.ExprParen && curNodes.[rawArg].Left >= 0 do
                                rawArg <- curNodes.[rawArg].Left
                            let isInvalidCallback =
                                if rawArg < 0 || rawArg >= curNodeCount then true
                                else
                                    let ak = byte (curNodes.[rawArg].Header &&& 0xFF)
                                    if ak = NodeKind.ExprLambda || ak = NodeKind.ExprMatchLambda then true
                                    elif ak = NodeKind.ExprIdent || ak = NodeKind.ExprLongIdent then
                                        let tgt = revWs.RefTarget.[curBase + rawArg]
                                        if tgt >= 0 && tgt < totalSyntaxNodes then
                                            let tk = revWs.NodeKind.[tgt]
                                            if tk = NodeKind.Binding then
                                                let tp = revWs.Parent.[tgt]
                                                tp >= 0 && tp < totalSyntaxNodes && revWs.NodeKind.[tp] = NodeKind.ExprLetOrUse
                                            else
                                                // Pattern parameter (not a top-level let binding)
                                                tk = NodeKind.PatNamed || tk = NodeKind.PatTyped
                                        else false
                                    else true
                            if isInvalidCallback then
                                ws.AddDiag(CompilerDiagCode.FnPtrRequiresTopLevel, CompilerSeverity.Error, curFileIdx, appId, 0)
                        elif headModId = 0uy && spanEq headIdentSpan "abs"B then
                            let ak = ts.Kinds.[rArg]
                            if ak <> PhgTypeKind.TypeVar && ak <> PhgTypeKind.Unknown && ak <> PhgTypeKind.Error && ak <> PhgTypeKind.Measure && not (isNumericKind ak) then
                                ws.AddDiag(CompilerDiagCode.NotNumeric, CompilerSeverity.Error, curFileIdx, appId, 0)
                        elif headModId = 0uy && spanEq headIdentSpan "sqrt"B then
                            let ak = ts.Kinds.[rArg]
                            if ak = PhgTypeKind.Measure then
                                let halfDim = revWs.Measures.TrySqrt(ts.Data1.[rArg])
                                if halfDim < 0 then
                                    ws.AddDiag(CompilerDiagCode.MeasureNoIntSolution, CompilerSeverity.Error, curFileIdx, appId, 0)
                                    fnTy <- ts.Data0.[rArg]
                                elif halfDim = 0 then
                                    fnTy <- ts.Data0.[rArg]
                                else
                                    fnTy <- ts.MakeMeasure(ts.Data0.[rArg], halfDim)
                                handledSpecial <- true
                            elif ak <> PhgTypeKind.TypeVar && ak <> PhgTypeKind.Unknown && ak <> PhgTypeKind.Error && not (isNumericKind ak) then
                                ws.AddDiag(CompilerDiagCode.TypeMismatch, CompilerSeverity.Error, curFileIdx, appId, 0)
                    if not handledSpecial then
                        if ts.Kinds.[rFn] = PhgTypeKind.Fun || ts.Kinds.[rFn] = PhgTypeKind.TypeVar then
                            // Unsuffixed Clef integer literals (e.g. `malloc 64`) adapt to any concrete integer parameter (`unativeint`, `uint32`, `int64`, ...)
                            let mutable adaptedLit = false
                            if ts.Kinds.[rFn] = PhgTypeKind.Fun && argId >= 0 && argId < curNodeCount then
                                let an = curNodes.[argId]
                                if byte (an.Header &&& 0xFF) = NodeKind.ExprConst && an.Token >= 0 && an.Token < curTokenCount then
                                    let at = curTokens.[an.Token]
                                    if at.Kind = TokKind.Int && at.Length > 0 then
                                        let lastC = curSource.[at.Start + at.Length - 1]
                                        if lastC >= '0'B && lastC <= '9'B then
                                            let expParam = ts.Find(ts.Data0.[rFn])
                                            if isIntegerKind ts.Kinds.[expParam] then
                                                this.RecordType(argId, expParam) |> ignore
                                                fnTy <- ts.Find(ts.Data1.[rFn])
                                                adaptedLit <- true
                            if not adaptedLit then
                                this.UnifyOrDiag(appId, fnTy, ts.MakeFun(argTy, retTy), CompilerDiagCode.TypeMismatch)
                                fnTy <- ts.Find(retTy)
                        else
                            // Applying non-function concrete type -> CCS0001
                            if ts.Kinds.[rFn] <> PhgTypeKind.Unknown && ts.Kinds.[rFn] <> PhgTypeKind.Error then
                                ws.AddDiag(CompilerDiagCode.TypeMismatch, CompilerSeverity.Error, curFileIdx, appId, 0)
                            fnTy <- retTy
                    this.RecordType(appId, fnTy) |> ignore
                scratchSp <- baseSp
                fnTy

            else
                let n = curNodes.[cur]
                let ty =
                    match k with
                    | NodeKind.ExprUnit -> PrimType.Unit
                    | NodeKind.ExprBool -> PrimType.Bool
                    | NodeKind.ExprNull ->
                        ws.AddDiag(CompilerDiagCode.NullLiteralForbidden, CompilerSeverity.Error, curFileIdx, cur, 0)
                        ts.FreshVar(curLevel)
                    | NodeKind.ExprConst ->
                        if n.Token >= 0 && n.Token < curTokenCount then
                            let t = curTokens.[n.Token]
                            if hasForbiddenNumericSuffix curSource t.Start t.Length t.Kind then
                                ws.AddDiag(CompilerDiagCode.LiteralSuffixForbidden, CompilerSeverity.Error, curFileIdx, cur, 0)
                            elif t.Kind = TokKind.String || t.Kind = TokKind.InterpFull then
                                let inner = unquoteStringSpan curSource t.Start t.Length
                                revWs.StringPoolId.[curBase + cur] <- revWs.Strings.Intern(inner)
                        inferLiteralType &arenas.[curFileIdx] n.Token
                    | NodeKind.ExprConstMeasure ->
                        if n.Token >= 0 && n.Token < curTokenCount then
                            let t = curTokens.[n.Token]
                            if hasForbiddenNumericSuffix curSource t.Start t.Length t.Kind then
                                ws.AddDiag(CompilerDiagCode.LiteralSuffixForbidden, CompilerSeverity.Error, curFileIdx, cur, 0)
                        let baseTy = inferLiteralType &arenas.[curFileIdx] n.Token
                        let dimId = this.ResolveMeasureExpr(n.Right, 0)
                        if dimId = 0 then baseTy else ts.MakeMeasure(baseTy, dimId)
                    | NodeKind.ExprIdent ->
                        let span = this.TokSpan(n.Token)
                        if spanEq span "null"B then
                            ws.AddDiag(CompilerDiagCode.NullLiteralForbidden, CompilerSeverity.Error, curFileIdx, cur, 0)
                            ts.FreshVar(curLevel)
                        else
                        let sym = this.LookupUnqualified(span, 255uy)
                        if sym >= 0 then
                            let e = syms.Entries.[sym]
                            if e.Kind = SymKind.Intrinsic then
                                if spanEq span "failwith"B || spanEq span "raise"B || spanEq span "reraise"B || spanEq span "invalidOp"B || spanEq span "invalidArg"B then
                                    ws.AddDiag(CompilerDiagCode.ExceptionSyntaxDisallowed, CompilerSeverity.Error, curFileIdx, cur, 0)
                                let pTag = classifyPreludeIdentTag span
                                if pTag <> 0us then revWs.IntrinsicTag.[curBase + cur] <- pTag
                            elif e.GlobalNodeId >= 0 then
                                let g = curBase + cur
                                revWs.RefTarget.[g] <- e.GlobalNodeId
                                let role = if e.GlobalNodeId > g then PhgEdgeRole.RecBindRef else PhgEdgeRole.LexicalRef
                                this.AddEdge(PhgEdgeClass.Reference, role, 0, e.GlobalNodeId, g)
                                referenceEdgeCount <- referenceEdgeCount + 1
                            ts.Instantiate(e.TypeId, e.GenLevel, curLevel)
                        elif isForbiddenWidthType span then
                            ws.AddDiag(CompilerDiagCode.WidthNamedTypeForbidden, CompilerSeverity.Error, curFileIdx, cur, 0)
                            PrimType.Error
                        elif isRetiredPtrName span then
                            ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, curFileIdx, cur, 0)
                            PrimType.Error
                        else
                            ts.FreshVar(curLevel)
                    | NodeKind.ExprLongIdent ->
                        this.CheckExprLongIdent(cur, n.Left, n.Right)
                    | NodeKind.ExprParen ->
                        this.CheckExpr(n.Left, depth + 1)
                    | NodeKind.ExprTyped ->
                        let exprTy = this.CheckExpr(n.Left, depth + 1)
                        let annTy = this.ResolveTypeNode(n.Right, 0)
                        this.UnifyOrDiag(cur, annTy, exprTy, CompilerDiagCode.TypeMismatch)
                        annTy
                    | NodeKind.ExprInfix ->
                        this.CheckInfixOp(cur, n.Token, n.Left, n.Right, depth)
                    | NodeKind.ExprPrefix ->
                        let opTy = this.CheckExpr(n.Left, depth + 1)
                        let opTok = curTokens.[n.Token]
                        if opTok.Kind = TokKind.Minus || opTok.Kind = TokKind.Plus then opTy
                        else ts.FreshVar(curLevel)
                    | NodeKind.ExprTuple ->
                        let cnt = n.Right
                        if cnt <= 0 then PrimType.Unit
                        else
                            let baseSp = scratchSp
                            ws.EnsureScratch(baseSp + cnt, baseSp)
                            scratchSp <- baseSp + cnt
                            for i = 0 to cnt - 1 do
                                ws.ScratchInts.[baseSp + i] <- this.CheckExpr(curExtra.[n.Left + i], depth + 1)
                            let res = ts.MakeTuple(ReadOnlySpan<int>(ws.ScratchInts, baseSp, cnt))
                            scratchSp <- baseSp
                            res
                    | NodeKind.ExprIf ->
                        if n.Right >= 2 then
                            let condTy = this.CheckExpr(curExtra.[n.Left], depth + 1)
                            this.UnifyOrDiag(curExtra.[n.Left], PrimType.Bool, condTy, CompilerDiagCode.TypeMismatch)
                            let thenTy = this.CheckExpr(curExtra.[n.Left + 1], depth + 1)
                            if n.Right >= 3 then
                                let elseTy = this.CheckExpr(curExtra.[n.Left + 2], depth + 1)
                                this.UnifyOrDiag(cur, thenTy, elseTy, CompilerDiagCode.TypeMismatch)
                                thenTy
                            else
                                this.UnifyOrDiag(cur, PrimType.Unit, thenTy, CompilerDiagCode.TypeMismatch)
                                PrimType.Unit
                        else PrimType.Unit
                    | NodeKind.ExprMatch | NodeKind.ExprMatchBang ->
                        let scrutTy = this.CheckExpr(n.Left, depth + 1)
                        this.CheckMatchClauses(n.Right, scrutTy, depth + 1)
                    | NodeKind.ExprMatchLambda ->
                        let argTy = ts.FreshVar(curLevel)
                        let retTy = this.CheckMatchClauses(n.Left, argTy, depth + 1)
                        ts.MakeFun(argTy, retTy)
                    | NodeKind.ExprLambda ->
                        let hintedFirstParam = pendingLambdaParamTy
                        pendingLambdaParamTy <- -1
                        let pCount = n.Right - 1
                        if pCount <= 0 then
                            if n.Right = 1 then this.CheckExpr(curExtra.[n.Left], depth + 1) else PrimType.Unit
                        else
                            let mark = syms.Mark()
                            let baseSp = scratchSp
                            ws.EnsureScratch(baseSp + pCount, baseSp)
                            scratchSp <- baseSp + pCount
                            for i = 0 to pCount - 1 do
                                let pv = if i = 0 && hintedFirstParam >= 0 then hintedFirstParam else ts.FreshVar(curLevel)
                                ws.ScratchInts.[baseSp + i] <- this.CheckPattern(curExtra.[n.Left + i], pv, -1, curLevel, -1, 0)
                            let mutable fnTy = this.CheckExpr(curExtra.[n.Left + pCount], depth + 1)
                            for i = pCount - 1 downto 0 do
                                fnTy <- ts.MakeFun(ws.ScratchInts.[baseSp + i], fnTy)
                            scratchSp <- baseSp
                            syms.PopTo(mark)
                            fnTy
                    | NodeKind.ExprList | NodeKind.ExprArray ->
                        let elemTy = ts.FreshVar(curLevel)
                        for i = 0 to n.Right - 1 do
                            let et = this.CheckExpr(curExtra.[n.Left + i], depth + 1)
                            this.UnifyOrDiag(curExtra.[n.Left + i], elemTy, et, CompilerDiagCode.TypeMismatch)
                        if k = NodeKind.ExprList then ts.MakeUnary(PhgTypeKind.List, elemTy, 0)
                        else ts.MakeUnary(PhgTypeKind.Array, elemTy, 1)
                    | NodeKind.ExprListComp | NodeKind.ExprArrayComp ->
                        let prevElem = compElemTy
                        let elemTy = ts.FreshVar(curLevel)
                        compElemTy <- elemTy
                        let innerTy = this.CheckExpr(n.Left, depth + 1)
                        compElemTy <- prevElem
                        if ts.KindOf(elemTy) = PhgTypeKind.TypeVar && ts.KindOf(innerTy) <> PhgTypeKind.Unit then
                            this.UnifyOrDiag(cur, elemTy, innerTy, CompilerDiagCode.TypeMismatch)
                        if k = NodeKind.ExprListComp then ts.MakeUnary(PhgTypeKind.List, elemTy, 0)
                        else ts.MakeUnary(PhgTypeKind.Array, elemTy, 1)
                    | NodeKind.ExprRecord ->
                        let hasCopy = byte ((n.Header >>> 8) &&& 0xFF) <> 0uy
                        let mutable recTy = PrimType.Unknown
                        let startIdx = if hasCopy && n.Right >= 1 then 1 else 0
                        let fieldCount = n.Right - startIdx
                        // Pre-evaluate field values so overloaded records with identical field names
                        // (e.g. `BindingReference { Binding: string; Parameter: int }` vs
                        // `ScopedCallbackDescriptor { Binding: string; Parameter: string }`) disambiguate by field type!
                        let valBaseSp = scratchSp
                        ws.EnsureScratch(valBaseSp + fieldCount, valBaseSp)
                        scratchSp <- valBaseSp + fieldCount
                        for i = startIdx to n.Right - 1 do
                            let rfId = curExtra.[n.Left + i]
                            let valTy =
                                if rfId >= 0 && rfId < curNodeCount then
                                    let vt = this.CheckExpr(curNodes.[rfId].Right, depth + 1)
                                    this.RecordType(rfId, vt) |> ignore
                                    vt
                                else PrimType.Unknown
                            ws.ScratchInts.[valBaseSp + (i - startIdx)] <- valTy
                        let inline fieldKindsCompatible (fieldTy: int) (valTy: int) : bool =
                            let rF = ts.Find(fieldTy)
                            let rV = ts.Find(valTy)
                            if rF = rV then true
                            else
                                let kF = ts.Kinds.[rF]
                                let kV = ts.Kinds.[rV]
                                if kF = PhgTypeKind.TypeVar || kV = PhgTypeKind.TypeVar ||
                                   kF = PhgTypeKind.Unknown || kV = PhgTypeKind.Unknown ||
                                   kF = PhgTypeKind.Error || kV = PhgTypeKind.Error then true
                                elif kF = kV then true
                                elif isIntegerKind kF && isIntegerKind kV then true
                                else false
                        if hasCopy && n.Right >= 1 then
                            recTy <- this.CheckExpr(curExtra.[n.Left], depth + 1)
                        elif fieldCount >= 1 then
                            // Disambiguate overlapping record field names (`Name`, `Count`, `Binding`/`Parameter`) across all declared records
                            let firstRfId = curExtra.[n.Left + startIdx]
                            if firstRfId >= 0 && firstRfId < curNodeCount then
                                let f0Node = curNodes.[firstRfId]
                                if f0Node.Left >= 0 && f0Node.Left < curNodeCount then
                                    let idn0 = curNodes.[f0Node.Left]
                                    if idn0.Right >= 1 then
                                        let span0 = this.TokSpan(curExtra.[idn0.Left + idn0.Right - 1])
                                        let mutable cand = syms.TryFind(span0, SymKind.Field)
                                        let mutable bestOwner = -1
                                        let mutable exactNameOwner = -1
                                        let mutable exactTypedOwner = -1
                                        while cand >= 0 && exactTypedOwner < 0 do
                                            let owner = syms.Entries.[cand].ScopeOrOwner
                                            if owner >= 0 then
                                                let mutable allMatch = true
                                                let mutable typesCompat = fieldKindsCompatible syms.Entries.[cand].TypeId ws.ScratchInts.[valBaseSp]
                                                let mutable j = startIdx + 1
                                                while j < n.Right && allMatch do
                                                    let rfj = curExtra.[n.Left + j]
                                                    if rfj >= 0 && rfj < curNodeCount then
                                                        let rfjn = curNodes.[rfj]
                                                        if rfjn.Left >= 0 && rfjn.Left < curNodeCount then
                                                            let idnj = curNodes.[rfjn.Left]
                                                            if idnj.Right >= 1 then
                                                                let spanj = this.TokSpan(curExtra.[idnj.Left + idnj.Right - 1])
                                                                let fSymJ = syms.TryFindOwned(owner, spanj, SymKind.Field)
                                                                if fSymJ < 0 then allMatch <- false
                                                                elif typesCompat && not (fieldKindsCompatible syms.Entries.[fSymJ].TypeId ws.ScratchInts.[valBaseSp + (j - startIdx)]) then
                                                                    typesCompat <- false
                                                    j <- j + 1
                                                if allMatch then
                                                    if bestOwner < 0 then bestOwner <- owner
                                                    let ownerTy = ts.Find(syms.Entries.[owner].TypeId)
                                                    if ts.Kinds.[ownerTy] = PhgTypeKind.Record && ts.Data1.[ownerTy] = fieldCount then
                                                        if exactNameOwner < 0 then exactNameOwner <- owner
                                                        if typesCompat then exactTypedOwner <- owner
                                            cand <- syms.TryFindNext(cand, span0, SymKind.Field)
                                        let chosen =
                                            if exactTypedOwner >= 0 then exactTypedOwner
                                            elif exactNameOwner >= 0 then exactNameOwner
                                            else bestOwner
                                        if chosen >= 0 then
                                            recTy <- syms.Entries.[chosen].TypeId
                        for i = startIdx to n.Right - 1 do
                            let rfId = curExtra.[n.Left + i]
                            let valTy = ws.ScratchInts.[valBaseSp + (i - startIdx)]
                            if rfId >= 0 && rfId < curNodeCount then
                                let rf = curNodes.[rfId]
                                if rf.Left >= 0 && rf.Left < curNodeCount then
                                    let idn = curNodes.[rf.Left]
                                    if idn.Right >= 1 then
                                        let fSpan = this.TokSpan(curExtra.[idn.Left + idn.Right - 1])
                                        let fSym =
                                            let rCur = ts.Find(recTy)
                                            if ts.Kinds.[rCur] = PhgTypeKind.Record then syms.TryFindOwned(ts.Data0.[rCur], fSpan, SymKind.Field)
                                            else syms.TryFind(fSpan, SymKind.Field)
                                        if fSym >= 0 then
                                            let fe = syms.Entries.[fSym]
                                            if fe.GlobalNodeId >= 0 then
                                                revWs.RefTarget.[curBase + rfId] <- fe.GlobalNodeId
                                                this.AddEdge(PhgEdgeClass.Reference, PhgEdgeRole.LexicalRef, 0, fe.GlobalNodeId, curBase + rfId)
                                                referenceEdgeCount <- referenceEdgeCount + 1
                                            this.UnifyOrDiag(rfId, fe.TypeId, valTy, CompilerDiagCode.TypeMismatch)
                                            if recTy = PrimType.Unknown && fe.ScopeOrOwner >= 0 then
                                                recTy <- syms.Entries.[fe.ScopeOrOwner].TypeId
                        scratchSp <- valBaseSp
                        if recTy = PrimType.Unknown then ts.FreshVar(curLevel) else recTy
                    | NodeKind.ExprAnonRecd ->
                        let hasCopy = (byte ((n.Header >>> 8) &&& 0xFF) &&& 2uy) <> 0uy
                        let startIdx = if hasCopy && n.Right >= 1 then 1 else 0
                        if hasCopy && n.Right >= 1 then this.CheckExpr(curExtra.[n.Left], depth + 1) |> ignore
                        for i = startIdx to n.Right - 1 do
                            let rfId = curExtra.[n.Left + i]
                            if rfId >= 0 && rfId < curNodeCount then
                                let vt = this.CheckExpr(curNodes.[rfId].Right, depth + 1)
                                this.RecordType(rfId, vt) |> ignore
                        ts.FreshVar(curLevel)
                    | NodeKind.ExprDotGet ->
                        let tgtTy = this.CheckExpr(n.Left, depth + 1)
                        let propSpan = this.TokSpan(n.Right)
                        let rTgt = ts.Find(tgtTy)
                        let tk = ts.Kinds.[rTgt]
                        if tk = PhgTypeKind.Record then
                            let fSym = syms.TryFindOwned(ts.Data0.[rTgt], propSpan)
                            if fSym >= 0 then
                                let fe = syms.Entries.[fSym]
                                if fe.GlobalNodeId >= 0 then
                                    revWs.RefTarget.[curBase + cur] <- fe.GlobalNodeId
                                    this.AddEdge(PhgEdgeClass.Reference, PhgEdgeRole.LexicalRef, 0, fe.GlobalNodeId, curBase + cur)
                                    referenceEdgeCount <- referenceEdgeCount + 1
                                fe.TypeId
                            else
                                ws.AddDiag(CompilerDiagCode.UndefinedIdent, CompilerSeverity.Error, curFileIdx, cur, 0)
                                PrimType.Error
                        else
                            let mutable mId = 0uy
                            if n.Left >= 0 && n.Left < curNodeCount then
                                let ln = curNodes.[n.Left]
                                let lk = byte (ln.Header &&& 0xFF)
                                mId <-
                                    if lk = NodeKind.ExprIdent then classifyIntrinsicModule (this.TokSpan(ln.Token))
                                    elif lk = NodeKind.ExprLongIdent && ln.Right >= 1 then
                                        classifyIntrinsicModule (this.TokSpan(curExtra.[ln.Left + ln.Right - 1]))
                                    else 0uy
                                if mId <> 0uy then
                                    revWs.IntrinsicTag.[curBase + cur] <- PhgIntrinsicTag.pack mId (classifyIntrinsicOp propSpan)
                            if mId <> 0uy then
                                ts.FreshVar(curLevel)
                            else
                                let propTy = this.TryResolveBuiltinProperty(rTgt, propSpan)
                                if propTy >= 0 then propTy
                                elif (tk = PhgTypeKind.Union || tk = PhgTypeKind.Enum || tk = PhgTypeKind.NamedApp) && ts.Data0.[rTgt] >= 0 then
                                    let mSym = syms.TryFindOwned(ts.Data0.[rTgt], propSpan)
                                    if mSym >= 0 then
                                        let me = syms.Entries.[mSym]
                                        if me.GlobalNodeId >= 0 then
                                            revWs.RefTarget.[curBase + cur] <- me.GlobalNodeId
                                            this.AddEdge(PhgEdgeClass.Reference, PhgEdgeRole.LexicalRef, 0, me.GlobalNodeId, curBase + cur)
                                            referenceEdgeCount <- referenceEdgeCount + 1
                                        ts.Instantiate(me.TypeId, me.GenLevel, curLevel)
                                    elif this.IsStrictDotType tk then
                                        ws.AddDiag(CompilerDiagCode.UndefinedIdent, CompilerSeverity.Error, curFileIdx, cur, 0)
                                        PrimType.Error
                                    else
                                        ts.FreshVar(curLevel)
                                elif tk = PhgTypeKind.TypeVar then
                                    let fSym = syms.TryFind(propSpan, SymKind.Field)
                                    if fSym >= 0 && syms.Entries.[fSym].ScopeOrOwner >= 0 then
                                        let recSym = syms.Entries.[fSym].ScopeOrOwner
                                        ts.UnifyEx(rTgt, syms.Entries.[recSym].TypeId) |> ignore
                                        syms.Entries.[fSym].TypeId
                                    elif spanEq propSpan "Length"B || spanEq propSpan "Count"B then PrimType.Int
                                    elif spanEq propSpan "IsSome"B || spanEq propSpan "IsNone"B || spanEq propSpan "IsEmpty"B then PrimType.Bool
                                    else ts.FreshVar(curLevel)
                                elif this.IsStrictDotType tk then
                                    ws.AddDiag(CompilerDiagCode.UndefinedIdent, CompilerSeverity.Error, curFileIdx, cur, 0)
                                    PrimType.Error
                                else
                                    ts.FreshVar(curLevel)
                    | NodeKind.ExprIndexGet ->
                        let tgtTy = this.CheckExpr(n.Left, depth + 1)
                        this.CheckExpr(n.Right, depth + 1) |> ignore
                        let rTgt = ts.Find(tgtTy)
                        match ts.Kinds.[rTgt] with
                        | PhgTypeKind.Array | PhgTypeKind.List | PhgTypeKind.View | PhgTypeKind.ReadOnlyView -> ts.Data0.[rTgt]
                        | PhgTypeKind.String -> PrimType.Char
                        | PhgTypeKind.ByteArray -> PrimType.Int
                        | _ -> ts.FreshVar(curLevel)
                    | NodeKind.ExprIndexRange ->
                        if byte ((n.Header >>> 8) &&& 0xFF) = 1uy then
                            for i = 0 to n.Right - 1 do this.CheckExpr(curExtra.[n.Left + i], depth + 1) |> ignore
                            if n.Right >= 1 then revWs.NodeType.[curBase + curExtra.[n.Left]] else PrimType.Int
                        else
                            let t1 = if n.Left >= 0 then this.CheckExpr(n.Left, depth + 1) else PrimType.Int
                            if n.Right >= 0 then this.CheckExpr(n.Right, depth + 1) |> ignore
                            t1
                    | NodeKind.ExprIndexFromEnd ->
                        this.CheckExpr(n.Left, depth + 1)
                    | NodeKind.ExprFor ->
                        let mark = syms.Mark()
                        if n.Right >= 4 then
                            let loTy = this.CheckExpr(curExtra.[n.Left + 1], depth + 1)
                            let hiTy = this.CheckExpr(curExtra.[n.Left + 2], depth + 1)
                            this.UnifyOrDiag(cur, loTy, hiTy, CompilerDiagCode.TypeMismatch)
                            let varTok = curExtra.[n.Left]
                            if varTok >= 0 && varTok < curTokenCount then
                                let t = curTokens.[varTok]
                                syms.Add(curFileIdx, t.Start, t.Length, curBase + cur, loTy, curLevel, -1, SymKind.Value, 0uy) |> ignore
                            this.CheckExpr(curExtra.[n.Left + 3], depth + 1) |> ignore
                        syms.PopTo(mark)
                        PrimType.Unit
                    | NodeKind.ExprForEach ->
                        let mark = syms.Mark()
                        let mutable resTy = PrimType.Unit
                        if n.Right >= 3 then
                            let srcTy = this.CheckExpr(curExtra.[n.Left + 1], depth + 1)
                            let rSrc = ts.Find(srcTy)
                            let elemTy =
                                match ts.Kinds.[rSrc] with
                                | PhgTypeKind.List | PhgTypeKind.Array | PhgTypeKind.Seq -> ts.Data0.[rSrc]
                                | PhgTypeKind.String -> PrimType.Char
                                | _ -> ts.FreshVar(curLevel)
                            this.CheckPattern(curExtra.[n.Left], elemTy, -1, curLevel, -1, 0) |> ignore
                            let bodyTy = this.CheckExpr(curExtra.[n.Left + 2], depth + 1)
                            if byte ((n.Header >>> 8) &&& 0xFF) = 1uy then resTy <- bodyTy
                        syms.PopTo(mark)
                        resTy
                    | NodeKind.ExprWhile | NodeKind.ExprWhileBang ->
                        let condTy = this.CheckExpr(n.Left, depth + 1)
                        this.UnifyOrDiag(n.Left, PrimType.Bool, condTy, CompilerDiagCode.TypeMismatch)
                        this.CheckExpr(n.Right, depth + 1) |> ignore
                        PrimType.Unit
                    | NodeKind.ExprTryWith ->
                        ws.AddDiag(CompilerDiagCode.ExceptionSyntaxDisallowed, CompilerSeverity.Error, curFileIdx, cur, 0)
                        let bodyTy = this.CheckExpr(n.Left, depth + 1)
                        if n.Right >= 0 then
                            let catchTy = this.CheckMatchClauses(n.Right, PrimType.Unknown, depth + 1)
                            this.UnifyOrDiag(cur, bodyTy, catchTy, CompilerDiagCode.TypeMismatch)
                        bodyTy
                    | NodeKind.ExprTryFinally ->
                        ws.AddDiag(CompilerDiagCode.ExceptionSyntaxDisallowed, CompilerSeverity.Error, curFileIdx, cur, 0)
                        let bodyTy = this.CheckExpr(n.Left, depth + 1)
                        this.CheckExpr(n.Right, depth + 1) |> ignore
                        bodyTy
                    | NodeKind.ExprLongIdentSet | NodeKind.ExprDotSet | NodeKind.ExprIndexSet | NodeKind.ExprSet ->
                        let lhsTy = this.CheckExpr(n.Left, depth + 1)
                        let rhsTy = this.CheckExpr(n.Right, depth + 1)
                        let rLhs = ts.Find(lhsTy)
                        let effLhs = if ts.Kinds.[rLhs] = PhgTypeKind.ByRef then ts.Data0.[rLhs] else lhsTy
                        this.UnifyOrDiag(cur, effLhs, rhsTy, CompilerDiagCode.TypeMismatch)
                        PrimType.Unit
                    | NodeKind.ExprDo | NodeKind.ExprDoBang ->
                        this.CheckExpr(n.Left, depth + 1) |> ignore
                        PrimType.Unit
                    | NodeKind.ExprAssert ->
                        let condTy = this.CheckExpr(n.Left, depth + 1)
                        this.UnifyOrDiag(n.Left, PrimType.Bool, condTy, CompilerDiagCode.TypeMismatch)
                        PrimType.Unit
                    | NodeKind.ExprRequire | NodeKind.ExprInvariant ->
                        let condTy = this.CheckExpr(n.Left, depth + 1)
                        this.UnifyOrDiag(n.Left, PrimType.Bool, condTy, CompilerDiagCode.TypeMismatch)
                        PrimType.Unit
                    | NodeKind.ExprProve ->
                        let pTy = this.CheckExpr(n.Left, depth + 1)
                        let rp = ts.Find(pTy)
                        if ts.Kinds.[rp] <> PhgTypeKind.Unit && ts.Kinds.[rp] <> PhgTypeKind.Bool && ts.Kinds.[rp] <> PhgTypeKind.TypeVar then
                            this.UnifyOrDiag(n.Left, PrimType.Bool, pTy, CompilerDiagCode.TypeMismatch)
                        PrimType.Unit
                    | NodeKind.ExprEnsure ->
                        let isLam =
                            n.Left >= 0 && n.Left < curNodeCount &&
                            byte (curNodes.[n.Left].Header &&& 0xFF) = NodeKind.ExprLambda
                        if isLam then
                            let lamTy = this.CheckExpr(n.Left, depth + 1)
                            let rTy = if curBindingRetTy >= 0 then curBindingRetTy else ts.FreshVar(curLevel)
                            this.UnifyOrDiag(n.Left, ts.MakeFun(rTy, PrimType.Bool), lamTy, CompilerDiagCode.TypeMismatch)
                        else
                            let condTy = this.CheckExpr(n.Left, depth + 1)
                            this.UnifyOrDiag(n.Left, PrimType.Bool, condTy, CompilerDiagCode.TypeMismatch)
                        PrimType.Unit
                    | NodeKind.ExprDecreases ->
                        this.CheckExpr(n.Left, depth + 1) |> ignore
                        PrimType.Unit
                    | NodeKind.ExprCheck ->
                        let condTy = this.CheckExpr(n.Left, depth + 1)
                        this.UnifyOrDiag(n.Left, PrimType.Bool, condTy, CompilerDiagCode.TypeMismatch)
                        if n.Right >= 0 then this.CheckExpr(n.Right, depth + 1)
                        else PrimType.Unit
                    | NodeKind.ExprLazy | NodeKind.ExprEager | NodeKind.ExprFixed
                    | NodeKind.ExprInferredUpcast | NodeKind.ExprInferredDowncast ->
                        this.CheckExpr(n.Left, depth + 1)
                    | NodeKind.ExprQuote ->
                        let innerTy = this.CheckExpr(n.Left, depth + 1)
                        ts.MakeUnary(PhgTypeKind.ExprQuote, innerTy, 0)
                    | NodeKind.ExprYieldOrReturn ->
                        let vTy = this.CheckExpr(n.Left, depth + 1)
                        if compElemTy >= 0 then
                            this.UnifyOrDiag(cur, compElemTy, vTy, CompilerDiagCode.TypeMismatch)
                            PrimType.Unit
                        else vTy
                    | NodeKind.ExprYieldOrReturnFrom ->
                        let vTy = this.CheckExpr(n.Left, depth + 1)
                        if compElemTy >= 0 then
                            let rV = ts.Find(vTy)
                            match ts.Kinds.[rV] with
                            | PhgTypeKind.Seq | PhgTypeKind.List | PhgTypeKind.Array ->
                                this.UnifyOrDiag(cur, compElemTy, ts.Data0.[rV], CompilerDiagCode.TypeMismatch)
                            | _ -> ()
                            PrimType.Unit
                        else vTy
                    | NodeKind.ExprUpcast | NodeKind.ExprDowncast ->
                        this.CheckExpr(n.Left, depth + 1) |> ignore
                        this.ResolveTypeNode(n.Right, 0)
                    | NodeKind.ExprTypeTest ->
                        this.CheckExpr(n.Left, depth + 1) |> ignore
                        this.ResolveTypeNode(n.Right, 0) |> ignore
                        PrimType.Bool
                    | NodeKind.ExprAddressOf ->
                        let innerTy = this.CheckExpr(n.Left, depth + 1)
                        let isNative = byte ((n.Header >>> 8) &&& 0xFF) <> 0uy
                        if isNative then
                            ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, curFileIdx, cur, 0)
                            PrimType.Error
                        else ts.MakeUnary(PhgTypeKind.ByRef, innerTy, 0)
                    | NodeKind.ExprNew ->
                        let tTy = this.ResolveTypeNode(n.Left, 0)
                        if n.Right >= 0 then this.CheckExpr(n.Right, depth + 1) |> ignore
                        tTy
                    | NodeKind.ExprTypeApp ->
                        if n.Right >= 1 then
                            let innerId = curExtra.[n.Left]
                            let fnTy = this.CheckExpr(innerId, depth + 1)
                            let firstArgTy = if n.Right >= 2 then this.ResolveTypeNode(curExtra.[n.Left + 1], 0) else PrimType.Unknown
                            for i = 2 to n.Right - 1 do this.ResolveTypeNode(curExtra.[n.Left + i], 0) |> ignore
                            // Bind explicit type argument for `FnPtr.fromSymbol<'F>` & `Clifford.scalar<'A>` / `Clifford.basis<'A>`!
                            if n.Right >= 2 && innerId >= 0 && innerId < curNodeCount then
                                let modId = PhgIntrinsicTag.moduleOf revWs.IntrinsicTag.[curBase + innerId]
                                let inn = curNodes.[innerId]
                                if modId = PhgIntrinsicModule.FnPtr && byte (inn.Header &&& 0xFF) = NodeKind.ExprLongIdent && inn.Right >= 1 &&
                                   spanEq (this.TokSpan(curExtra.[inn.Left + inn.Right - 1])) "fromSymbol"B then
                                    ts.MakeFun(PrimType.String, ts.MakeUnary(PhgTypeKind.FnPtr, firstArgTy, 0))
                                elif modId = PhgIntrinsicModule.Clifford && byte (inn.Header &&& 0xFF) = NodeKind.ExprLongIdent && inn.Right >= 1 then
                                    let opSp = this.TokSpan(curExtra.[inn.Left + inn.Right - 1])
                                    let rAlg = ts.Find(firstArgTy)
                                    let algId =
                                        if rAlg >= 0 && ts.Kinds.[rAlg] = PhgTypeKind.NamedApp then
                                            let symId = ts.Data0.[rAlg]
                                            if symId >= 0 && symId < syms.Count then
                                                let gDecl = syms.Entries.[symId].GlobalNodeId
                                                let mutable fa = -1
                                                for ai = 0 to revWs.Grades.AlgebraCount - 1 do
                                                    if revWs.Grades.Algebras.[ai].DeclNodeG = gDecl then fa <- ai
                                                fa
                                            else -1
                                        else -1
                                    if algId >= 0 then
                                        if spanEq opSp "scalar"B then
                                            ts.MakeFun(PrimType.Float64, ts.MakeUnary(PhgTypeKind.Multivector, algId, 0))
                                        elif spanEq opSp "basis"B then
                                            ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Float64, ts.MakeUnary(PhgTypeKind.Multivector, algId, -1)))
                                        else fnTy
                                    else fnTy
                                else fnTy
                            else fnTy
                        else PrimType.Unknown
                    | NodeKind.ExprInterpString ->
                        for i = 0 to n.Right - 1 do
                            let chTy = this.CheckExpr(curExtra.[n.Left + i], depth + 1)
                            if ts.Kinds.[ts.Find(chTy)] = PhgTypeKind.TypeVar then
                                ts.Unify(chTy, PrimType.String) |> ignore
                        PrimType.String
                    | NodeKind.ExprCompExpr ->
                        let mutable isSeqBuilder = false
                        let mutable isAsyncBuilder = false
                        let mutable isIncrBuilder = false
                        if n.Left >= 0 && n.Left < curNodeCount then
                            let bn = curNodes.[n.Left]
                            if byte (bn.Header &&& 0xFF) = NodeKind.ExprIdent then
                                let bSp = this.TokSpan(bn.Token)
                                if spanEq bSp "seq"B then isSeqBuilder <- true
                                elif spanEq bSp "async"B then isAsyncBuilder <- true
                                elif spanEq bSp "incremental"B then isIncrBuilder <- true
                            this.CheckExpr(n.Left, depth + 1) |> ignore
                        if isSeqBuilder then
                            let prevElem = compElemTy
                            let elemTy = ts.FreshVar(curLevel)
                            compElemTy <- elemTy
                            if n.Right >= 0 then this.CheckExpr(n.Right, depth + 1) |> ignore
                            compElemTy <- prevElem
                            ts.MakeUnary(PhgTypeKind.Seq, elemTy, 0)
                        elif isAsyncBuilder then
                            let prevElem = compElemTy
                            compElemTy <- -1
                            let bodyTy = if n.Right >= 0 then this.CheckExpr(n.Right, depth + 1) else PrimType.Unit
                            compElemTy <- prevElem
                            ts.MakeUnary(PhgTypeKind.Async, bodyTy, 0)
                        elif isIncrBuilder then
                            let prevElem = compElemTy
                            compElemTy <- -1
                            let bodyTy = if n.Right >= 0 then this.CheckExpr(n.Right, depth + 1) else PrimType.Unit
                            compElemTy <- prevElem
                            ts.MakeUnary(PhgTypeKind.Incremental, bodyTy, 0)
                        elif n.Right >= 0 then this.CheckExpr(n.Right, depth + 1)
                        else ts.FreshVar(curLevel)
                    | NodeKind.ExprDotLambda ->
                        ts.MakeFun(ts.FreshVar(curLevel), ts.FreshVar(curLevel))
                    | NodeKind.ExprObjExpr ->
                        let ty = if n.Right >= 1 then this.ResolveTypeNode(curExtra.[n.Left], 0) else ts.FreshVar(curLevel)
                        for i = 1 to n.Right - 1 do this.CheckDeclOrMember(curExtra.[n.Left + i], -1, depth + 1)
                        ty
                    | _ -> PrimType.Unknown
                this.RecordType(cur, ty)

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member private this.TypePhase4Intrinsic(modId: byte, memTok: int) : int =
        let memSpan = this.TokSpan(memTok)
        let jsVal = ts.MakeNamed(PhgTypeKind.JsValue, 0, 0)
        let credTy = ts.MakeNamed(PhgTypeKind.CredToken, 0, 0)
        match modId with
        | PhgIntrinsicModule.Js ->
            let a0 = ts.FreshVar(curLevel)
            let jsRefA = ts.MakeUnary(PhgTypeKind.JsRef, a0, 0)
            if spanEq memSpan "ofInt"B then ts.MakeFun(PrimType.Int, jsVal)
            elif spanEq memSpan "ofString"B then ts.MakeFun(PrimType.String, jsVal)
            elif spanEq memSpan "ofBool"B then ts.MakeFun(PrimType.Bool, jsVal)
            elif spanEq memSpan "narrowInt"B then ts.MakeFun(jsVal, ts.MakeResult(PrimType.Int, PrimType.String))
            elif spanEq memSpan "narrowString"B then ts.MakeFun(jsVal, ts.MakeResult(PrimType.String, PrimType.String))
            elif spanEq memSpan "narrowBool"B then ts.MakeFun(jsVal, ts.MakeResult(PrimType.Bool, PrimType.String))
            elif spanEq memSpan "callHost"B then ts.MakeFun(PrimType.String, ts.MakeFun(jsVal, ts.MakeResult(jsVal, PrimType.String)))
            elif spanEq memSpan "toRef"B then ts.MakeFun(jsVal, ts.MakeResult(jsRefA, PrimType.String))
            elif spanEq memSpan "fromRef"B then ts.MakeFun(jsRefA, jsVal)
            elif spanEq memSpan "isAbsent"B || spanEq memSpan "isUndefined"B || spanEq memSpan "isNull"B then
                ts.MakeFun(jsVal, PrimType.Bool)
            else ts.FreshVar(curLevel)
        | PhgIntrinsicModule.Mbs ->
            if spanEq memSpan "create"B then ts.MakeFun(PrimType.Int, PrimType.Int)
            elif spanEq memSpan "put"B then ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Int))
            elif spanEq memSpan "get"B then ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Int))
            elif spanEq memSpan "evict"B then ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Unit))
            elif spanEq memSpan "count"B || spanEq memSpan "capacity"B then ts.MakeFun(PrimType.Int, PrimType.Int)
            else ts.FreshVar(curLevel)
        | PhgIntrinsicModule.Nss ->
            if spanEq memSpan "create"B then ts.MakeFun(PrimType.Int, PrimType.Int)
            elif spanEq memSpan "append"B then ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Int)))
            elif spanEq memSpan "verify"B || spanEq memSpan "latest"B || spanEq memSpan "checkpoint"B || spanEq memSpan "count"B then
                ts.MakeFun(PrimType.Int, PrimType.Int)
            elif spanEq memSpan "tamper"B then
                ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Unit)))
            else ts.FreshVar(curLevel)
        | PhgIntrinsicModule.CredAuth ->
            if spanEq memSpan "mintRoot"B then ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, credTy))
            elif spanEq memSpan "attenuate"B then ts.MakeFun(credTy, ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, credTy))))
            elif spanEq memSpan "verifyScope"B then ts.MakeFun(credTy, ts.MakeFun(PrimType.Int, PrimType.Int))
            elif spanEq memSpan "scopeOf"B || spanEq memSpan "epochOf"B || spanEq memSpan "isValid"B then ts.MakeFun(credTy, PrimType.Int)
            elif spanEq memSpan "exportHuk"B || spanEq memSpan "readRawHuk"B then ts.MakeFun(PrimType.Unit, PrimType.Int)
            else ts.FreshVar(curLevel)
        | PhgIntrinsicModule.Gpu ->
            if spanEq memSpan "threadIdx"B || spanEq memSpan "blockIdx"B || spanEq memSpan "blockDim"B then
                ts.MakeFun(PrimType.Unit, PrimType.Int)
            elif spanEq memSpan "launch"B then
                ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, ts.MakeFun(ts.FreshVar(curLevel), PrimType.Unit)))
            else ts.FreshVar(curLevel)
        | PhgIntrinsicModule.Hw ->
            if spanEq memSpan "reg"B then ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Int))
            elif spanEq memSpan "mux"B then ts.MakeFun(PrimType.Bool, ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Int)))
            elif spanEq memSpan "add"B || spanEq memSpan "sub"B || spanEq memSpan "andBit"B || spanEq memSpan "orBit"B || spanEq memSpan "xorBit"B then
                ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Int))
            else ts.FreshVar(curLevel)
        | PhgIntrinsicModule.Observable ->
            let a0 = ts.FreshVar(curLevel)
            let b0 = ts.FreshVar(curLevel)
            let obsA = ts.MakeUnary(PhgTypeKind.Observable, a0, 0)
            let obsB = ts.MakeUnary(PhgTypeKind.Observable, b0, 0)
            let subTy = ts.MakeNamed(PhgTypeKind.Subscription, 0, 0)
            if spanEq memSpan "create"B then ts.MakeFun(PrimType.Unit, obsA)
            elif spanEq memSpan "emit"B then ts.MakeFun(obsA, ts.MakeFun(a0, PrimType.Unit))
            elif spanEq memSpan "subscribe"B then ts.MakeFun(ts.MakeFun(a0, PrimType.Unit), ts.MakeFun(obsA, subTy))
            elif spanEq memSpan "unsubscribe"B then ts.MakeFun(subTy, PrimType.Unit)
            elif spanEq memSpan "map"B then ts.MakeFun(ts.MakeFun(a0, b0), ts.MakeFun(obsA, obsB))
            elif spanEq memSpan "filter"B then ts.MakeFun(ts.MakeFun(a0, PrimType.Bool), ts.MakeFun(obsA, obsA))
            elif spanEq memSpan "scan"B then ts.MakeFun(ts.MakeFun(b0, ts.MakeFun(a0, b0)), ts.MakeFun(b0, ts.MakeFun(obsA, obsB)))
            elif spanEq memSpan "distinctUntilChanged"B then ts.MakeFun(obsA, obsA)
            elif spanEq memSpan "merge"B then ts.MakeFun(obsA, ts.MakeFun(obsA, obsA))
            elif spanEq memSpan "toIncremental"B then ts.MakeFun(a0, ts.MakeFun(obsA, ts.MakeUnary(PhgTypeKind.Incremental, a0, 0)))
            else ts.FreshVar(curLevel)
        | PhgIntrinsicModule.Subscription ->
            let subTy = ts.MakeNamed(PhgTypeKind.Subscription, 0, 0)
            if spanEq memSpan "dispose"B then ts.MakeFun(subTy, PrimType.Unit)
            else ts.FreshVar(curLevel)
        | PhgIntrinsicModule.Actor ->
            let a0 = ts.FreshVar(curLevel)
            let r0 = ts.FreshVar(curLevel)
            if spanEq memSpan "tell"B then ts.MakeFun(a0, ts.MakeFun(r0, PrimType.Unit))
            elif spanEq memSpan "postAndReply"B || spanEq memSpan "ask"B then ts.MakeFun(a0, ts.MakeFun(r0, ts.FreshVar(curLevel)))
            else ts.FreshVar(curLevel)
        | PhgIntrinsicModule.Ariel ->
            ts.MakeFun(PrimType.Unit, PrimType.Unit)
        | PhgIntrinsicModule.Neg ->
            let a0 = ts.FreshVar(curLevel)
            let b0 = ts.FreshVar(curLevel)
            let negA = ts.MakeUnary(PhgTypeKind.Neg, a0, 0)
            let negB = ts.MakeUnary(PhgTypeKind.Neg, b0, 0)
            if spanEq memSpan "eta"B then
                let pairBuf = [| a0; negA |]
                ts.MakeFun(PrimType.Unit, ts.MakeTuple(ReadOnlySpan<int>(pairBuf)))
            elif spanEq memSpan "eps"B then
                ts.MakeFun(a0, ts.MakeFun(negA, PrimType.Unit))
            elif spanEq memSpan "adjoint"B then
                ts.MakeFun(ts.MakeFun(a0, b0), ts.MakeFun(negB, negA))
            else ts.FreshVar(curLevel)
        | PhgIntrinsicModule.Frac ->
            let a0 = ts.FreshVar(curLevel)
            let fracA = ts.MakeUnary(PhgTypeKind.Frac, a0, 0)
            if spanEq memSpan "alloc"B then
                let pairBuf = [| a0; fracA |]
                ts.MakeFun(a0, ts.MakeTuple(ReadOnlySpan<int>(pairBuf)))
            elif spanEq memSpan "discharge"B then
                ts.MakeFun(a0, ts.MakeFun(fracA, ts.MakeResult(PrimType.Unit, PrimType.Int)))
            else ts.FreshVar(curLevel)
        | PhgIntrinsicModule.Contract ->
            let a0 = ts.FreshVar(curLevel)
            if spanEq memSpan "old"B then ts.MakeFun(a0, a0)
            else ts.FreshVar(curLevel)
        | _ -> ts.FreshVar(curLevel)

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member private this.CheckExprLongIdent(cur: int, nLeft: int, nRight: int) : int =
        let mutable intrinsicModId = 0uy
        let mutable retiredPtrHit = false
        if nRight >= 2 then
            let firstSpan = this.TokSpan(curExtra.[nLeft])
            let mSpan = this.TokSpan(curExtra.[nLeft + nRight - 2])
            if isRetiredPtrName firstSpan || isRetiredPtrName mSpan then
                ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, curFileIdx, cur, 0)
                retiredPtrHit <- true
            let mId =
                let m0 = classifyIntrinsicModule mSpan
                if m0 <> 0uy then m0
                elif nRight >= 3 && spanEq firstSpan "Atomic"B then PhgIntrinsicModule.Atomic
                else 0uy
            intrinsicModId <- mId
            if mId <> 0uy then
                let opId = classifyIntrinsicOp (this.TokSpan(curExtra.[nLeft + nRight - 1]))
                revWs.IntrinsicTag.[curBase + cur] <- PhgIntrinsicTag.pack mId opId
            // If receiver (first ident) is an in-scope value (e.g. `p1.X`), record its LexicalRef edge for reachability!
            let recvSym = this.LookupUnqualified(firstSpan, SymKind.Value)
            if recvSym >= 0 then
                let re = syms.Entries.[recvSym]
                if re.GlobalNodeId >= 0 then
                    revWs.RefTarget.[curBase + cur] <- re.GlobalNodeId
                    this.AddEdge(PhgEdgeClass.Reference, PhgEdgeRole.LexicalRef, 0, re.GlobalNodeId, curBase + cur)
                    referenceEdgeCount <- referenceEdgeCount + 1
        if retiredPtrHit then PrimType.Error
        elif intrinsicModId = PhgIntrinsicModule.Format && nRight >= 2 then
            // Format.int / Format.float / Format.bool / Format.hex -> 'a -> string (never resolve to prelude `int`/`float`!)
            ts.MakeFun(ts.FreshVar(curLevel), PrimType.String)
        elif intrinsicModId = PhgIntrinsicModule.NativeDefault && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            if spanEq memSpan "zeroed"B then
                ts.MakeFun(PrimType.Unit, ts.FreshVar(curLevel))
            elif spanEq memSpan "sizeof"B then
                ts.MakeFun(PrimType.Unit, PrimType.Int)
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.FnPtr && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let f0 = ts.FreshVar(curLevel)
            if spanEq memSpan "ofFunction"B || spanEq memSpan "ofExtern"B then
                ts.MakeFun(f0, ts.MakeUnary(PhgTypeKind.FnPtr, f0, 0))
            elif spanEq memSpan "fromSymbol"B then
                // spec/ffi-boundary.md §3.2: FnPtr.fromSymbol is retired; use FnPtr.ofExtern.
                ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, curFileIdx, cur, 0)
                ts.MakeFun(PrimType.String, ts.MakeUnary(PhgTypeKind.FnPtr, f0, 0))
            elif spanEq memSpan "invoke"B then
                ts.MakeFun(ts.MakeUnary(PhgTypeKind.FnPtr, f0, 0), f0)
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.Bits && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            if spanEq memSpan "float32ToInt32Bits"B || spanEq memSpan "float64ToInt64Bits"B then
                ts.MakeFun(PrimType.Float64, PrimType.Int)
            elif spanEq memSpan "int32BitsToFloat32"B || spanEq memSpan "int64BitsToFloat64"B then
                ts.MakeFun(PrimType.Int, PrimType.Float64)
            elif spanEq memSpan "shrUnsigned"B || spanEq memSpan "divUnsigned"B || spanEq memSpan "remUnsigned"B then
                ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Int))
            elif spanEq memSpan "ltUnsigned"B || spanEq memSpan "leUnsigned"B || spanEq memSpan "gtUnsigned"B || spanEq memSpan "geUnsigned"B then
                ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Bool))
            elif spanEq memSpan "htons"B || spanEq memSpan "ntohs"B || spanEq memSpan "htonl"B || spanEq memSpan "ntohl"B then
                ts.MakeFun(PrimType.Int, PrimType.Int)
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.Crypto && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let byteArr = ts.MakeUnary(PhgTypeKind.Array, PrimType.Int, 1)
            if spanEq memSpan "sha1"B then
                ts.MakeFun(ts.FreshVar(curLevel), byteArr)
            elif spanEq memSpan "base64Encode"B then
                ts.MakeFun(ts.FreshVar(curLevel), PrimType.String)
            elif spanEq memSpan "base64Decode"B then
                ts.MakeFun(PrimType.String, byteArr)
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.Atomic && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let v0 = ts.FreshVar(curLevel)
            let r0 = ts.MakeUnary(PhgTypeKind.ByRef, v0, 0)
            if spanEq memSpan "load"B then
                ts.MakeFun(r0, v0)
            elif spanEq memSpan "store"B then
                ts.MakeFun(r0, ts.MakeFun(v0, PrimType.Unit))
            elif spanEq memSpan "exchange"B || spanEq memSpan "fetchAdd"B || spanEq memSpan "fetchSub"B ||
                 spanEq memSpan "fetchAnd"B || spanEq memSpan "fetchOr"B || spanEq memSpan "fetchXor"B then
                ts.MakeFun(r0, ts.MakeFun(v0, v0))
            elif spanEq memSpan "compareExchange"B then
                ts.MakeFun(r0, ts.MakeFun(v0, ts.MakeFun(v0, v0)))
            elif spanEq memSpan "fenceAcquire"B || spanEq memSpan "fenceRelease"B || spanEq memSpan "fenceSeqCst"B then
                ts.MakeFun(PrimType.Unit, PrimType.Unit)
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.Mmio && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            if spanEq memSpan "bind8"B || spanEq memSpan "bind16"B || spanEq memSpan "bind32"B then
                ts.MakeFun(PrimType.String, ts.MakeFun(PrimType.String, PrimType.Int))
            elif spanEq memSpan "read8"B || spanEq memSpan "read16"B || spanEq memSpan "read32"B then
                ts.MakeFun(PrimType.Int, PrimType.Int)
            elif spanEq memSpan "write8"B || spanEq memSpan "write16"B || spanEq memSpan "write32"B then
                ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Unit))
            else ts.FreshVar(curLevel)
        elif intrinsicModId >= PhgIntrinsicModule.Js && intrinsicModId <= PhgIntrinsicModule.Contract && nRight >= 2 then
            this.TypePhase4Intrinsic(intrinsicModId, curExtra.[nLeft + nRight - 1])
        elif intrinsicModId = PhgIntrinsicModule.Reactive && nRight >= 2 then
            let mSpan = this.TokSpan(curExtra.[nLeft + nRight - 2])
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let a0 = ts.FreshVar(curLevel)
            let fn0 = ts.FreshVar(curLevel)
            let sigA = ts.MakeUnary(PhgTypeKind.Signal, a0, 0)
            let incA = ts.MakeUnary(PhgTypeKind.Incremental, a0, 0)
            let stA = ts.MakeUnary(PhgTypeKind.Store, a0, 0)
            let effTy = ts.MakeNamed(PhgTypeKind.Effect, 0, 0)
            let ownTy = ts.MakeNamed(PhgTypeKind.Owner, 0, 0)
            if spanEq mSpan "Signal"B then
                if spanEq memSpan "create"B then ts.MakeFun(a0, sigA)
                elif spanEq memSpan "get"B then ts.MakeFun(sigA, a0)
                elif spanEq memSpan "set"B then ts.MakeFun(sigA, ts.MakeFun(a0, PrimType.Unit))
                elif spanEq memSpan "update"B then ts.MakeFun(sigA, ts.MakeFun(fn0, PrimType.Unit))
                else ts.FreshVar(curLevel)
            elif spanEq mSpan "Memo"B || spanEq mSpan "Incremental"B then
                if spanEq memSpan "create"B then ts.MakeFun(fn0, incA)
                elif spanEq memSpan "createOn"B then ts.MakeFun(fn0, ts.MakeFun(ts.FreshVar(curLevel), incA))
                elif spanEq memSpan "get"B then ts.MakeFun(incA, a0)
                else ts.FreshVar(curLevel)
            elif spanEq mSpan "Effect"B then
                if spanEq memSpan "create"B || spanEq memSpan "createWithCleanup"B then ts.MakeFun(fn0, effTy)
                elif spanEq memSpan "createOn"B then ts.MakeFun(fn0, ts.MakeFun(ts.FreshVar(curLevel), effTy))
                elif spanEq memSpan "detach"B then ts.MakeFun(effTy, PrimType.Unit)
                else ts.FreshVar(curLevel)
            elif spanEq mSpan "Store"B then
                if spanEq memSpan "create"B then ts.MakeFun(a0, stA)
                elif spanEq memSpan "state"B then ts.MakeFun(stA, a0)
                elif spanEq memSpan "setState"B then ts.MakeFun(stA, ts.MakeFun(a0, PrimType.Unit))
                elif spanEq memSpan "subscribe"B then ts.MakeFun(stA, ts.MakeFun(fn0, effTy))
                else ts.FreshVar(curLevel)
            elif spanEq mSpan "Batch"B then
                if spanEq memSpan "run"B then ts.MakeFun(fn0, PrimType.Unit) else ts.FreshVar(curLevel)
            elif spanEq mSpan "Untrack"B then
                if spanEq memSpan "run"B then ts.MakeFun(fn0, a0) else ts.FreshVar(curLevel)
            elif spanEq mSpan "Owner"B then
                if spanEq memSpan "createRoot"B then ts.MakeFun(fn0, ownTy)
                elif spanEq memSpan "dispose"B then ts.MakeFun(ownTy, PrimType.Unit)
                elif spanEq memSpan "onCleanup"B then ts.MakeFun(fn0, PrimType.Unit)
                else ts.FreshVar(curLevel)
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.BorrowedView && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let e0 = ts.FreshVar(curLevel)
            let rv = ts.MakeUnary(PhgTypeKind.ReadOnlyView, e0, 0)
            if spanEq memSpan "ofString"B then
                ts.MakeFun(PrimType.String, ts.MakeUnary(PhgTypeKind.ReadOnlyView, PrimType.Int, 0))
            elif spanEq memSpan "ofArray"B then
                ts.MakeFun(ts.MakeUnary(PhgTypeKind.Array, e0, 1), rv)
            elif spanEq memSpan "length"B then
                ts.MakeFun(rv, PrimType.Int)
            elif spanEq memSpan "item"B || spanEq memSpan "get"B then
                ts.MakeFun(rv, ts.MakeFun(PrimType.Int, e0))
            elif spanEq memSpan "slice"B then
                ts.MakeFun(rv, ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, rv)))
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.View && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let e0 = ts.FreshVar(curLevel)
            let vw = ts.MakeUnary(PhgTypeKind.View, e0, 3)
            let ro = ts.MakeUnary(PhgTypeKind.ReadOnlyView, e0, 0)
            let wo = ts.MakeUnary(PhgTypeKind.View, e0, 2)
            if spanEq memSpan "ofArray"B then
                ts.MakeFun(ts.MakeUnary(PhgTypeKind.Array, e0, 1), vw)
            elif spanEq memSpan "asReadOnly"B then
                ts.MakeFun(vw, ro)
            elif spanEq memSpan "asWriteOnly"B then
                ts.MakeFun(vw, wo)
            elif spanEq memSpan "asReadWrite"B then
                // Widening `ReadOnlyView`/`WriteOnlyView` -> `View` caught by AccessAndRegionChecker (CCS8022)
                let anyV = ts.FreshVar(curLevel)
                ts.MakeFun(anyV, vw)
            elif spanEq memSpan "length"B then
                let anyV = ts.FreshVar(curLevel)
                ts.MakeFun(anyV, PrimType.Int)
            elif spanEq memSpan "get"B || spanEq memSpan "item"B then
                let anyV = ts.FreshVar(curLevel)
                ts.MakeFun(anyV, ts.MakeFun(PrimType.Int, e0))
            elif spanEq memSpan "set"B then
                let anyV = ts.FreshVar(curLevel)
                ts.MakeFun(anyV, ts.MakeFun(PrimType.Int, ts.MakeFun(e0, PrimType.Unit)))
            elif spanEq memSpan "slice"B then
                ts.MakeFun(vw, ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, vw)))
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.Arena && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let e0 = ts.FreshVar(curLevel)
            let ar = ts.MakeUnary(PhgTypeKind.Arena, e0, 0)
            let arRef = ts.MakeUnary(PhgTypeKind.ByRef, ar, 0)
            let vw = ts.MakeUnary(PhgTypeKind.View, e0, 3)
            if spanEq memSpan "fromArray"B then
                ts.MakeFun(ts.MakeUnary(PhgTypeKind.Array, e0, 1), ar)
            elif spanEq memSpan "alloc"B then
                ts.MakeFun(arRef, ts.MakeFun(PrimType.Int, vw))
            elif spanEq memSpan "allocAligned"B then
                ts.MakeFun(arRef, ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, vw)))
            elif spanEq memSpan "remaining"B then
                ts.MakeFun(ar, PrimType.Int)
            elif spanEq memSpan "reset"B then
                ts.MakeFun(arRef, PrimType.Unit)
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.Clifford && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let m0 = ts.FreshVar(curLevel)
            let m1 = ts.FreshVar(curLevel)
            let m2 = ts.FreshVar(curLevel)
            if spanEq memSpan "scalar"B then
                ts.MakeFun(PrimType.Float64, m0)
            elif spanEq memSpan "basis"B then
                ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Float64, m0))
            elif spanEq memSpan "add"B || spanEq memSpan "sub"B then
                // Exact parity & algebra equality checked both by HM (`UnifyEx`) and `GradeDiscipline`!
                ts.MakeFun(m0, ts.MakeFun(m0, m0))
            elif spanEq memSpan "gp"B || spanEq memSpan "outer"B || spanEq memSpan "inner"B || spanEq memSpan "regressive"B then
                ts.MakeFun(m0, ts.MakeFun(m1, m2))
            elif spanEq memSpan "rev"B || spanEq memSpan "involute"B then
                ts.MakeFun(m0, m0)
            elif spanEq memSpan "dual"B then
                ts.MakeFun(m0, m1)
            elif spanEq memSpan "scale"B then
                ts.MakeFun(PrimType.Float64, ts.MakeFun(m0, m0))
            elif spanEq memSpan "grade"B then
                ts.MakeFun(PrimType.Int, ts.MakeFun(m0, m1))
            elif spanEq memSpan "coeff"B then
                ts.MakeFun(PrimType.Int, ts.MakeFun(m0, PrimType.Float64))
            elif spanEq memSpan "expectSupport"B then
                ts.MakeFun(PrimType.Int, ts.MakeFun(m0, m0))
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.Region && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let regTy = syms.Entries.[ws.RegionTypeSym].TypeId
            if spanEq memSpan "create"B then
                ts.MakeFun(PrimType.Int, regTy)
            elif spanEq memSpan "release"B then
                ts.MakeFun(regTy, PrimType.Unit)
            elif spanEq memSpan "alloc"B then
                ts.MakeFun(regTy, ts.MakeFun(PrimType.Int, ts.MakeUnary(PhgTypeKind.Array, ts.FreshVar(curLevel), 1)))
            elif spanEq memSpan "copyOut"B then
                let elem = ts.FreshVar(curLevel)
                let arr = ts.MakeUnary(PhgTypeKind.Array, elem, 1)
                ts.MakeFun(arr, ts.MakeFun(PrimType.Int, arr))
            elif spanEq memSpan "copyTo"B then
                let elem = ts.FreshVar(curLevel)
                let arr = ts.MakeUnary(PhgTypeKind.Array, elem, 1)
                ts.MakeFun(arr, ts.MakeFun(regTy, ts.MakeFun(PrimType.Int, arr)))
            else
                ts.FreshVar(curLevel)
        elif nRight >= 2 && spanEq (this.TokSpan(curExtra.[nLeft + nRight - 2])) "Async"B then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let a0 = ts.FreshVar(curLevel)
            let asA = ts.MakeUnary(PhgTypeKind.Async, a0, 0)
            if spanEq memSpan "RunSynchronously"B then ts.MakeFun(asA, a0)
            elif spanEq memSpan "Parallel"B then
                let arrAs = ts.MakeUnary(PhgTypeKind.Array, asA, 1)
                let arrA = ts.MakeUnary(PhgTypeKind.Array, a0, 1)
                ts.MakeFun(arrAs, ts.MakeUnary(PhgTypeKind.Async, arrA, 0))
            elif spanEq memSpan "Return"B then ts.MakeFun(a0, asA)
            else ts.FreshVar(curLevel)
        elif nRight >= 2 && spanEq (this.TokSpan(curExtra.[nLeft + nRight - 2])) "Console"B then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            if spanEq memSpan "write"B || spanEq memSpan "writeln"B || spanEq memSpan "writeLine"B
               || spanEq memSpan "ewrite"B || spanEq memSpan "ewriteln"B || spanEq memSpan "ewriteLine"B then
                ts.MakeFun(PrimType.String, PrimType.Unit)
            elif spanEq memSpan "readln"B || spanEq memSpan "readLine"B then
                ts.MakeFun(PrimType.Unit, PrimType.String)
            else
                ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.List && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let a0 = ts.FreshVar(curLevel)
            let lA = ts.MakeUnary(PhgTypeKind.List, a0, 0)
            if spanEq memSpan "empty"B then lA
            elif spanEq memSpan "length"B then ts.MakeFun(lA, PrimType.Int)
            elif spanEq memSpan "head"B then ts.MakeFun(lA, a0)
            elif spanEq memSpan "tail"B || spanEq memSpan "rev"B then ts.MakeFun(lA, lA)
            elif spanEq memSpan "isEmpty"B then ts.MakeFun(lA, PrimType.Bool)
            elif spanEq memSpan "contains"B then ts.MakeFun(a0, ts.MakeFun(lA, PrimType.Bool))
            elif spanEq memSpan "map"B then
                let b0 = ts.FreshVar(curLevel)
                ts.MakeFun(ts.MakeFun(a0, b0), ts.MakeFun(lA, ts.MakeUnary(PhgTypeKind.List, b0, 0)))
            elif spanEq memSpan "filter"B then ts.MakeFun(ts.MakeFun(a0, PrimType.Bool), ts.MakeFun(lA, lA))
            elif spanEq memSpan "fold"B then
                let s0 = ts.FreshVar(curLevel)
                ts.MakeFun(ts.MakeFun(s0, ts.MakeFun(a0, s0)), ts.MakeFun(s0, ts.MakeFun(lA, s0)))
            elif spanEq memSpan "exists"B || spanEq memSpan "forall"B then
                ts.MakeFun(ts.MakeFun(a0, PrimType.Bool), ts.MakeFun(lA, PrimType.Bool))
            elif spanEq memSpan "forall2"B then
                let b0 = ts.FreshVar(curLevel)
                let lB = ts.MakeUnary(PhgTypeKind.List, b0, 0)
                ts.MakeFun(ts.MakeFun(a0, ts.MakeFun(b0, PrimType.Bool)), ts.MakeFun(lA, ts.MakeFun(lB, PrimType.Bool)))
            elif spanEq memSpan "sumBy"B then
                ts.MakeFun(ts.MakeFun(a0, PrimType.Int), ts.MakeFun(lA, PrimType.Int))
            elif spanEq memSpan "toSeq"B then ts.MakeFun(lA, ts.MakeUnary(PhgTypeKind.Seq, a0, 0))
            elif spanEq memSpan "append"B then ts.MakeFun(lA, ts.MakeFun(lA, lA))
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.Map && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let k0 = ts.FreshVar(curLevel)
            let v0 = ts.FreshVar(curLevel)
            let mKV = ts.MakeMap(k0, v0)
            if spanEq memSpan "empty"B then mKV
            elif spanEq memSpan "isEmpty"B then ts.MakeFun(mKV, PrimType.Bool)
            elif spanEq memSpan "count"B then ts.MakeFun(mKV, PrimType.Int)
            elif spanEq memSpan "add"B then ts.MakeFun(k0, ts.MakeFun(v0, ts.MakeFun(mKV, mKV)))
            elif spanEq memSpan "tryFind"B then ts.MakeFun(k0, ts.MakeFun(mKV, ts.MakeUnary(PhgTypeKind.Option, v0, 0)))
            elif spanEq memSpan "containsKey"B then ts.MakeFun(k0, ts.MakeFun(mKV, PrimType.Bool))
            elif spanEq memSpan "remove"B then ts.MakeFun(k0, ts.MakeFun(mKV, mKV))
            elif spanEq memSpan "keys"B then ts.MakeFun(mKV, ts.MakeUnary(PhgTypeKind.Seq, k0, 0))
            elif spanEq memSpan "values"B then ts.MakeFun(mKV, ts.MakeUnary(PhgTypeKind.Seq, v0, 0))
            elif spanEq memSpan "forall"B then ts.MakeFun(ts.MakeFun(k0, ts.MakeFun(v0, PrimType.Bool)), ts.MakeFun(mKV, PrimType.Bool))
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.Set && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let a0 = ts.FreshVar(curLevel)
            let sA = ts.MakeUnary(PhgTypeKind.Set, a0, 0)
            if spanEq memSpan "empty"B then sA
            elif spanEq memSpan "isEmpty"B then ts.MakeFun(sA, PrimType.Bool)
            elif spanEq memSpan "count"B then ts.MakeFun(sA, PrimType.Int)
            elif spanEq memSpan "add"B || spanEq memSpan "remove"B then ts.MakeFun(a0, ts.MakeFun(sA, sA))
            elif spanEq memSpan "contains"B then ts.MakeFun(a0, ts.MakeFun(sA, PrimType.Bool))
            elif spanEq memSpan "union"B || spanEq memSpan "intersect"B then ts.MakeFun(sA, ts.MakeFun(sA, sA))
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.Seq && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let a0 = ts.FreshVar(curLevel)
            let sqA = ts.MakeUnary(PhgTypeKind.Seq, a0, 0)
            if spanEq memSpan "empty"B then sqA
            elif spanEq memSpan "toList"B then ts.MakeFun(sqA, ts.MakeUnary(PhgTypeKind.List, a0, 0))
            elif spanEq memSpan "map"B then
                let b0 = ts.FreshVar(curLevel)
                ts.MakeFun(ts.MakeFun(a0, b0), ts.MakeFun(sqA, ts.MakeUnary(PhgTypeKind.Seq, b0, 0)))
            elif spanEq memSpan "filter"B then ts.MakeFun(ts.MakeFun(a0, PrimType.Bool), ts.MakeFun(sqA, sqA))
            elif spanEq memSpan "take"B then ts.MakeFun(PrimType.Int, ts.MakeFun(sqA, sqA))
            elif spanEq memSpan "append"B then ts.MakeFun(sqA, ts.MakeFun(sqA, sqA))
            elif spanEq memSpan "collect"B then
                let b0 = ts.FreshVar(curLevel)
                let sqB = ts.MakeUnary(PhgTypeKind.Seq, b0, 0)
                ts.MakeFun(ts.MakeFun(a0, sqB), ts.MakeFun(sqA, sqB))
            elif spanEq memSpan "fold"B then
                let s0 = ts.FreshVar(curLevel)
                ts.MakeFun(ts.MakeFun(s0, ts.MakeFun(a0, s0)), ts.MakeFun(s0, ts.MakeFun(sqA, s0)))
            elif spanEq memSpan "tryPick"B then
                let b0 = ts.FreshVar(curLevel)
                let optB = ts.MakeUnary(PhgTypeKind.Option, b0, 0)
                ts.MakeFun(ts.MakeFun(a0, optB), ts.MakeFun(sqA, optB))
            elif spanEq memSpan "max"B then ts.MakeFun(sqA, a0)
            elif spanEq memSpan "minBy"B then
                let k0 = ts.FreshVar(curLevel)
                ts.MakeFun(ts.MakeFun(a0, k0), ts.MakeFun(sqA, a0))
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.String && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            if spanEq memSpan "concat"B then
                ts.MakeFun(PrimType.String, ts.MakeFun(ts.MakeUnary(PhgTypeKind.Seq, PrimType.String, 0), PrimType.String))
            elif spanEq memSpan "concat2"B then
                ts.MakeFun(PrimType.String, ts.MakeFun(PrimType.String, PrimType.String))
            elif spanEq memSpan "length"B then
                ts.MakeFun(PrimType.String, PrimType.Int)
            elif spanEq memSpan "contains"B then
                ts.MakeFun(PrimType.String, ts.MakeFun(PrimType.Char, PrimType.Bool))
            elif spanEq memSpan "charAt"B then
                ts.MakeFun(PrimType.String, ts.MakeFun(PrimType.Int, PrimType.Char))
            elif spanEq memSpan "toBytes"B then
                ts.MakeFun(PrimType.String, ts.MakeUnary(PhgTypeKind.Array, PrimType.Int, 1))
            elif spanEq memSpan "fromBytes"B then
                ts.MakeFun(ts.MakeUnary(PhgTypeKind.Array, ts.FreshVar(curLevel), 1), PrimType.String)
            elif spanEq memSpan "substring"B then
                ts.MakeFun(PrimType.String, ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.String)))
            elif spanEq memSpan "startsWith"B || spanEq memSpan "endsWith"B then
                ts.MakeFun(PrimType.String, ts.MakeFun(PrimType.String, PrimType.Bool))
            elif spanEq memSpan "indexOf"B then
                ts.MakeFun(PrimType.String, ts.MakeFun(PrimType.Char, PrimType.Int))
            elif spanEq memSpan "trim"B then
                ts.MakeFun(PrimType.String, PrimType.String)
            else ts.FreshVar(curLevel)
        elif intrinsicModId = PhgIntrinsicModule.Array && nRight >= 2 then
            let memSpan = this.TokSpan(curExtra.[nLeft + nRight - 1])
            let a0 = ts.FreshVar(curLevel)
            let arrA = ts.MakeUnary(PhgTypeKind.Array, a0, 1)
            if spanEq memSpan "zeroCreate"B then ts.MakeFun(PrimType.Int, arrA)
            elif spanEq memSpan "empty"B then arrA
            elif spanEq memSpan "length"B then ts.MakeFun(arrA, PrimType.Int)
            elif spanEq memSpan "isEmpty"B then ts.MakeFun(arrA, PrimType.Bool)
            elif spanEq memSpan "get"B || spanEq memSpan "item"B then ts.MakeFun(arrA, ts.MakeFun(PrimType.Int, a0))
            elif spanEq memSpan "set"B then ts.MakeFun(arrA, ts.MakeFun(PrimType.Int, ts.MakeFun(a0, PrimType.Unit)))
            elif spanEq memSpan "copy"B || spanEq memSpan "rev"B || spanEq memSpan "tail"B then ts.MakeFun(arrA, arrA)
            elif spanEq memSpan "sub"B then ts.MakeFun(arrA, ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, arrA)))
            elif spanEq memSpan "head"B || spanEq memSpan "last"B then ts.MakeFun(arrA, a0)
            elif spanEq memSpan "init"B then ts.MakeFun(PrimType.Int, ts.MakeFun(ts.MakeFun(PrimType.Int, a0), arrA))
            elif spanEq memSpan "blit"B then ts.MakeFun(arrA, ts.MakeFun(PrimType.Int, ts.MakeFun(arrA, ts.MakeFun(PrimType.Int, ts.MakeFun(PrimType.Int, PrimType.Unit)))))
            elif spanEq memSpan "append"B then ts.MakeFun(arrA, ts.MakeFun(arrA, arrA))
            elif spanEq memSpan "concat"B then ts.MakeFun(ts.MakeUnary(PhgTypeKind.Seq, arrA, 0), arrA)
            elif spanEq memSpan "contains"B then ts.MakeFun(a0, ts.MakeFun(arrA, PrimType.Bool))
            elif spanEq memSpan "filter"B then ts.MakeFun(ts.MakeFun(a0, PrimType.Bool), ts.MakeFun(arrA, arrA))
            elif spanEq memSpan "exists"B || spanEq memSpan "forall"B then ts.MakeFun(ts.MakeFun(a0, PrimType.Bool), ts.MakeFun(arrA, PrimType.Bool))
            elif spanEq memSpan "tryFind"B then ts.MakeFun(ts.MakeFun(a0, PrimType.Bool), ts.MakeFun(arrA, ts.MakeUnary(PhgTypeKind.Option, a0, 0)))
            elif spanEq memSpan "iter"B then ts.MakeFun(ts.MakeFun(a0, PrimType.Unit), ts.MakeFun(arrA, PrimType.Unit))
            elif spanEq memSpan "map"B then
                let b0 = ts.FreshVar(curLevel)
                ts.MakeFun(ts.MakeFun(a0, b0), ts.MakeFun(arrA, ts.MakeUnary(PhgTypeKind.Array, b0, 1)))
            elif spanEq memSpan "collect"B then
                let b0 = ts.FreshVar(curLevel)
                let arrB = ts.MakeUnary(PhgTypeKind.Array, b0, 1)
                ts.MakeFun(ts.MakeFun(a0, arrB), ts.MakeFun(arrA, arrB))
            elif spanEq memSpan "fold"B then
                let s0 = ts.FreshVar(curLevel)
                ts.MakeFun(ts.MakeFun(s0, ts.MakeFun(a0, s0)), ts.MakeFun(s0, ts.MakeFun(arrA, s0)))
            elif spanEq memSpan "tryPick"B then
                let b0 = ts.FreshVar(curLevel)
                let optB = ts.MakeUnary(PhgTypeKind.Option, b0, 0)
                ts.MakeFun(ts.MakeFun(a0, optB), ts.MakeFun(arrA, optB))
            else ts.FreshVar(curLevel)
        elif intrinsicModId <> 0uy && nRight >= 2 then
            // Walk explicit module members only; never fall back to unrelated unqualified prelude names (e.g. `Seq.int`, `Array.float`)
            let mutable owner = this.LookupUnqualified(this.TokSpan(curExtra.[nLeft]), 255uy)
            let mutable i = 1
            while i < nRight && owner >= 0 do
                let seg = this.TokSpan(curExtra.[nLeft + i])
                owner <- syms.TryFindOwned(owner, seg)
                i <- i + 1
            if owner >= 0 then
                let e = syms.Entries.[owner]
                if e.GlobalNodeId >= 0 && (e.Kind <> SymKind.Field || revWs.RefTarget.[curBase + cur] < 0) then
                    let g = curBase + cur
                    revWs.RefTarget.[g] <- e.GlobalNodeId
                    this.AddEdge(PhgEdgeClass.Reference, PhgEdgeRole.LexicalRef, 0, e.GlobalNodeId, g)
                    referenceEdgeCount <- referenceEdgeCount + 1
                ts.Instantiate(e.TypeId, e.GenLevel, curLevel)
            else
                ts.FreshVar(curLevel)
        else
            // If the first segment is an in-scope value (not a module/type), walk field/property access strictly by receiver type!
            let mutable handledValueChain = false
            let mutable valueChainTy = PrimType.Error
            if nRight >= 2 then
                let seg0 = this.TokSpan(curExtra.[nLeft])
                let modSym = this.LookupUnqualified(seg0, SymKind.Module)
                let typSym = this.LookupUnqualified(seg0, SymKind.Type)
                let valSym = this.LookupUnqualified(seg0, SymKind.Value)
                if valSym >= 0 && modSym < 0 && typSym < 0 then
                    handledValueChain <- true
                    let mutable curTy = ts.Find(syms.Entries.[valSym].TypeId)
                    let mutable ok = true
                    let mutable i = 1
                    while i < nRight && ok do
                        let seg = this.TokSpan(curExtra.[nLeft + i])
                        let isLast = (i = nRight - 1)
                        let rCur = ts.Find(curTy)
                        let tk = ts.Kinds.[rCur]
                        if tk = PhgTypeKind.Record then
                            let fSym = syms.TryFindOwned(ts.Data0.[rCur], seg)
                            if fSym >= 0 then
                                let fe = syms.Entries.[fSym]
                                if isLast && fe.GlobalNodeId >= 0 && revWs.RefTarget.[curBase + cur] < 0 then
                                    let g = curBase + cur
                                    revWs.RefTarget.[g] <- fe.GlobalNodeId
                                    this.AddEdge(PhgEdgeClass.Reference, PhgEdgeRole.LexicalRef, 0, fe.GlobalNodeId, g)
                                    referenceEdgeCount <- referenceEdgeCount + 1
                                curTy <- ts.Find(fe.TypeId)
                            else
                                ws.AddDiag(CompilerDiagCode.UndefinedIdent, CompilerSeverity.Error, curFileIdx, cur, 0)
                                curTy <- PrimType.Error
                                ok <- false
                        else
                            let propTy = this.TryResolveBuiltinProperty(rCur, seg)
                            if propTy >= 0 then
                                curTy <- ts.Find(propTy)
                            elif (tk = PhgTypeKind.Union || tk = PhgTypeKind.Enum || tk = PhgTypeKind.NamedApp) && ts.Data0.[rCur] >= 0 then
                                let mSym = syms.TryFindOwned(ts.Data0.[rCur], seg)
                                if mSym >= 0 then
                                    let me = syms.Entries.[mSym]
                                    if isLast && me.GlobalNodeId >= 0 then
                                        let g = curBase + cur
                                        revWs.RefTarget.[g] <- me.GlobalNodeId
                                        this.AddEdge(PhgEdgeClass.Reference, PhgEdgeRole.LexicalRef, 0, me.GlobalNodeId, g)
                                        referenceEdgeCount <- referenceEdgeCount + 1
                                    curTy <- ts.Instantiate(me.TypeId, me.GenLevel, curLevel)
                                elif this.IsStrictDotType tk then
                                    ws.AddDiag(CompilerDiagCode.UndefinedIdent, CompilerSeverity.Error, curFileIdx, cur, 0)
                                    curTy <- PrimType.Error
                                    ok <- false
                                else
                                    curTy <- ts.FreshVar(curLevel)
                            elif tk = PhgTypeKind.TypeVar then
                                let fSym = syms.TryFind(seg, SymKind.Field)
                                if fSym >= 0 && syms.Entries.[fSym].ScopeOrOwner >= 0 then
                                    let recSym = syms.Entries.[fSym].ScopeOrOwner
                                    ts.UnifyEx(rCur, syms.Entries.[recSym].TypeId) |> ignore
                                    curTy <- ts.Find(syms.Entries.[fSym].TypeId)
                                elif spanEq seg "Length"B || spanEq seg "Count"B then
                                    curTy <- PrimType.Int
                                elif spanEq seg "IsSome"B || spanEq seg "IsNone"B || spanEq seg "IsEmpty"B then
                                    curTy <- PrimType.Bool
                                else
                                    curTy <- ts.FreshVar(curLevel)
                            elif this.IsStrictDotType tk then
                                ws.AddDiag(CompilerDiagCode.UndefinedIdent, CompilerSeverity.Error, curFileIdx, cur, 0)
                                curTy <- PrimType.Error
                                ok <- false
                            else
                                curTy <- ts.FreshVar(curLevel)
                        i <- i + 1
                    valueChainTy <- curTy
            if handledValueChain then
                valueChainTy
            else
                let sym = this.ResolveLongIdentTokens(nLeft, nRight, 255uy)
                if sym >= 0 then
                    let e = syms.Entries.[sym]
                    if e.GlobalNodeId >= 0 && (e.Kind <> SymKind.Field || revWs.RefTarget.[curBase + cur] < 0) then
                        let g = curBase + cur
                        revWs.RefTarget.[g] <- e.GlobalNodeId
                        this.AddEdge(PhgEdgeClass.Reference, PhgEdgeRole.LexicalRef, 0, e.GlobalNodeId, g)
                        referenceEdgeCount <- referenceEdgeCount + 1
                    ts.Instantiate(e.TypeId, e.GenLevel, curLevel)
                else
                    ts.FreshVar(curLevel)

    member private this.CheckMatchClauses(clausesNodeId: int, scrutTy: int, depth: int) : int =
        if clausesNodeId < 0 || clausesNodeId >= curNodeCount then PrimType.Unit
        else
            let cn = curNodes.[clausesNodeId]
            let resTy = ts.FreshVar(curLevel)
            if byte (cn.Header &&& 0xFF) = NodeKind.ExprMatchClause && byte ((cn.Header >>> 8) &&& 0xFF) = 1uy then
                for i = 0 to cn.Right - 1 do
                    let clId = curExtra.[cn.Left + i]
                    if clId >= 0 && clId < curNodeCount then
                        let cl = curNodes.[clId]
                        let mark = syms.Mark()
                        if cl.Right >= 1 then
                            this.CheckPattern(curExtra.[cl.Left], scrutTy, -1, curLevel, -1, 0) |> ignore
                        if cl.Right >= 2 && curExtra.[cl.Left + 1] >= 0 then
                            let gTy = this.CheckExpr(curExtra.[cl.Left + 1], depth + 1)
                            this.UnifyOrDiag(curExtra.[cl.Left + 1], PrimType.Bool, gTy, CompilerDiagCode.TypeMismatch)
                        if cl.Right >= 3 then
                            let bTy = this.CheckExpr(curExtra.[cl.Left + 2], depth + 1)
                            this.UnifyOrDiag(clId, resTy, bTy, CompilerDiagCode.TypeMismatch)
                            this.RecordType(clId, bTy) |> ignore
                        syms.PopTo(mark)
            this.RecordType(clausesNodeId, resTy)

    // ------------------------------------------------------------------------
    // Pass 2: Module Declarations & Members
    // ------------------------------------------------------------------------
    member private this.CheckDeclOrMember(declId: int, ownerModSym: int, depth: int) =
        if declId < 0 || declId >= curNodeCount || depth > 48 then ()
        else
            let d = curNodes.[declId]
            let dk = byte (d.Header &&& 0xFF)
            match dk with
            | NodeKind.Open ->
                if d.Right >= 1 then
                    let mSym = this.ResolveLongIdentTokens(d.Left, d.Right, SymKind.Module)
                    if mSym >= 0 then ws.PushOpenedMod(mSym)
                this.RecordType(declId, PrimType.Unit) |> ignore
            | NodeKind.LetDecl | NodeKind.RequireDecl | NodeKind.ProveDecl ->
                let isRequireDecl = byte (d.Header &&& 0xFF) = NodeKind.RequireDecl
                let isRec = (byte ((d.Header >>> 8) &&& 0xFF) &&& 1uy) <> 0uy
                let baseSp = scratchSp
                if isRec && d.Right > 0 then
                    ws.EnsureScratch(baseSp + d.Right, baseSp)
                    scratchSp <- baseSp + d.Right
                    for j = 0 to d.Right - 1 do
                        let bId = curExtra.[d.Left + j]
                        let tokIdx = this.ExtractBindingNameTok(bId)
                        if tokIdx >= 0 && tokIdx < curTokenCount then
                            let t = curTokens.[tokIdx]
                            let fv = ts.FreshVar(curLevel)
                            ws.ScratchInts.[baseSp + j] <- syms.Add(curFileIdx, t.Start, t.Length, curBase + bId, fv, curLevel, ownerModSym, SymKind.Value, 2uy)
                        else
                            ws.ScratchInts.[baseSp + j] <- -1
                for j = 0 to d.Right - 1 do
                    let bId = curExtra.[d.Left + j]
                    // Also catch anonymous-module leading `[<FidelityExtern>]` placed on first `let` binding!
                    if j = 0 then
                        let pG = revWs.Parent.[curBase + declId]
                        if pG >= 0 && pG < revWs.NodeKind.Length && revWs.NodeKind.[pG] = NodeKind.Module then
                            let pLoc = revWs.SyntaxOrigin.[pG]
                            if pLoc >= 0 && pLoc < curNodeCount && curNodes.[pLoc].Right >= 3 && curExtra.[curNodes.[pLoc].Left] < 0 && curExtra.[curNodes.[pLoc].Left + 2] = declId then
                                if this.HasForeignExternAttr(curExtra.[curNodes.[pLoc].Left + 1]) then
                                    ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, curFileIdx, bId, 0)
                    let preSym = if isRec then ws.ScratchInts.[baseSp + j] else -1
                    let bTy = this.CheckSingleBinding(bId, preSym, ownerModSym, depth + 1)
                    if isRequireDecl then
                        let mutable r = ts.Find(bTy)
                        let mutable guard = 0
                        while guard < 16 && ts.Kinds.[r] = PhgTypeKind.Fun do
                            r <- ts.Find(ts.Data1.[r])
                            guard <- guard + 1
                        this.UnifyOrDiag(bId, PrimType.Bool, r, CompilerDiagCode.TypeMismatch)
                if isRec && d.Right > 0 then scratchSp <- baseSp
                this.RecordType(declId, PrimType.Unit) |> ignore
            | NodeKind.DoDecl ->
                let et = this.CheckExpr(d.Left, depth + 1)
                this.RecordType(declId, et) |> ignore
            | NodeKind.ValDecl ->
                let fl = byte ((d.Header >>> 8) &&& 0xFF)
                let nameTok = d.Header >>> 16
                let isCallable = (fl &&& 64uy) <> 0uy && d.Right >= 4
                let rawAttrs = if isCallable then curExtra.[d.Left + 3] else d.Right
                let effAttrs =
                    if rawAttrs >= 0 then rawAttrs
                    else
                        let pG = revWs.Parent.[curBase + declId]
                        if pG >= 0 && pG < revWs.NodeKind.Length && revWs.NodeKind.[pG] = NodeKind.Module then
                            let pLoc = revWs.SyntaxOrigin.[pG]
                            if pLoc >= 0 && pLoc < curNodeCount && curNodes.[pLoc].Right >= 3 && curExtra.[curNodes.[pLoc].Left] < 0 && curExtra.[curNodes.[pLoc].Left + 2] = declId then
                                curExtra.[curNodes.[pLoc].Left + 1]
                            else -1
                        else -1
                // Module-level `val` outside `signature ... end` MUST carry a foreign-extern attribute and MUST NOT be `inline`/`mutable`!
                if not (this.HasForeignExternAttr(effAttrs)) || (fl &&& 3uy) <> 0uy then
                    ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, curFileIdx, declId, 0)
                let vTy =
                    if isCallable then
                        let headPat = curExtra.[d.Left]
                        let retTyNode = curExtra.[d.Left + 2]
                        let retTy = if retTyNode >= 0 then this.ResolveTypeNode(retTyNode, 0) else PrimType.Unit
                        if headPat >= 0 && headPat < curNodeCount && byte (curNodes.[headPat].Header &&& 0xFF) = NodeKind.PatLongIdent && curNodes.[headPat].Right >= 2 then
                            let pn = curNodes.[headPat]
                            let paramCount = pn.Right - 1
                            let mark = syms.Mark()
                            let baseSp = scratchSp
                            ws.EnsureScratch(baseSp + paramCount, baseSp)
                            scratchSp <- baseSp + paramCount
                            for pj = 0 to paramCount - 1 do
                                let pTy = ts.FreshVar(curLevel)
                                ws.ScratchInts.[baseSp + pj] <- this.CheckPattern(curExtra.[pn.Left + 1 + pj], pTy, -1, curLevel, -1, 0)
                            if d.Right >= 5 then
                                let prevRetTy = curBindingRetTy
                                curBindingRetTy <- retTy
                                for cj = 4 to d.Right - 1 do
                                    this.CheckExpr(curExtra.[d.Left + cj], depth + 1) |> ignore
                                curBindingRetTy <- prevRetTy
                            let mutable fnTy = retTy
                            for pj = paramCount - 1 downto 0 do
                                fnTy <- ts.MakeFun(ws.ScratchInts.[baseSp + pj], fnTy)
                            scratchSp <- baseSp
                            syms.PopTo(mark)
                            this.RecordType(headPat, fnTy) |> ignore
                            fnTy
                        else
                            if d.Right >= 5 then
                                let prevRetTy = curBindingRetTy
                                curBindingRetTy <- retTy
                                for cj = 4 to d.Right - 1 do
                                    this.CheckExpr(curExtra.[d.Left + cj], depth + 1) |> ignore
                                curBindingRetTy <- prevRetTy
                            retTy
                    elif (fl &&& 192uy) = 0uy && d.Left >= 0 then
                        this.ResolveTypeNode(d.Left, 0)
                    else
                        PrimType.Unit
                this.RecordType(declId, vTy) |> ignore
                if nameTok >= 0 && nameTok < curTokenCount then
                    let span = this.TokSpan(nameTok)
                    let sym =
                        if ownerModSym >= 0 then syms.TryFindOwned(ownerModSym, span, SymKind.Value)
                        else syms.TryFind(span, SymKind.Value)
                    if sym >= 0 then
                        this.UnifyOrDiag(declId, syms.Entries.[sym].TypeId, vTy, CompilerDiagCode.TypeMismatch)
                        syms.UpdateType(sym, vTy, 0)
            | NodeKind.NestedModule ->
                let nameTok = d.Header >>> 16
                let mSym =
                    if nameTok >= 0 && nameTok < curTokenCount then
                        let span = this.TokSpan(nameTok)
                        let owned = if ownerModSym >= 0 then syms.TryFindOwned(ownerModSym, span, SymKind.Module) else -1
                        if owned >= 0 then owned else this.LookupUnqualified(span, SymKind.Module)
                    else ownerModSym
                let savedMod = curModSym
                let savedOpened = ws.OpenedModCount
                curModSym <- mSym
                for j = 1 to d.Right - 1 do
                    this.CheckDeclOrMember(curExtra.[d.Left + j], mSym, depth + 1)
                ws.OpenedModCount <- savedOpened
                curModSym <- savedMod
                this.RecordType(declId, PrimType.Unit) |> ignore
            | NodeKind.ModuleAbbrev ->
                let nameTok = d.Header >>> 16
                if nameTok >= 0 && nameTok < curTokenCount && d.Left >= 0 && d.Left < curNodeCount then
                    let tn = curNodes.[d.Left]
                    let targetMod = if byte (tn.Header &&& 0xFF) = NodeKind.ExprLongIdent then this.ResolveLongIdentTokens(tn.Left, tn.Right, SymKind.Module) else -1
                    if targetMod >= 0 then
                        let t = curTokens.[nameTok]
                        syms.Add(curFileIdx, t.Start, t.Length, syms.Entries.[targetMod].GlobalNodeId, PrimType.Unit, 0, ownerModSym, SymKind.Module, 0uy) |> ignore
                this.RecordType(declId, PrimType.Unit) |> ignore
            | NodeKind.TypesDecl ->
                for ti = 0 to d.Right - 1 do
                    let tdId = curExtra.[d.Left + ti]
                    if tdId >= 0 && tdId < curNodeCount then
                        let td = curNodes.[tdId]
                        if td.Right >= 4 then
                            let membersId = curExtra.[td.Left + 3]
                            if membersId >= 0 && membersId < curNodeCount then
                                let mn = curNodes.[membersId]
                                for mi = 0 to mn.Right - 1 do
                                    this.CheckDeclOrMember(curExtra.[mn.Left + mi], ownerModSym, depth + 1)
                            let reprId = curExtra.[td.Left + 1]
                            if reprId >= 0 && reprId < curNodeCount && byte (curNodes.[reprId].Header &&& 0xFF) = NodeKind.ReprObjectModel then
                                let rn = curNodes.[reprId]
                                for mi = 0 to rn.Right - 1 do
                                    this.CheckDeclOrMember(curExtra.[rn.Left + mi], ownerModSym, depth + 1)
                this.RecordType(declId, PrimType.Unit) |> ignore
            | NodeKind.MemberDefn | NodeKind.MemberAutoProp | NodeKind.MemberCtor | NodeKind.MemberLet ->
                if d.Left >= 0 && d.Left < curNodeCount then
                    if byte (curNodes.[d.Left].Header &&& 0xFF) = NodeKind.Binding then
                        let bt = this.CheckSingleBinding(d.Left, -1, ownerModSym, depth + 1)
                        this.RecordType(declId, bt) |> ignore
                    else
                        let et = this.CheckExpr(d.Left, depth + 1)
                        this.RecordType(declId, et) |> ignore
            | NodeKind.MemberGetSet ->
                if d.Left >= 0 then this.CheckSingleBinding(d.Left, -1, ownerModSym, depth + 1) |> ignore
                if d.Right >= 0 then this.CheckSingleBinding(d.Right, -1, ownerModSym, depth + 1) |> ignore
                this.RecordType(declId, PrimType.Unit) |> ignore
            | NodeKind.MemberInterface ->
                for mi = 1 to d.Right - 1 do
                    this.CheckDeclOrMember(curExtra.[d.Left + mi], ownerModSym, depth + 1)
                this.RecordType(declId, PrimType.Unit) |> ignore
            | _ ->
                if revWs.NodeType.[curBase + declId] = PrimType.Unknown then
                    this.RecordType(declId, PrimType.Unit) |> ignore

    member private this.RunPass2() =
        for f = 0 to fileCount - 1 do
            this.SetFile(f)
            let savedOpened = ws.OpenedModCount
            let root = arenas.[f].Root
            if root >= 0 && root < curNodeCount then
                let rn = curNodes.[root]
                this.RecordType(root, PrimType.Unit) |> ignore
                for i = 0 to rn.Right - 1 do
                    let topId = curExtra.[rn.Left + i]
                    if topId >= 0 && topId < curNodeCount then
                        let tn = curNodes.[topId]
                        let tk = byte (tn.Header &&& 0xFF)
                        this.RecordType(topId, PrimType.Unit) |> ignore
                        if (tk = NodeKind.Module || tk = NodeKind.Namespace) && tn.Right >= 2 then
                            let nameId = curExtra.[tn.Left]
                            let modSym =
                                if nameId >= 0 && nameId < curNodeCount then
                                    let nn = curNodes.[nameId]
                                    if byte (nn.Header &&& 0xFF) = NodeKind.ExprLongIdent && nn.Right >= 1 then
                                        this.ResolveLongIdentTokens(nn.Left, nn.Right, SymKind.Module)
                                    else -1
                                else -1
                            curModSym <- modSym
                            for j = 2 to tn.Right - 1 do
                                this.CheckDeclOrMember(curExtra.[tn.Left + j], modSym, 0)
            ws.OpenedModCount <- savedOpened

    member this.Execute() : PhgRevision =
        if not platform.IsValid then
            ws.AddDiag(CompilerDiagCode.InvalidPlatformWidth, CompilerSeverity.Error, 0, -1, 0)
        this.RunPass0()
        this.RunPass1()
        this.RunPass2()

        // Combined source fingerprint across all files
        let mutable fp = 14695981039346656037UL
        for f = 0 to fileCount - 1 do
            let src = arenas.[f].Source
            let h = hashBytes64 (ReadOnlySpan<byte>(src, 0, src.Length))
            fp <- (fp ^^^ h) * 1099511628211UL

        PhgRevision(
            ws.NextRevisionId(),
            fileCount,
            ws.FileNodeBases,
            ws.FileNodeCounts,
            totalSyntaxNodes,
            totalSyntaxNodes,
            ws.RootNodes,
            revWs.NodeKind,
            revWs.NodeFile,
            revWs.SyntaxOrigin,
            revWs.Parent,
            revWs.ScopeOwner,
            revWs.RefTarget,
            revWs.NodeType,
            revWs.EscapeClass,
            revWs.DemandClass,
            revWs.Placement,
            revWs.SsaVersion,
            revWs.RangeMin,
            revWs.RangeMax,
            revWs.RangeValid,
            revWs.SelectedWidth,
            revWs.SelectedFlags,
            revWs.ElemSelectedWidth,
            revWs.RealRangeMin,
            revWs.RealRangeMax,
            revWs.RealRangeValid,
            revWs.Reachable,
            revWs.IntrinsicTag,
            revWs.StringPoolId,
            revWs.NumericMeet,
            revWs.Edges,
            edgeCount,
            structuralEdgeCount,
            referenceEdgeCount,
            0,
            PhgCsrIndex.Empty,
            ts,
            revWs.Measures,
            revWs.Layouts,
            revWs.Strings,
            revWs.SrtpWitnesses,
            revWs.SrtpWitnessCount,
            revWs.Callables,
            revWs.Continuations,
            revWs.Decisions,
            revWs.Regions,
            revWs.Obligations,
            revWs.Boundaries,
            revWs.Grades,
            revWs.AccessRegions,
            Fidelity.PHG.PhgReactiveStore.PhgReactiveStore.Empty,
            revWs.Substrates,
            fp
        )

/// Execute direct-arena multi-file structural lift + HM/NTU type inference into a Fidelity.PHG revision.
let checkArenasIntoWorkspace (ws: CompilerWorkspace) (arenas: ParseArena[]) (fileCount: int) (platform: PlatformProfile) : PhgRevision =
    ws.BeginCheck(fileCount)
    ws.SetFileSources(arenas, fileCount)
    let ctx = CheckerCtx(ws, arenas, fileCount, platform)
    ctx.Execute()
