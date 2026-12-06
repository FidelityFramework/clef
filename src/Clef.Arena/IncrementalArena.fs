module ClefArena.IncrementalArena

open System
open System.Runtime.CompilerServices
open System.Runtime.InteropServices
open System.Runtime.Intrinsics
open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds
open ClefArena.ClefParser

/// Byte-range text edit applied to a UTF-8 Clef source buffer.
[<Struct>]
type TextEdit =
    val StartByte: int
    val OldLength: int
    val NewBytes: byte[]
    new(startByte, oldLength, newBytes) =
        { StartByte = startByte; OldLength = oldLength; NewBytes = newBytes }

/// A line-aligned top-level declaration island inside a single-module/namespace file.
/// Disjoint contiguous spans in Source, Tokens, LineStarts, Nodes, and Extra enable O(dirty) splice repair.
[<Struct>]
type DeclIsland =
    val ByteStart: int
    val ByteEnd: int
    val LineStartIdx: int
    val LineEndIdx: int
    val TokStart: int
    val TokEnd: int
    val NodeStart: int
    val NodeEnd: int
    val RootNode: int
    val ExtraStart: int
    val ExtraEnd: int
    val DeclCol: int
    val Kind: byte
    val Stamp: uint64
    new(byteStart, byteEnd, lineStartIdx, lineEndIdx, tokStart, tokEnd, nodeStart, nodeEnd, rootNode, extraStart, extraEnd, declCol, kind, stamp) =
        { ByteStart = byteStart
          ByteEnd = byteEnd
          LineStartIdx = lineStartIdx
          LineEndIdx = lineEndIdx
          TokStart = tokStart
          TokEnd = tokEnd
          NodeStart = nodeStart
          NodeEnd = nodeEnd
          RootNode = rootNode
          ExtraStart = extraStart
          ExtraEnd = extraEnd
          DeclCol = declCol
          Kind = kind
          Stamp = stamp }

/// Incremental document holding a ParseArena plus its top-level declaration island index.
[<Struct>]
type IncrementalDoc =
    val Arena: ParseArena
    val Islands: DeclIsland[]
    val CanIncremental: bool
    val HeaderNodeEnd: int
    val HeaderExtraEnd: int
    val ModuleKind: byte
    val ModuleFlags: byte
    val ModuleTok: int
    val ModuleNameNode: int
    val ModuleAttrsNode: int
    new(arena, islands, canIncremental, headerNodeEnd, headerExtraEnd, moduleKind, moduleFlags, moduleTok, moduleNameNode, moduleAttrsNode) =
        { Arena = arena
          Islands = islands
          CanIncremental = canIncremental
          HeaderNodeEnd = headerNodeEnd
          HeaderExtraEnd = headerExtraEnd
          ModuleKind = moduleKind
          ModuleFlags = moduleFlags
          ModuleTok = moduleTok
          ModuleNameNode = moduleNameNode
          ModuleAttrsNode = moduleAttrsNode }

/// Result of applying a TextEdit to an IncrementalDoc.
[<Struct>]
type IncrementalRepairResult =
    val Doc: IncrementalDoc
    val UsedIncremental: bool
    val FirstDirty: int
    val OldLastDirty: int
    val NewLastDirty: int
    new(doc, usedIncremental, firstDirty, oldLastDirty, newLastDirty) =
        { Doc = doc
          UsedIncremental = usedIncremental
          FirstDirty = firstDirty
          OldLastDirty = oldLastDirty
          NewLastDirty = newLastDirty }

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private hashSlice64 (src: byte[]) (startByte: int) (endByte: int) : uint64 =
    let mutable h = 14695981039346656037UL
    let mutable i = startByte
    while i < endByte do
        h <- (h ^^^ uint64 src.[i]) * 1099511628211UL
        i <- i + 1
    h

/// Apply a TextEdit to produce the new UTF-8 source byte[].
let applyTextEdit (src: byte[]) (edit: TextEdit) : byte[] =
    let newLen = src.Length - edit.OldLength + edit.NewBytes.Length
    let dst = GC.AllocateUninitializedArray<byte> newLen
    if edit.StartByte > 0 then
        Buffer.BlockCopy(src, 0, dst, 0, edit.StartByte)
    if edit.NewBytes.Length > 0 then
        Buffer.BlockCopy(edit.NewBytes, 0, dst, edit.StartByte, edit.NewBytes.Length)
    let tailSrcOff = edit.StartByte + edit.OldLength
    let tailLen = src.Length - tailSrcOff
    if tailLen > 0 then
        Buffer.BlockCopy(src, tailSrcOff, dst, edit.StartByte + edit.NewBytes.Length, tailLen)
    dst

/// AVX2 Vector256<int> bulk integer addition: dst[dstOff + i] = src[srcOff + i] + delta.
let shiftIntsSimd (src: int[]) (srcOff: int) (dst: int[]) (dstOff: int) (count: int) (delta: int) =
    if count <= 0 then ()
    elif delta = 0 then
        Array.Copy(src, srcOff, dst, dstOff, count)
    else
        let mutable i = 0
        if Vector256.IsHardwareAccelerated && count >= 8 then
            let vDelta = Vector256.Create(delta)
            let srcSpan = ReadOnlySpan<int>(src, srcOff, count)
            let dstSpan = Span<int>(dst, dstOff, count)
            let limit = count - 8
            while i <= limit do
                let v = Vector256.Create<int>(srcSpan.Slice(i, 8))
                (v + vDelta).CopyTo(dstSpan.Slice(i, 8))
                i <- i + 8
        while i < count do
            dst.[dstOff + i] <- src.[srcOff + i] + delta
            i <- i + 1

/// AVX2 Vector256<int> bulk Tok.Start relocation (4 x 8-byte Toks per 256-bit instruction; Pack unchanged!).
let shiftTokStartsSimd (src: Tok[]) (srcOff: int) (dst: Tok[]) (dstOff: int) (count: int) (byteDelta: int) =
    if count <= 0 then ()
    elif byteDelta = 0 then
        Array.Copy(src, srcOff, dst, dstOff, count)
    else
        let mutable i = 0
        if Vector256.IsHardwareAccelerated && count >= 4 then
            let vDelta = Vector256.Create(byteDelta, 0, byteDelta, 0, byteDelta, 0, byteDelta, 0)
            let srcInts = MemoryMarshal.Cast<Tok, int>(ReadOnlySpan<Tok>(src, srcOff, count))
            let dstInts = MemoryMarshal.Cast<Tok, int>(Span<Tok>(dst, dstOff, count))
            let limit = count - 4
            while i <= limit do
                let intIdx = i * 2
                let v = Vector256.Create<int>(srcInts.Slice(intIdx, 8))
                (v + vDelta).CopyTo(dstInts.Slice(intIdx, 8))
                i <- i + 4
        while i < count do
            let t = src.[srcOff + i]
            dst.[dstOff + i] <- Tok(t.Start + byteDelta, t.Pack)
            i <- i + 1

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private shiftNonNeg (v: int) (delta: int) : int =
    if v >= 0 then v + delta else v

/// Fast 256-entry L1 table classifying how Node.Aux (upper 16 bits of Header) is relocated:
///   0uy = unchanged (count or 0)
///   1uy = token index (+ tokDelta when >= 0)
///   2uy = NodeId (+ nodeDelta when >= 0)
///   3uy = flag-conditional token index (TypeSigParam fl=1, PatNamed fl<>0&&fl<>2&&fl<>4)
let private auxRelocTable : byte[] =
    let t = Array.zeroCreate<byte> 256
    t.[int NodeKind.Binding] <- 1uy
    t.[int NodeKind.MemberAbstract] <- 1uy
    t.[int NodeKind.MemberVal] <- 1uy
    t.[int NodeKind.RecordField] <- 1uy
    t.[int NodeKind.UnionCase] <- 1uy
    t.[int NodeKind.EnumCase] <- 1uy
    t.[int NodeKind.SigNestedModule] <- 1uy
    t.[int NodeKind.ModuleAbbrev] <- 1uy
    t.[int NodeKind.NestedModule] <- 1uy
    t.[int NodeKind.ValDecl] <- 1uy
    t.[int NodeKind.ExceptionDecl] <- 1uy
    t.[int NodeKind.MemberGetSet] <- 2uy
    t.[int NodeKind.TypeSigParam] <- 3uy
    t.[int NodeKind.PatNamed] <- 3uy
    t

/// Fast 256-entry L1 table for LayoutNone (0uy) nodes that still carry token slices or token-in-Left.
///   0uy = pure leaf
///   1uy = Extra[Left..Left+Right) holds token indices (ExprLongIdent, Open, MemberOpen, TypeLongIdent, SigOpen)
///   2uy = Left holds a token index (PatOptionalVal, ExprDotLambda)
///   3uy = PatNamed (fl=2 -> token slice)
let private layoutNoneSubTable : byte[] =
    let t = Array.zeroCreate<byte> 256
    t.[int NodeKind.ExprLongIdent] <- 1uy
    t.[int NodeKind.Open] <- 1uy
    t.[int NodeKind.MemberOpen] <- 1uy
    t.[int NodeKind.TypeLongIdent] <- 1uy
    t.[int NodeKind.SigOpen] <- 1uy
    t.[int NodeKind.PatOptionalVal] <- 2uy
    t.[int NodeKind.ExprDotLambda] <- 2uy
    t.[int NodeKind.PatNamed] <- 3uy
    t

/// Relocate a slice of Nodes and their referenced Extra[] entries by constant offsets `(nodeDelta, extraDelta, tokDelta)`.
/// Directly implements the proved contract of `PhgInvariants.splice_relocation_exact` using the Rocq-extracted `childLayoutTable`.
let relocateSubArena
    (srcNodes: Node[]) (srcNodeOff: int) (dstNodes: Node[]) (dstNodeOff: int) (nodeCount: int)
    (srcExtra: int[]) (srcExtraOff: int) (dstExtra: int[]) (dstExtraOff: int) (extraCount: int)
    (nodeDelta: int) (extraDelta: int) (tokDelta: int) =

    if extraCount > 0 then
        Array.Copy(srcExtra, srcExtraOff, dstExtra, dstExtraOff, extraCount)

    if nodeDelta = 0 && extraDelta = 0 && tokDelta = 0 then
        if nodeCount > 0 then
            Array.Copy(srcNodes, srcNodeOff, dstNodes, dstNodeOff, nodeCount)
    else
        let inline shiftExtraNodeIds (oldStart: int) (cnt: int) =
            if nodeDelta <> 0 && cnt > 0 then
                let baseIdx = dstExtraOff + (oldStart - srcExtraOff)
                for j = 0 to cnt - 1 do
                    let v = dstExtra.[baseIdx + j]
                    if v >= 0 then dstExtra.[baseIdx + j] <- v + nodeDelta

        let inline shiftExtraTokIds (oldStart: int) (cnt: int) =
            if tokDelta <> 0 && cnt > 0 then
                let baseIdx = dstExtraOff + (oldStart - srcExtraOff)
                for j = 0 to cnt - 1 do
                    let v = dstExtra.[baseIdx + j]
                    if v >= 0 then dstExtra.[baseIdx + j] <- v + tokDelta

        for i = 0 to nodeCount - 1 do
            let n = srcNodes.[srcNodeOff + i]
            let hdr = n.Header
            let k = byte (hdr &&& 0xFF)
            let fl = byte ((hdr >>> 8) &&& 0xFF)

            // Fast table-driven Aux relocation
            let newHdr =
                match auxRelocTable.[int k] with
                | 0uy -> hdr
                | 1uy ->
                    let aux = hdr >>> 16
                    if aux >= 0 then makeHeader k fl (aux + tokDelta) else hdr
                | 2uy ->
                    let aux = hdr >>> 16
                    if aux >= 0 then makeHeader k fl (aux + nodeDelta) else hdr
                | _ ->
                    let aux = hdr >>> 16
                    if k = NodeKind.TypeSigParam then
                        if fl = 1uy && aux >= 0 then makeHeader k fl (aux + tokDelta) else hdr
                    else
                        // PatNamed: Aux holds token index ONLY when fl <> 0 && fl <> 2 && fl <> 4
                        if fl <> 0uy && fl <> 2uy && fl <> 4uy && aux >= 0 then makeHeader k fl (aux + tokDelta) else hdr

            let newTok = shiftNonNeg n.Token tokDelta
            let mutable newL = n.Left
            let mutable newR = n.Right

            match childLayoutTable.[int k] with
            | 0uy ->
                match layoutNoneSubTable.[int k] with
                | 0uy -> ()
                | 1uy ->
                    if n.Left >= 0 then
                        shiftExtraTokIds n.Left n.Right
                        newL <- n.Left + extraDelta
                | 2uy ->
                    newL <- shiftNonNeg n.Left tokDelta
                | _ ->
                    if fl = 2uy && n.Left >= 0 then
                        shiftExtraTokIds n.Left n.Right
                        newL <- n.Left + extraDelta
            | 1uy ->
                newL <- shiftNonNeg n.Left nodeDelta
                if k = NodeKind.ExprDotGet then
                    newR <- shiftNonNeg n.Right tokDelta
            | 2uy ->
                newL <- shiftNonNeg n.Left tokDelta
                newR <- shiftNonNeg n.Right nodeDelta
            | 3uy ->
                if k = NodeKind.ExprIndexRange && fl = 1uy then
                    if n.Left >= 0 then
                        shiftExtraNodeIds n.Left n.Right
                        newL <- n.Left + extraDelta
                else
                    newL <- shiftNonNeg n.Left nodeDelta
                    newR <- shiftNonNeg n.Right nodeDelta
            | 4uy ->
                if n.Left >= 0 then
                    shiftExtraNodeIds n.Left n.Right
                    newL <- n.Left + extraDelta
            | 5uy ->
                if n.Left >= 0 then
                    if n.Right > 0 then
                        let baseIdx = dstExtraOff + (n.Left - srcExtraOff)
                        let v0 = dstExtra.[baseIdx]
                        if v0 >= 0 then dstExtra.[baseIdx] <- v0 + tokDelta
                        if nodeDelta <> 0 then
                            for j = 1 to n.Right - 1 do
                                let v = dstExtra.[baseIdx + j]
                                if v >= 0 then dstExtra.[baseIdx + j] <- v + nodeDelta
                    newL <- n.Left + extraDelta
            | _ ->
                if k = NodeKind.PatLongIdent then
                    if n.Left >= 0 then
                        if fl = 0uy then shiftExtraTokIds n.Left n.Right
                        else shiftExtraNodeIds n.Left n.Right
                        newL <- n.Left + extraDelta
                elif k = NodeKind.TypeParen then
                    if fl = 1uy then
                        if n.Left >= 0 then
                            shiftExtraNodeIds n.Left n.Right
                            newL <- n.Left + extraDelta
                    else
                        newL <- shiftNonNeg n.Left nodeDelta
                elif k = NodeKind.ValDecl then
                    if (fl &&& 192uy) <> 0uy then
                        if n.Left >= 0 then
                            shiftExtraNodeIds n.Left n.Right
                            newL <- n.Left + extraDelta
                    else
                        newL <- shiftNonNeg n.Left nodeDelta
                        newR <- shiftNonNeg n.Right nodeDelta
                elif k = NodeKind.PatConst then
                    if fl = 1uy then
                        newL <- shiftNonNeg n.Left tokDelta
                    elif fl = 0uy && n.Left >= 0 then
                        newL <- shiftNonNeg n.Left tokDelta
                        newR <- shiftNonNeg n.Right nodeDelta

            dstNodes.[dstNodeOff + i] <- Node(newHdr, newTok, newL, newR)

/// Compute 0-based line index of byte offset via binary search over `lineStarts[0 .. lineCount - 1]`.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private findLineIdx (lineStarts: int[]) (lineCount: int) (byteOff: int) : int =
    let mutable lo = 0
    let mutable hi = lineCount - 1
    while lo < hi do
        let mid = (lo + hi + 1) >>> 1
        if lineStarts.[mid] <= byteOff then lo <- mid else hi <- mid - 1
    lo

/// Build line-aligned DeclIsland[] from raw ParsedDeclSpan[] of a single-module arena.
/// Declarations starting on the same line are merged into one line-aligned island only if needed;
/// wait: each ParsedDeclSpan is kept 1-to-1 when it starts on a strictly later line than the previous one.
let private buildIslands (a: ParseArena) (spans: ParsedDeclSpan[]) : DeclIsland[] * bool =
    if spans.Length = 0 then Array.empty, true
    else
        let islands = GC.AllocateUninitializedArray<DeclIsland> spans.Length
        let mutable ok = true
        // Ensure island 0 starts strictly after any module/namespace header line (never sharing a line with the header!)
        let mutable prevLine =
            if spans.[0].TokStart > 0 then
                findLineIdx a.LineStarts a.LineCount a.Tokens.[spans.[0].TokStart - 1].Start
            else -1
        for i = 0 to spans.Length - 1 do
            let sp = spans.[i]
            let firstTokByte = a.Tokens.[sp.TokStart].Start
            let lIdx = findLineIdx a.LineStarts a.LineCount firstTokByte
            if lIdx <= prevLine then
                // Two top-level declarations on the same line -> disable incremental for this file
                ok <- false
            prevLine <- lIdx
            let bStart = a.LineStarts.[lIdx]
            // Verify only horizontal whitespace precedes the island's first token on its line
            // (rules out `(* ...\n *) let x = ...` where a multiline comment closes on the island's start line!)
            let mutable p = bStart
            while p < firstTokByte && ok do
                let ch = a.Source.[p]
                if ch <> ' 'B && ch <> '\t'B then ok <- false
                p <- p + 1
            let lEnd, bEnd =
                if i + 1 < spans.Length then
                    let nextByte = a.Tokens.[spans.[i + 1].TokStart].Start
                    let nl = findLineIdx a.LineStarts a.LineCount nextByte
                    nl, a.LineStarts.[nl]
                else
                    a.LineCount, a.Source.Length
            let k = byte (a.Nodes.[sp.RootNode].Header &&& 0xFF)
            let stamp = hashSlice64 a.Source bStart bEnd
            islands.[i] <- DeclIsland(bStart, bEnd, lIdx, lEnd, sp.TokStart, sp.TokEnd, sp.NodeStart, sp.NodeEnd, sp.RootNode, sp.ExtraStart, sp.ExtraEnd, sp.DeclCol, k, stamp)
        islands, ok

/// Parse a Clef implementation file and build its IncrementalDoc with declaration-island index.
let create (src: byte[]) : IncrementalDoc =
    let arena, spans, singleMod, hdrN, hdrE, modK, modFl, modTok, modName, modAttrs =
        parseImplWithDeclSpans src
    let span = ReadOnlySpan<byte>(src)
    let hasCondDir =
        span.IndexOf("#if"B) >= 0 || span.IndexOf("#el"B) >= 0 || span.IndexOf("#en"B) >= 0
    if not singleMod || spans.Length = 0 || hasCondDir then
        IncrementalDoc(arena, Array.empty, false, hdrN, hdrE, modK, modFl, modTok, modName, modAttrs)
    else
        let islands, alignedOk = buildIslands arena spans
        IncrementalDoc(arena, islands, alignedOk, hdrN, hdrE, modK, modFl, modTok, modName, modAttrs)

/// Apply a TextEdit to an IncrementalDoc using O(dirty) declaration-island splice repair + AVX2 relocation.
/// Falls back to full reparse only when the edit touches the module header, `#if` directives,
/// or changes multiline comment/string nesting across an island boundary.
let applyEdit (doc: IncrementalDoc) (edit: TextEdit) : IncrementalRepairResult =
    let newSrc = applyTextEdit doc.Arena.Source edit
    let fullFallback () =
        let fresh = create newSrc
        IncrementalRepairResult(fresh, false, 0, max 0 (doc.Islands.Length - 1), max 0 (fresh.Islands.Length - 1))

    let editSpan = ReadOnlySpan<byte>(edit.NewBytes)
    let editHasCond =
        editSpan.IndexOf("#if"B) >= 0 || editSpan.IndexOf("#el"B) >= 0 || editSpan.IndexOf("#en"B) >= 0
    if not doc.CanIncremental || doc.Islands.Length = 0 || editHasCond then
        fullFallback ()
    else
        let islands = doc.Islands
        let editStart = edit.StartByte
        let editEndOld = edit.StartByte + edit.OldLength
        let byteDelta = edit.NewBytes.Length - edit.OldLength

        // Edit before the first declaration island (touches module/namespace header or file attributes)
        if editStart < islands.[0].ByteStart then
            fullFallback ()
        else
            // Find minimal contiguous dirty island range [firstDirty .. lastDirty]
            let mutable firstDirty = 0
            while firstDirty + 1 < islands.Length && islands.[firstDirty].ByteEnd <= editStart do
                firstDirty <- firstDirty + 1
            // If edit starts right at island boundary (e.g. deleting preceding '\n'), include previous island too
            if editStart = islands.[firstDirty].ByteStart && firstDirty > 0 then
                firstDirty <- firstDirty - 1

            let mutable lastDirty = firstDirty
            while lastDirty + 1 < islands.Length && islands.[lastDirty].ByteEnd < editEndOld do
                lastDirty <- lastDirty + 1
            // If edit ends right on boundary and may have altered trailing newline before next island, absorb next island
            if editEndOld = islands.[lastDirty].ByteEnd && lastDirty + 1 < islands.Length then
                lastDirty <- lastDirty + 1

            // Ensure newDirtyByteEnd is still cleanly after a '\n' when suffix exists
            let dirtyByteStart = islands.[firstDirty].ByteStart
            let mutable newDirtyByteEnd = islands.[lastDirty].ByteEnd + byteDelta
            while lastDirty + 1 < islands.Length && (newDirtyByteEnd <= dirtyByteStart || newSrc.[newDirtyByteEnd - 1] <> '\n'B) do
                lastDirty <- lastDirty + 1
                newDirtyByteEnd <- islands.[lastDirty].ByteEnd + byteDelta

            // Re-lex and re-parse ONLY the dirty slice [dirtyByteStart .. newDirtyByteEnd)
            let dirtyArena, dirtySpans, hitHazard = parseDeclSliceCore newSrc dirtyByteStart newDirtyByteEnd None
            if hitHazard || not dirtyArena.Ok then
                fullFallback ()
            else
                // Verify all newly parsed dirty declarations are line-aligned and valid
                let oldArena = doc.Arena
                let hasSuffix = lastDirty + 1 < islands.Length

                // 1. Splice Tokens (prefix verbatim + dirty excl. Eof + suffix shifted by +byteDelta via AVX2)
                let prefixTokCount = islands.[firstDirty].TokStart
                let dirtyTokCount = dirtyArena.TokenCount - 1 // exclude slice sentinel Eof
                let suffixTokStart = if hasSuffix then islands.[lastDirty + 1].TokStart else oldArena.TokenCount - 1
                let suffixTokCount = oldArena.TokenCount - suffixTokStart // includes final Eof!
                let newTokCount = prefixTokCount + dirtyTokCount + suffixTokCount
                let newTokens = GC.AllocateUninitializedArray<Tok> newTokCount
                if prefixTokCount > 0 then
                    Array.Copy(oldArena.Tokens, 0, newTokens, 0, prefixTokCount)
                if dirtyTokCount > 0 then
                    Array.Copy(dirtyArena.Tokens, 0, newTokens, prefixTokCount, dirtyTokCount)
                shiftTokStartsSimd oldArena.Tokens suffixTokStart newTokens (prefixTokCount + dirtyTokCount) suffixTokCount byteDelta

                // 2. Splice LineStarts (prefix verbatim + dirty + suffix shifted by +byteDelta via AVX2)
                let prefixLineCount = islands.[firstDirty].LineStartIdx
                let mutable dirtyLineCount = dirtyArena.LineCount
                if hasSuffix && dirtyLineCount > 0 && dirtyArena.LineStarts.[dirtyLineCount - 1] = newDirtyByteEnd then
                    dirtyLineCount <- dirtyLineCount - 1
                let suffixLineStart = if hasSuffix then islands.[lastDirty + 1].LineStartIdx else oldArena.LineCount
                let suffixLineCount = oldArena.LineCount - suffixLineStart
                let newLineCount = prefixLineCount + dirtyLineCount + suffixLineCount
                let newLineStarts = GC.AllocateUninitializedArray<int> newLineCount
                if prefixLineCount > 0 then
                    Array.Copy(oldArena.LineStarts, 0, newLineStarts, 0, prefixLineCount)
                if dirtyLineCount > 0 then
                    Array.Copy(dirtyArena.LineStarts, 0, newLineStarts, prefixLineCount, dirtyLineCount)
                shiftIntsSimd oldArena.LineStarts suffixLineStart newLineStarts (prefixLineCount + dirtyLineCount) suffixLineCount byteDelta

                // 3. Splice Nodes & Extra (prefix verbatim + dirty relocated + suffix relocated + 2 wrapper nodes: Module & File)
                let prefixNodeCount = islands.[firstDirty].NodeStart
                let dirtyNodeCount = dirtyArena.NodeCount
                let suffixNodeStart = if hasSuffix then islands.[lastDirty + 1].NodeStart else oldArena.NodeCount - 2
                let suffixNodeCount = (oldArena.NodeCount - 2) - suffixNodeStart // exclude old Module and File nodes
                let totalDeclIslands = firstDirty + dirtySpans.Length + (if hasSuffix then islands.Length - (lastDirty + 1) else 0)

                let prefixExtraCount = islands.[firstDirty].ExtraStart
                let dirtyExtraCount = dirtyArena.ExtraCount
                let suffixExtraStart = if hasSuffix then islands.[lastDirty + 1].ExtraStart else islands.[lastDirty].ExtraEnd
                let suffixExtraEnd = if hasSuffix then islands.[islands.Length - 1].ExtraEnd else suffixExtraStart
                let suffixExtraCount = suffixExtraEnd - suffixExtraStart

                let modExtraCount = 2 + totalDeclIslands // [nameNode; attrsNode; decl0; decl1; ...]
                let newExtraCount = prefixExtraCount + dirtyExtraCount + suffixExtraCount + modExtraCount + 1 // +1 for File's [modNode]
                let newNodeCount = prefixNodeCount + dirtyNodeCount + suffixNodeCount + 2 // + Module + File

                let newNodes = GC.AllocateUninitializedArray<Node> newNodeCount
                let newExtra = GC.AllocateUninitializedArray<int> newExtraCount

                // Copy prefix (header + prefix declarations) verbatim
                if prefixNodeCount > 0 then
                    Array.Copy(oldArena.Nodes, 0, newNodes, 0, prefixNodeCount)
                if prefixExtraCount > 0 then
                    Array.Copy(oldArena.Extra, 0, newExtra, 0, prefixExtraCount)

                // Relocate dirty sub-arena into [prefixNodeCount .. prefixNodeCount + dirtyNodeCount)
                let dirtyNodeDelta = prefixNodeCount
                let dirtyExtraDelta = prefixExtraCount
                let dirtyTokDelta = prefixTokCount
                relocateSubArena
                    dirtyArena.Nodes 0 newNodes prefixNodeCount dirtyNodeCount
                    dirtyArena.Extra 0 newExtra prefixExtraCount dirtyExtraCount
                    dirtyNodeDelta dirtyExtraDelta dirtyTokDelta

                // Relocate suffix sub-arena into [prefixNodeCount + dirtyNodeCount ..)
                let suffixDstNodeOff = prefixNodeCount + dirtyNodeCount
                let suffixDstExtraOff = prefixExtraCount + dirtyExtraCount
                let suffixNodeDelta = suffixDstNodeOff - suffixNodeStart
                let suffixExtraDelta = suffixDstExtraOff - suffixExtraStart
                let suffixTokDelta = (prefixTokCount + dirtyTokCount) - suffixTokStart
                if suffixNodeCount > 0 || suffixExtraCount > 0 then
                    relocateSubArena
                        oldArena.Nodes suffixNodeStart newNodes suffixDstNodeOff suffixNodeCount
                        oldArena.Extra suffixExtraStart newExtra suffixDstExtraOff suffixExtraCount
                        suffixNodeDelta suffixExtraDelta suffixTokDelta

                // 4. Rebuild updated DeclIsland[] and emit fresh Module + File wrapper nodes
                let newIslands = GC.AllocateUninitializedArray<DeclIsland> totalDeclIslands
                let modExtraStart = prefixExtraCount + dirtyExtraCount + suffixExtraCount
                newExtra.[modExtraStart] <- doc.ModuleNameNode
                newExtra.[modExtraStart + 1] <- doc.ModuleAttrsNode

                // Prefix islands (completely unchanged!)
                for i = 0 to firstDirty - 1 do
                    newIslands.[i] <- islands.[i]
                    newExtra.[modExtraStart + 2 + i] <- islands.[i].RootNode

                // Dirty islands (newly parsed)
                let mutable dirtyAlignedOk = true
                let mutable prevL = if firstDirty > 0 then islands.[firstDirty - 1].LineStartIdx else -1
                for j = 0 to dirtySpans.Length - 1 do
                    let sp = dirtySpans.[j]
                    let gTokStart = sp.TokStart + dirtyTokDelta
                    let gTokEnd = sp.TokEnd + dirtyTokDelta
                    let gNodeStart = sp.NodeStart + dirtyNodeDelta
                    let gNodeEnd = sp.NodeEnd + dirtyNodeDelta
                    let gRoot = sp.RootNode + dirtyNodeDelta
                    let gExtraStart = sp.ExtraStart + dirtyExtraDelta
                    let gExtraEnd = sp.ExtraEnd + dirtyExtraDelta
                    let lIdx = findLineIdx newLineStarts newLineCount newTokens.[gTokStart].Start
                    if lIdx <= prevL then dirtyAlignedOk <- false
                    prevL <- lIdx
                    let bStart = newLineStarts.[lIdx]
                    let lEnd, bEnd =
                        if j + 1 < dirtySpans.Length then
                            let nextTokByte = newTokens.[dirtySpans.[j + 1].TokStart + dirtyTokDelta].Start
                            let nl = findLineIdx newLineStarts newLineCount nextTokByte
                            nl, newLineStarts.[nl]
                        elif hasSuffix then
                            prefixLineCount + dirtyLineCount, newDirtyByteEnd
                        else
                            newLineCount, newSrc.Length
                    let k = byte (newNodes.[gRoot].Header &&& 0xFF)
                    let stamp = hashSlice64 newSrc bStart bEnd
                    newIslands.[firstDirty + j] <-
                        DeclIsland(bStart, bEnd, lIdx, lEnd, gTokStart, gTokEnd, gNodeStart, gNodeEnd, gRoot, gExtraStart, gExtraEnd, sp.DeclCol, k, stamp)
                    newExtra.[modExtraStart + 2 + firstDirty + j] <- gRoot

                // Suffix islands (stamps preserved unchanged! offsets shifted by exact constants)
                let lineDelta = (prefixLineCount + dirtyLineCount) - suffixLineStart
                if hasSuffix then
                    for s = lastDirty + 1 to islands.Length - 1 do
                        let isl = islands.[s]
                        let dstIdx = firstDirty + dirtySpans.Length + (s - (lastDirty + 1))
                        let shiftedRoot = isl.RootNode + suffixNodeDelta
                        newIslands.[dstIdx] <-
                            DeclIsland(
                                isl.ByteStart + byteDelta,
                                isl.ByteEnd + byteDelta,
                                isl.LineStartIdx + lineDelta,
                                isl.LineEndIdx + lineDelta,
                                isl.TokStart + suffixTokDelta,
                                isl.TokEnd + suffixTokDelta,
                                isl.NodeStart + suffixNodeDelta,
                                isl.NodeEnd + suffixNodeDelta,
                                shiftedRoot,
                                isl.ExtraStart + suffixExtraDelta,
                                isl.ExtraEnd + suffixExtraDelta,
                                isl.DeclCol,
                                isl.Kind,
                                isl.Stamp
                            )
                        newExtra.[modExtraStart + 2 + dstIdx] <- shiftedRoot

                // Emit Module/Namespace wrapper node and File root node
                let modNodeIdx = newNodeCount - 2
                let fileNodeIdx = newNodeCount - 1
                newNodes.[modNodeIdx] <- Node(makeHeader doc.ModuleKind doc.ModuleFlags 0, doc.ModuleTok, modExtraStart, modExtraCount)
                let fileExtraStart = modExtraStart + modExtraCount
                newExtra.[fileExtraStart] <- modNodeIdx
                newNodes.[fileNodeIdx] <- Node(makeHeader NodeKind.File 0uy 0, 0, fileExtraStart, 1)

                let newArena =
                    ParseArena(
                        newSrc,
                        newTokens,
                        newTokCount,
                        newLineStarts,
                        newLineCount,
                        newNodes,
                        newNodeCount,
                        newExtra,
                        newExtraCount,
                        fileNodeIdx,
                        true,
                        -1,
                        Array.empty,
                        0
                    )
                let newDoc =
                    IncrementalDoc(
                        newArena,
                        newIslands,
                        dirtyAlignedOk && newIslands.Length > 0,
                        doc.HeaderNodeEnd,
                        doc.HeaderExtraEnd,
                        doc.ModuleKind,
                        doc.ModuleFlags,
                        doc.ModuleTok,
                        doc.ModuleNameNode,
                        doc.ModuleAttrsNode
                    )
                let newLastDirty = firstDirty + dirtySpans.Length - 1
                IncrementalRepairResult(newDoc, true, firstDirty, lastDirty, newLastDirty)
