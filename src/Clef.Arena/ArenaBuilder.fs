module ClefArena.ArenaBuilder

open System
open System.Runtime.CompilerServices
open System.Runtime.Intrinsics
open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds
open ClefArena.Utf8Lexer

/// .cctor-free ThreadStatic scratch buffer holder (fsharp-jit-hot-paths rule #4).
/// Eliminates per-parse scratch array allocation completely.
[<AbstractClass; Sealed>]
type private ScratchTls =
    [<ThreadStatic; DefaultValue>]
    static val mutable private buf : int[]
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    static member Rent() : int[] =
        let b = ScratchTls.buf
        if not (Object.ReferenceEquals(b, null)) then b
        else
            let arr = GC.AllocateUninitializedArray<int> 128
            ScratchTls.buf <- arr
            arr
    static member Update(arr: int[]) =
        ScratchTls.buf <- arr

/// Mutable parser state holding flat arena arrays and O(1) amortized line/column cursor.
/// Supports both fresh-array mode and zero-allocation pooled ArenaWorkspace reuse!
[<Sealed>]
type ParserState(initNodes: Node[], initExtra: int[], initScratch: int[], useTlsScratch: bool) =
    let mutable src : byte[] = Array.empty
    let mutable toks : Tok[] = Array.empty
    let mutable tokCount = 0
    let mutable lineStarts : int[] = Array.empty
    let mutable lineCount = 0

    let mutable nodes = initNodes
    let mutable nodeCount = 0
    let mutable extra = initExtra
    let mutable extraCount = 0

    let mutable scratch = initScratch
    let mutable scratchCount = 0

    let mutable pos = 0
    let mutable cachedLine = 0

    let mutable hasError = false
    let mutable errorTok = -1
    let mutable diags : Diag[] = Array.empty
    let mutable diagCount = 0

    let mutable pendingGreater = 0

    /// Fresh-allocation factory (no `as this`, keeping zero `init@` guards on RyuJIT hot members).
    static member CreateFresh(source: byte[], lex: LexResult) : ParserState =
        let n = GC.AllocateUninitializedArray<Node>(max 12 (lex.TokenCount + 4))
        let e = GC.AllocateUninitializedArray<int>(max 8 (lex.TokenCount / 3 + 4))
        let st = ParserState(n, e, ScratchTls.Rent(), true)
        st.Reset(source, lex)
        st

    /// Reset parser state in place for a new source + LexResult (zero GC allocations!).
    member this.Reset(source: byte[], lex: LexResult) =
        src <- source
        toks <- lex.Tokens
        tokCount <- lex.TokenCount
        lineStarts <- lex.LineStarts
        lineCount <- lex.LineCount
        if nodes.Length < tokCount + 4 then
            let mutable cap = max 16 nodes.Length
            while cap < tokCount + 4 do cap <- cap * 2
            nodes <- GC.AllocateUninitializedArray<Node> cap
        if extra.Length < tokCount / 3 + 4 then
            let mutable cap = max 16 extra.Length
            while cap < tokCount / 3 + 4 do cap <- cap * 2
            extra <- GC.AllocateUninitializedArray<int> cap
        nodeCount <- 0
        extraCount <- 0
        scratchCount <- 0
        pos <- 0
        cachedLine <- 0
        pendingGreater <- 0
        diagCount <- 0
        hasError <- lex.HasError
        errorTok <- if lex.HasError then lex.ErrorTok else -1
        if lex.HasError then
            this.AddDiag(lex.ErrorCode, lex.ErrorTok, lex.ErrorTok, 0)

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member private _.GrowNodes(need: int) =
        let mutable cap = max 16 (nodes.Length * 2)
        while cap < need do cap <- cap * 2
        let next = GC.AllocateUninitializedArray<Node> cap
        Array.Copy(nodes, 0, next, 0, nodeCount)
        nodes <- next

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member private _.GrowExtra(need: int) =
        let mutable cap = max 16 (extra.Length * 2)
        while cap < need do cap <- cap * 2
        let next = GC.AllocateUninitializedArray<int> cap
        Array.Copy(extra, 0, next, 0, extraCount)
        extra <- next

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member private _.GrowScratch(need: int) =
        let mutable cap = max 64 (scratch.Length * 2)
        while cap < need do cap <- cap * 2
        let next = GC.AllocateUninitializedArray<int> cap
        Array.Copy(scratch, 0, next, 0, scratchCount)
        scratch <- next
        if useTlsScratch then ScratchTls.Update(next)

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member _.AddDiag(code: int, startTok: int, endTok: int, expectedKind: int) =
        if diagCount >= diags.Length then
            let next = GC.AllocateUninitializedArray<Diag>(max 4 (diags.Length * 2))
            if diagCount > 0 then Array.Copy(diags, 0, next, 0, diagCount)
            diags <- next
        let st = max 0 (min (tokCount - 1) startTok)
        let et = max st (min (tokCount - 1) endTok)
        diags.[diagCount] <- Diag(code, st, et, expectedKind)
        diagCount <- diagCount + 1

    member _.Source = src
    member _.Tokens = toks
    member _.TokenCount = tokCount
    member _.Nodes = nodes
    member _.NodeCount = nodeCount
    member _.Extra = extra
    member _.ExtraCount = extraCount
    member _.Pos with get() = pos and set v = pos <- v
    member _.PendingGreater with get() = pendingGreater and set v = pendingGreater <- v
    member _.HasError = hasError
    member _.ErrorToken = errorTok
    member _.DiagCount = diagCount

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member this.RecordError(code: int, expectedKind: int) =
        if not hasError then
            hasError <- true
            errorTok <- pos
        // Deduplicate consecutive errors at the exact same token so recovery never spams diagnostics
        if diagCount = 0 || diags.[diagCount - 1].StartTok <> pos || diags.[diagCount - 1].Code <> code then
            this.AddDiag(code, pos, pos, expectedKind)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.MarkError() =
        this.RecordError(DiagCode.UnexpectedToken, 0)

    /// Save lightweight rollback checkpoint (for bounded speculative parses like type args `<T>`).
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.Save() : struct (int * int * int * int * bool * int * int) =
        struct (pos, nodeCount, extraCount, pendingGreater, hasError, errorTok, diagCount)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.Restore(struct (p, nc, ec, pg, he, et, dc)) =
        pos <- p
        nodeCount <- nc
        extraCount <- ec
        pendingGreater <- pg
        hasError <- he
        errorTok <- et
        diagCount <- dc

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.CurKind() : byte =
        if pendingGreater > 0 then TokKind.Greater
        else toks.[pos].Kind

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.PeekKind(offset: int) : byte =
        let idx = pos + offset
        if idx < tokCount then toks.[idx].Kind else TokKind.Eof

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.CurFlags() : byte = toks.[pos].Flags

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.HasNewlineBefore() : bool =
        pendingGreater = 0 && (toks.[pos].Flags &&& TokFlags.NewlineBefore) <> 0uy

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.IsAdjLeft() : bool =
        pendingGreater = 0 && (toks.[pos].Flags &&& TokFlags.AdjLeft) <> 0uy

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.IsAdjRight() : bool =
        (toks.[pos].Flags &&& TokFlags.AdjRight) <> 0uy

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.Advance() : int =
        if pendingGreater > 0 then
            pendingGreater <- pendingGreater - 1
            max 0 (pos - 1)
        else
            let p = pos
            if pos + 1 < tokCount then pos <- pos + 1
            p

    /// Synchronizing error recovery: advance until a top-level declaration starter at `<= col`,
    /// or EOF, so subsequent declarations in a file with syntax errors still parse cleanly.
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member this.SyncToNextDecl(declCol: int) =
        pendingGreater <- 0
        let mutable syncing = true
        while syncing && pos + 1 < tokCount do
            let k = toks.[pos].Kind
            if this.HasNewlineBefore() && this.CurCol() <= declCol &&
               (k = TokKind.KwLet || k = TokKind.KwType || k = TokKind.KwOpen ||
                k = TokKind.KwModule || k = TokKind.KwNamespace || k = TokKind.KwException ||
                k = TokKind.KwVal || k = TokKind.LBrackLess) then
                syncing <- false
            else
                pos <- pos + 1

    /// O(1) amortized 0-based column of token `tokIdx`.
    member _.TokCol(tokIdx: int) : int =
        let byteOff = toks.[tokIdx].Start
        let mutable l = cachedLine
        while l + 1 < lineCount && lineStarts.[l + 1] <= byteOff do
            l <- l + 1
        if byteOff < lineStarts.[l] then
            let mutable lo = 0
            let mutable hi = l
            while lo < hi do
                let mid = (lo + hi + 1) >>> 1
                if lineStarts.[mid] <= byteOff then lo <- mid else hi <- mid - 1
            l <- lo
        cachedLine <- l
        byteOff - lineStarts.[l]

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.CurCol() : int = this.TokCol(pos)

    /// Line number (0-based) of token `tokIdx`.
    member _.TokLine(tokIdx: int) : int =
        let byteOff = toks.[tokIdx].Start
        let mutable l = cachedLine
        while l + 1 < lineCount && lineStarts.[l + 1] <= byteOff do
            l <- l + 1
        if byteOff < lineStarts.[l] then
            let mutable lo = 0
            let mutable hi = l
            while lo < hi do
                let mid = (lo + hi + 1) >>> 1
                if lineStarts.[mid] <= byteOff then lo <- mid else hi <- mid - 1
            l <- lo
        cachedLine <- l
        l

    /// Compare token text against a short ASCII byte literal with zero allocations.
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.TokEquals(tokIdx: int, lit: byte[]) : bool =
        let t = toks.[tokIdx]
        t.Length = lit.Length && ReadOnlySpan<byte>(src, t.Start, t.Length).SequenceEqual(ReadOnlySpan<byte>(lit))

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.TokByte(tokIdx: int, i: int) : byte =
        src.[toks.[tokIdx].Start + i]

    /// Emit a single 16-byte Node into the flat arena.
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.Emit(kind: byte, flags: byte, aux: int, tok: int, left: int, right: int) : int =
        let idx = nodeCount
        if idx >= nodes.Length then this.GrowNodes(idx + 1)
        nodes.[idx] <- Node(makeHeader kind flags aux, tok, left, right)
        nodeCount <- idx + 1
        idx

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.EmitLeaf(kind: byte, tok: int) : int =
        this.Emit(kind, 0uy, 0, tok, -1, -1)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.EmitUnary(kind: byte, tok: int, child: int) : int =
        this.Emit(kind, 0uy, 0, tok, child, -1)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.EmitBinary(kind: byte, tok: int, left: int, right: int) : int =
        this.Emit(kind, 0uy, 0, tok, left, right)

    /// Scratch-stack N-ary child builder (supports nested calls without GC allocations!).
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.MarkScratch() : int = scratchCount

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.PushScratch(nodeIdx: int) =
        let idx = scratchCount
        if idx >= scratch.Length then this.GrowScratch(idx + 1)
        scratch.[idx] <- nodeIdx
        scratchCount <- idx + 1

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.DiscardScratch(mark: int) =
        scratchCount <- mark

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.ScratchAt(idx: int) : int = scratch.[idx]

    /// Copy children from scratch[mark..scratchCount) into Extra[] and emit N-ary Node.
    /// Preserves ClefArenaPlan.emit_nary_preserves_wf!
    member this.EmitNary(kind: byte, flags: byte, aux: int, tok: int, mark: int) : int =
        let count = scratchCount - mark
        let start = extraCount
        if count > 0 then
            let need = start + count
            if need > extra.Length then this.GrowExtra(need)
            Array.Copy(scratch, mark, extra, start, count)
            extraCount <- need
        scratchCount <- mark
        let idx = nodeCount
        if idx >= nodes.Length then this.GrowNodes(idx + 1)
        nodes.[idx] <- Node(makeHeader kind flags aux, tok, start, count)
        nodeCount <- idx + 1
        idx

    /// Proved 256-bit SIMD fast-path writer for flat left-associative application chains.
    member this.EmitAppChainSimd(baseNode: int, leafKind: byte, appTok: int, mark: int) : int =
        let count = scratchCount - mark
        if count = 0 then
            baseNode
        else
            let need = nodeCount + 2 * count
            if need > nodes.Length then this.GrowNodes(need)
            let leafHdr = makeHeader leafKind 0uy 0
            let appHdr = makeHeader NodeKind.ExprApp 0uy 0
            let mutable k = 0
            if Vector256.IsHardwareAccelerated && count >= 4 then
                while k + 4 <= count do
                    let cells = System.Runtime.InteropServices.MemoryMarshal.Cast<Node, int>(nodes.AsSpan(baseNode + 2 * k + 1, 8))
                    let t0 = scratch.[mark + k]
                    let t1 = scratch.[mark + k + 1]
                    let t2 = scratch.[mark + k + 2]
                    let t3 = scratch.[mark + k + 3]
                    Vector256.Create(leafHdr, t0, -1, -1, appHdr, appTok, baseNode + 2 * k, baseNode + 2 * k + 1).CopyTo(cells)
                    Vector256.Create(leafHdr, t1, -1, -1, appHdr, appTok, baseNode + 2 * k + 2, baseNode + 2 * k + 3).CopyTo(cells.Slice(8))
                    Vector256.Create(leafHdr, t2, -1, -1, appHdr, appTok, baseNode + 2 * k + 4, baseNode + 2 * k + 5).CopyTo(cells.Slice(16))
                    Vector256.Create(leafHdr, t3, -1, -1, appHdr, appTok, baseNode + 2 * k + 6, baseNode + 2 * k + 7).CopyTo(cells.Slice(24))
                    k <- k + 4
            while k < count do
                GeneratedPlan.writePair nodes baseNode k leafHdr appHdr appTok scratch.[mark + k]
                k <- k + 1
            nodeCount <- baseNode + 1 + 2 * count
            scratchCount <- mark
            nodeCount - 1

    /// Proved 256-bit SIMD fast-path writer for flat left-associative binary operator chains.
    member this.EmitInfixChainSimd(baseNode: int, leafKind: byte, mark: int) : int =
        let pairCount = (scratchCount - mark) >>> 1
        if pairCount = 0 then
            baseNode
        else
            let need = nodeCount + 2 * pairCount
            if need > nodes.Length then this.GrowNodes(need)
            let leafHdr = makeHeader leafKind 0uy 0
            let opHdr = makeHeader NodeKind.ExprInfix 0uy 0
            let mutable k = 0
            if Vector256.IsHardwareAccelerated && pairCount >= 4 then
                while k + 4 <= pairCount do
                    let cells = System.Runtime.InteropServices.MemoryMarshal.Cast<Node, int>(nodes.AsSpan(baseNode + 2 * k + 1, 8))
                    let m = mark + 2 * k
                    Vector256.Create(leafHdr, scratch.[m + 1], -1, -1, opHdr, scratch.[m],     baseNode + 2 * k,     baseNode + 2 * k + 1).CopyTo(cells)
                    Vector256.Create(leafHdr, scratch.[m + 3], -1, -1, opHdr, scratch.[m + 2], baseNode + 2 * k + 2, baseNode + 2 * k + 3).CopyTo(cells.Slice(8))
                    Vector256.Create(leafHdr, scratch.[m + 5], -1, -1, opHdr, scratch.[m + 4], baseNode + 2 * k + 4, baseNode + 2 * k + 5).CopyTo(cells.Slice(16))
                    Vector256.Create(leafHdr, scratch.[m + 7], -1, -1, opHdr, scratch.[m + 6], baseNode + 2 * k + 6, baseNode + 2 * k + 7).CopyTo(cells.Slice(24))
                    k <- k + 4
            while k < pairCount do
                let m = mark + 2 * k
                GeneratedPlan.writePair nodes baseNode k leafHdr opHdr scratch.[m] scratch.[m + 1]
                k <- k + 1
            nodeCount <- baseNode + 1 + 2 * pairCount
            scratchCount <- mark
            nodeCount - 1

    /// Match a closing `>` inside type/measure arguments, splitting `>>` / `>>>` cleanly!
    member _.TryConsumeGreater() : bool =
        if pendingGreater > 0 then
            pendingGreater <- pendingGreater - 1
            true
        else
            let k = toks.[pos].Kind
            if k = TokKind.Greater then
                pos <- pos + 1
                true
            elif k = TokKind.OpCompare then
                let t = toks.[pos]
                if t.Length >= 2 && src.[t.Start] = '>'B && src.[t.Start + 1] = '>'B then
                    let mutable allGt = true
                    for i = 0 to t.Length - 1 do
                        if src.[t.Start + i] <> '>'B then allGt <- false
                    if allGt then
                        pendingGreater <- t.Length - 1
                        pos <- pos + 1
                        true
                    else false
                else false
            else false

    member _.Build(root: int) : ParseArena =
        ParseArena(src, toks, tokCount, lineStarts, lineCount, nodes, nodeCount, extra, extraCount, root, not hasError, errorTok, diags, diagCount)

/// Reusable flat-buffer workspace for multi-file builds / streaming / LSP.
/// After warming up to the largest file size, subsequent parses allocate 0 bytes on the managed heap!
[<Sealed>]
type ArenaWorkspace(?initialTokens: int, ?initialLines: int) =
    let tokCap = defaultArg initialTokens 256
    let lineCap = defaultArg initialLines 64
    let mutable tokens = GC.AllocateUninitializedArray<Tok> tokCap
    let mutable lineStarts = GC.AllocateUninitializedArray<int> lineCap
    let state =
        ParserState(
            GC.AllocateUninitializedArray<Node>(tokCap + 8),
            GC.AllocateUninitializedArray<int>(tokCap / 2 + 8),
            GC.AllocateUninitializedArray<int> 128,
            false)

    /// Lex and reset internal ParserState in place without allocating backing buffers.
    member _.Prepare(src: byte[]) : ParserState =
        let lex = Utf8Lexer.tokenizeCore src tokens lineStarts
        tokens <- lex.Tokens
        lineStarts <- lex.LineStarts
        state.Reset(src, lex)
        state
