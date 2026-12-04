module ClefArena.ParallelParser

open System
open System.Collections.Concurrent
open System.Threading.Tasks
open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds
open ClefArena.ArenaBuilder
open ClefArena.ClefParser
open ClefArena.IncrementalArena
open ClefArena.SimdStage1

/// Lock-free reusable pool of ArenaWorkspaces so repeated parallel batch parses allocate 0 workspaces.
[<Sealed>]
type ParallelWorkspacePool() =
    let bag = ConcurrentBag<ArenaWorkspace>()
    member _.Rent() : ArenaWorkspace =
        match bag.TryTake() with
        | true, ws -> ws
        | false, _ -> ArenaWorkspace()
    member _.Return(ws: ArenaWorkspace) =
        bag.Add(ws)

let private sharedPool = ParallelWorkspacePool()

/// Multi-file parallel batch parser with pooled per-worker ArenaWorkspace (zero cross-thread contention)
/// and longest-file-first dispatch to eliminate straggler tail latency.
/// Invokes `onFile i arena` on the worker thread while the worker workspace owns the arena buffers.
let parseBatchParallelPooled (files: byte[][]) (maxDegree: int) (onFile: int -> ParseArena -> unit) : unit =
    let n = files.Length
    if n = 0 then ()
    else
        // Order indices largest-first when batch has enough files to benefit from straggler elimination
        let order = Array.init n id
        if n >= 8 then
            Array.Sort(order, Comparison<int>(fun a b -> files.[b].Length.CompareTo(files.[a].Length)))
        let opts = ParallelOptions(MaxDegreeOfParallelism = if maxDegree > 0 then maxDegree else Environment.ProcessorCount)
        let mutable nextIdx = -1
        let workers = min opts.MaxDegreeOfParallelism n
        Parallel.For(
            0,
            workers,
            opts,
            Action<int>(fun _ ->
                let ws = sharedPool.Rent()
                try
                    let mutable slot = System.Threading.Interlocked.Increment(&nextIdx)
                    while slot < n do
                        let fileIdx = order.[slot]
                        let a = parseImplementationFileWith ws files.[fileIdx]
                        onFile fileIdx a
                        slot <- System.Threading.Interlocked.Increment(&nextIdx)
                finally
                    sharedPool.Return(ws))
        ) |> ignore

/// Multi-file parallel batch parser producing owned ParseArena[] (safe for downstream concurrent PHG/analysis).
let parseBatchParallelFresh (files: byte[][]) (maxDegree: int) : ParseArena[] =
    let results = Array.zeroCreate<ParseArena> files.Length
    let opts = ParallelOptions(MaxDegreeOfParallelism = if maxDegree > 0 then maxDegree else Environment.ProcessorCount)
    Parallel.For(
        0,
        files.Length,
        opts,
        Action<int>(fun i -> results.[i] <- parseImplementationFile files.[i])
    ) |> ignore
    results

/// Intra-file declaration-island parallel parser using AVX2 SimdStage1 split points +
/// Rocq-proved constant-offset sub-arena relocation (`PhgInvariants.splice_relocation_exact`).
/// Falls back seamlessly to sequential `parseImplementationFile` below `minParallelBytes` or on hazards.
/// Output ParseArena is 100% bit-for-bit identical to sequential `parseImplementationFile`.
let parseLargeFileParallel (src: byte[]) (minParallelBytes: int) (maxChunks: int) : ParseArena =
    let threshold = if minParallelBytes > 0 then minParallelBytes else 24576
    if src.Length < threshold then
        parseImplementationFile src
    else
        let idx = scanStructuralIndex src
        if idx.HasHashDirective || not idx.CleanEof || idx.SafeDeclCount < 4 then
            parseImplementationFile src
        else
            // Parse the header prefix [0 .. firstDeclByte) sequentially to extract module/namespace header
            let firstSplit = idx.SafeDeclStarts.[0]
            let headerLex = Utf8Lexer.tokenizeSlice src 0 firstSplit
            let headerSt = ParserState.CreateFresh(src, headerLex)

            // Verify clean single-module header ending right at firstSplit
            let mutable headerOk = not headerLex.HasError
            let mutable modKind = NodeKind.Module
            let mutable modFlags = 2uy
            let mutable modTok = 0
            let mutable modName = -1
            let mutable modAttrs = -1

            if headerOk then
                // Check if header contains only optional attrs + `module A.B` or `namespace A.B`
                if headerSt.CurKind() = TokKind.LBrackLess then
                    // Header has file/module attributes — let sequential parser handle cleanly
                    headerOk <- false
                elif headerSt.CurKind() = TokKind.KwNamespace then
                    modTok <- headerSt.Advance()
                    let isRec = if headerSt.CurKind() = TokKind.KwRec then headerSt.Advance() |> ignore; 1uy else 0uy
                    let isGlobal = if headerSt.CurKind() = TokKind.KwGlobal then headerSt.Advance() |> ignore; true else false
                    modName <-
                        if isGlobal then headerSt.EmitLeaf(NodeKind.ExprIdent, modTok)
                        else
                            let m = headerSt.MarkScratch()
                            headerSt.PushScratch(headerSt.Advance())
                            while headerSt.CurKind() = TokKind.Dot do
                                headerSt.Advance() |> ignore
                                if headerSt.CurKind() <> TokKind.Eof then headerSt.PushScratch(headerSt.Advance())
                            headerSt.EmitNary(NodeKind.ExprLongIdent, 0uy, 0, modTok, m)
                    modKind <- NodeKind.Namespace
                    modFlags <- isRec ||| (if isGlobal then 2uy else 0uy)
                    if headerSt.CurKind() <> TokKind.Eof then headerOk <- false
                elif headerSt.CurKind() = TokKind.KwModule then
                    modTok <- headerSt.Advance()
                    let isRec = if headerSt.CurKind() = TokKind.KwRec then headerSt.Advance() |> ignore; 1uy else 0uy
                    let acc =
                        match headerSt.CurKind() with
                        | TokKind.KwPrivate -> headerSt.Advance() |> ignore; 1uy
                        | TokKind.KwInternal -> headerSt.Advance() |> ignore; 2uy
                        | TokKind.KwPublic -> headerSt.Advance() |> ignore; 3uy
                        | _ -> 0uy
                    let m = headerSt.MarkScratch()
                    if headerSt.CurKind() = TokKind.Ident then headerSt.PushScratch(headerSt.Advance()) else headerOk <- false
                    while headerOk && headerSt.CurKind() = TokKind.Dot do
                        headerSt.Advance() |> ignore
                        if headerSt.CurKind() = TokKind.Ident then headerSt.PushScratch(headerSt.Advance()) else headerOk <- false
                    if headerOk && headerSt.CurKind() = TokKind.Eof then
                        modName <- headerSt.EmitNary(NodeKind.ExprLongIdent, acc, 0, modTok, m)
                        modKind <- NodeKind.Module
                        modFlags <- isRec
                    else
                        headerOk <- false
                elif headerSt.CurKind() = TokKind.Eof then
                    // Anonymous module with only comments/whitespace before firstSplit
                    modKind <- NodeKind.Module
                    modFlags <- 2uy
                    modTok <- 0
                    modName <- -1
                else
                    headerOk <- false

            if not headerOk then
                parseImplementationFile src
            else
                let headerArena = headerSt.Build(-1)
                let numChunks =
                    let target = min (if maxChunks > 0 then maxChunks else Environment.ProcessorCount) (idx.SafeDeclCount / 2)
                    max 2 target

                // Choose balanced byte-aligned split points from idx.SafeDeclStarts
                let chunkBounds = Array.zeroCreate<int> (numChunks + 1)
                chunkBounds.[0] <- firstSplit
                chunkBounds.[numChunks] <- src.Length
                let bodyLen = src.Length - firstSplit
                let mutable dIdx = 0
                for c = 1 to numChunks - 1 do
                    let targetByte = firstSplit + (bodyLen * c) / numChunks
                    while dIdx + 1 < idx.SafeDeclCount && idx.SafeDeclStarts.[dIdx] < targetByte do
                        dIdx <- dIdx + 1
                    chunkBounds.[c] <- idx.SafeDeclStarts.[dIdx]

                // Deduplicate any empty chunks
                let activeBounds = ResizeArray<int>(numChunks + 1)
                activeBounds.Add(chunkBounds.[0])
                for c = 1 to numChunks do
                    if chunkBounds.[c] > activeBounds.[activeBounds.Count - 1] then
                        activeBounds.Add(chunkBounds.[c])
                let actualChunks = activeBounds.Count - 1
                if actualChunks < 2 then
                    parseImplementationFile src
                else
                    // Parse all declaration chunks in parallel!
                    let chunkArenas = Array.zeroCreate<ParseArena> actualChunks
                    let chunkSpans = Array.zeroCreate<ParsedDeclSpan[]> actualChunks
                    let chunkHazards = Array.zeroCreate<bool> actualChunks
                    Parallel.For(
                        0,
                        actualChunks,
                        Action<int>(fun c ->
                            let a, sp, haz = parseDeclSliceCore src activeBounds.[c] activeBounds.[c + 1] None
                            chunkArenas.[c] <- a
                            chunkSpans.[c] <- sp
                            chunkHazards.[c] <- haz || not a.Ok)
                    ) |> ignore

                    let mutable anyHazard = false
                    for c = 0 to actualChunks - 1 do
                        if chunkHazards.[c] then anyHazard <- true
                    if anyHazard then
                        parseImplementationFile src
                    else
                        // Compute exact prefix sums for merged Tokens, LineStarts, Nodes, Extra, and DeclRoots
                        let headerTokCount = headerArena.TokenCount - 1 // exclude header sentinel Eof
                        let mutable headerLineCount = headerArena.LineCount
                        if headerLineCount > 0 && headerArena.LineStarts.[headerLineCount - 1] = activeBounds.[0] then
                            headerLineCount <- headerLineCount - 1

                        let tokOffs = Array.zeroCreate<int> actualChunks
                        let lineOffs = Array.zeroCreate<int> actualChunks
                        let lineCounts = Array.zeroCreate<int> actualChunks
                        let nodeOffs = Array.zeroCreate<int> actualChunks
                        let extraOffs = Array.zeroCreate<int> actualChunks

                        let mutable curTok = headerTokCount
                        let mutable curLine = headerLineCount
                        let mutable curNode = headerArena.NodeCount
                        let mutable curExtra = headerArena.ExtraCount
                        let mutable totalDecls = 0

                        for c = 0 to actualChunks - 1 do
                            let ca = chunkArenas.[c]
                            tokOffs.[c] <- curTok
                            lineOffs.[c] <- curLine
                            nodeOffs.[c] <- curNode
                            extraOffs.[c] <- curExtra
                            curTok <- curTok + (ca.TokenCount - 1) // exclude chunk sentinel Eof
                            let mutable lc = ca.LineCount
                            if c + 1 < actualChunks && lc > 0 && ca.LineStarts.[lc - 1] = activeBounds.[c + 1] then
                                lc <- lc - 1
                            lineCounts.[c] <- lc
                            curLine <- curLine + lc
                            curNode <- curNode + ca.NodeCount
                            curExtra <- curExtra + ca.ExtraCount
                            totalDecls <- totalDecls + chunkSpans.[c].Length

                        let finalTokCount = curTok + 1 // + final Eof
                        let finalLineCount = curLine
                        let modExtraCount = 2 + totalDecls
                        let finalExtraCount = curExtra + modExtraCount + 1
                        let finalNodeCount = curNode + 2 // + Module + File

                        let mergedTokens = GC.AllocateUninitializedArray<Tok> finalTokCount
                        let mergedLines = GC.AllocateUninitializedArray<int> finalLineCount
                        let mergedNodes = GC.AllocateUninitializedArray<Node> finalNodeCount
                        let mergedExtra = GC.AllocateUninitializedArray<int> finalExtraCount

                        // Copy header verbatim
                        if headerTokCount > 0 then Array.Copy(headerArena.Tokens, 0, mergedTokens, 0, headerTokCount)
                        if headerLineCount > 0 then Array.Copy(headerArena.LineStarts, 0, mergedLines, 0, headerLineCount)
                        if headerArena.NodeCount > 0 then Array.Copy(headerArena.Nodes, 0, mergedNodes, 0, headerArena.NodeCount)
                        if headerArena.ExtraCount > 0 then Array.Copy(headerArena.Extra, 0, mergedExtra, 0, headerArena.ExtraCount)

                        // Relocate all chunks in parallel into their disjoint target slices!
                        Parallel.For(
                            0,
                            actualChunks,
                            Action<int>(fun c ->
                                let ca = chunkArenas.[c]
                                let tc = ca.TokenCount - 1
                                if tc > 0 then Array.Copy(ca.Tokens, 0, mergedTokens, tokOffs.[c], tc)
                                if lineCounts.[c] > 0 then Array.Copy(ca.LineStarts, 0, mergedLines, lineOffs.[c], lineCounts.[c])
                                relocateSubArena
                                    ca.Nodes 0 mergedNodes nodeOffs.[c] ca.NodeCount
                                    ca.Extra 0 mergedExtra extraOffs.[c] ca.ExtraCount
                                    nodeOffs.[c] extraOffs.[c] tokOffs.[c])
                        ) |> ignore

                        // Append final Eof sentinel matching sequential lexer
                        let lastChunk = chunkArenas.[actualChunks - 1]
                        mergedTokens.[finalTokCount - 1] <- lastChunk.Tokens.[lastChunk.TokenCount - 1]

                        // Emit Module/Namespace and File root nodes
                        let modExtraStart = curExtra
                        mergedExtra.[modExtraStart] <- modName
                        mergedExtra.[modExtraStart + 1] <- modAttrs
                        let mutable dOut = 0
                        for c = 0 to actualChunks - 1 do
                            let sp = chunkSpans.[c]
                            let nOff = nodeOffs.[c]
                            for j = 0 to sp.Length - 1 do
                                mergedExtra.[modExtraStart + 2 + dOut] <- sp.[j].RootNode + nOff
                                dOut <- dOut + 1

                        let modNodeIdx = finalNodeCount - 2
                        let fileNodeIdx = finalNodeCount - 1
                        mergedNodes.[modNodeIdx] <- Node(makeHeader modKind modFlags 0, modTok, modExtraStart, modExtraCount)
                        let fileExtraStart = modExtraStart + modExtraCount
                        mergedExtra.[fileExtraStart] <- modNodeIdx
                        mergedNodes.[fileNodeIdx] <- Node(makeHeader NodeKind.File 0uy 0, 0, fileExtraStart, 1)

                        ParseArena(
                            src,
                            mergedTokens,
                            finalTokCount,
                            mergedLines,
                            finalLineCount,
                            mergedNodes,
                            finalNodeCount,
                            mergedExtra,
                            finalExtraCount,
                            fileNodeIdx,
                            true,
                            -1,
                            Array.empty,
                            0
                        )
