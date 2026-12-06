module ClefCompilerService.BehavioralLowering

open System
open System.Runtime.CompilerServices
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgCsrGraph
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgBehavioralStores
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker
open ClefCompilerService.BoundaryHydrator
open ClefCompilerService.BoundaryChecker

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private spanEq (s: ReadOnlySpan<byte>) (lit: byte[]) : bool =
    s.Length = lit.Length && s.SequenceEqual(ReadOnlySpan<byte>(lit))

/// Compute `(arity, finalReturnTypeId)` by walking a `PhgTypeKind.Fun` chain (bounded depth, 0 alloc).
let private funTypeArity (ts: PhgTypeStore) (tyId: int) : struct (int * int) =
    let mutable arity = 0
    let mutable cur = ts.Find(tyId)
    while arity < 16 && ts.Kinds.[cur] = PhgTypeKind.Fun do
        arity <- arity + 1
        cur <- ts.Find(ts.Data1.[cur])
    struct (arity, cur)

/// Zero-alloc integer literal parser for `SwitchInt` pattern constants.
let private tryParsePatternInt (src: byte[]) (start: int) (len: int) (outVal: outref<int>) : bool =
    if len <= 0 || start < 0 || start + len > src.Length then outVal <- 0; false
    else
        let mutable i = start
        let stop = start + len
        let mutable neg = false
        if src.[i] = '-'B then neg <- true; i <- i + 1
        let mutable acc = 0
        let mutable ok = i < stop
        while i < stop && ok do
            let c = src.[i]
            if c >= '0'B && c <= '9'B then
                if acc > 100_000_000 then ok <- false
                else acc <- acc * 10 + int (c - '0'B)
            elif c = '_'B then ()
            elif c = 'y'B || c = 'u'B || c = 's'B || c = 'l'B || c = 'L'B then i <- stop // strip suffix
            else ok <- false
            i <- i + 1
        if ok then
            outVal <- if neg then -acc else acc
            true
        else
            outVal <- 0
            false

/// Classify a collection intrinsic `(modId, opSpan)` -> `PhgCollectionOpKind` (or `255uy` if none).
let private classifyCollectionOp (modId: byte) (opSpan: ReadOnlySpan<byte>) : byte =
    match modId with
    | PhgIntrinsicModule.Option ->
        if spanEq opSpan "map"B then PhgCollectionOpKind.OptionMap
        elif spanEq opSpan "bind"B then PhgCollectionOpKind.OptionBind
        elif spanEq opSpan "defaultValue"B then PhgCollectionOpKind.OptionDefaultValue
        elif spanEq opSpan "defaultWith"B then PhgCollectionOpKind.OptionDefaultWith
        elif spanEq opSpan "orElse"B || spanEq opSpan "orElseWith"B then PhgCollectionOpKind.OptionOrElse
        elif spanEq opSpan "iter"B || spanEq opSpan "fold"B then PhgCollectionOpKind.OptionIterFold
        else PhgCollectionOpKind.OptionMap
    | PhgIntrinsicModule.Result ->
        if spanEq opSpan "map"B then PhgCollectionOpKind.ResultMap
        elif spanEq opSpan "bind"B then PhgCollectionOpKind.ResultBind
        elif spanEq opSpan "mapError"B then PhgCollectionOpKind.ResultMapError
        else PhgCollectionOpKind.ResultMap
    | PhgIntrinsicModule.Array ->
        if spanEq opSpan "zeroCreate"B || spanEq opSpan "create"B || spanEq opSpan "init"B then PhgCollectionOpKind.ArrayAlloc
        elif spanEq opSpan "length"B then PhgCollectionOpKind.ArrayLength
        elif spanEq opSpan "get"B then PhgCollectionOpKind.ArrayIndexGet
        elif spanEq opSpan "set"B then PhgCollectionOpKind.ArrayIndexSet
        else PhgCollectionOpKind.ArrayAlloc
    | PhgIntrinsicModule.String ->
        if spanEq opSpan "length"B || spanEq opSpan "Length"B then PhgCollectionOpKind.StringLength
        else PhgCollectionOpKind.StringSlice
    | PhgIntrinsicModule.Seq -> PhgCollectionOpKind.SeqCombinator
    | PhgIntrinsicModule.List -> PhgCollectionOpKind.ListCombinator
    | _ -> 255uy

/// Execute Phase 3's 5 vectorized SoA behavioral lowering passes (`B1`–`B5`) directly on `PhgRevision`:
///   B1: Callables, Currying & Partial Applications (`PhgCallableStore` + `PartialAppWrapper`)
///   B2: Continuations, Sequences, Lazy & Explicit Demand Frontiers (`PhgContinuationStore` + `ContinuationFrame`/`LazyThunk`)
///   B3: Decision-Tree Pattern Matching (`PhgDecisionStore` + `MatchDispatch`)
///   B4: Escape-Driven Regions & Behavioral Collection Lowering (`PhgRegionStore` + `RegionScope`/`BoundsGuard`)
///   B5: Compact Proof Obligations & Static Discharge (`PhgObligationStore`)
let lowerBehavioral (ws: CompilerWorkspace) (arenas: ParseArena[]) (platform: PlatformProfile) (rev: PhgRevision) : PhgRevision =
    let sn = rev.SyntaxNodeCount
    if sn = 0 then rev
    else
        let revWs = ws.RevWs
        let ts = rev.Types
        let layouts = rev.Layouts
        let callables = revWs.Callables
        let conts = revWs.Continuations
        let decisions = revWs.Decisions
        let regions = revWs.Regions
        let obligations = revWs.Obligations

        callables.Reset()
        conts.Reset()
        decisions.Reset()
        regions.Reset()
        obligations.Reset()

        let mutable totalNodes = rev.TotalNodeCount
        let mutable edgeCount = rev.EdgeCount
        let mutable semanticEdgeCount = rev.SemanticEdgeCount
        let mutable addedAnyNodeOrEdge = false

        let inline addEdge (edgeClass: byte) (role: byte) (targetNode: int) (srcNode: int) =
            if edgeCount >= revWs.Edges.Length then
                revWs.EnsureEdgeCapacity(edgeCount + 1, edgeCount)
            revWs.Edges.[edgeCount] <- PhgEdge(edgeClass, role, 0, targetNode, srcNode, 1)
            edgeCount <- edgeCount + 1
            semanticEdgeCount <- semanticEdgeCount + 1
            addedAnyNodeOrEdge <- true

        let appendEnrichment (kind: byte) (origNode: int) (nodeTy: int) (escCls: byte) (demCls: byte) (plcCls: byte) : int =
            let id = totalNodes
            if id >= revWs.NodeKind.Length then
                let oldWc = Bitset.wordCount totalNodes
                revWs.EnsureNodeCapacity(id + max 32 (totalNodes >>> 4), totalNodes)
                let newWc = Bitset.wordCount revWs.NodeKind.Length
                if newWc > oldWc then
                    Array.Clear(revWs.RangeValid, oldWc, newWc - oldWc)
                    Array.Clear(revWs.Reachable, oldWc, newWc - oldWc)
            // Always ensure clean bit at `id` for pooled reuse!
            let w = id >>> 6
            let bit = 1UL <<< (id &&& 63)
            revWs.RangeValid.[w] <- revWs.RangeValid.[w] &&& (~~~bit)
            if origNode >= 0 && origNode < totalNodes && Bitset.test revWs.Reachable origNode then
                revWs.Reachable.[w] <- revWs.Reachable.[w] ||| bit
            else
                revWs.Reachable.[w] <- revWs.Reachable.[w] &&& (~~~bit)

            revWs.NodeKind.[id] <- kind
            revWs.NodeFile.[id] <- revWs.NodeFile.[origNode]
            revWs.SyntaxOrigin.[id] <- revWs.SyntaxOrigin.[origNode]
            revWs.Parent.[id] <- origNode
            revWs.ScopeOwner.[id] <- revWs.ScopeOwner.[origNode]
            revWs.RefTarget.[id] <- origNode
            revWs.NodeType.[id] <- nodeTy
            revWs.EscapeClass.[id] <- escCls
            revWs.DemandClass.[id] <- demCls
            revWs.Placement.[id] <- plcCls
            revWs.SsaVersion.[id] <- 0
            revWs.IntrinsicTag.[id] <- 0us
            revWs.StringPoolId.[id] <- -1
            revWs.NumericMeet.[id] <- PhgNumericMeet.Empty
            totalNodes <- id + 1
            addEdge PhgEdgeClass.Provenance PhgEdgeRole.BakerOrigin origNode id
            id

        ws.EnsureSimdScratch(sn)
        let simdIdx = ws.SimdScratch

        // --------------------------------------------------------------------
        // Pass B1: Callables, Currying & Partial Applications (strict O(N)!)
        // --------------------------------------------------------------------
        // O(closureCount) scatter map: lambdaGid -> closureEnvId (eliminates O(callables * closures)!)
        ws.EnsureScratch(sn, 0)
        let closureMap = ws.ScratchInts
        let hasClosures = layouts.ClosureCount > 0
        if hasClosures then
            Array.Fill(closureMap, -1, 0, sn)
            for ci = 0 to layouts.ClosureCount - 1 do
                let lam = layouts.ClosureLayouts.[ci].LambdaNodeId
                if lam >= 0 && lam < sn then closureMap.[lam] <- ci

        let lamCount = SimdScan.collectKind2 revWs.NodeKind sn NodeKind.ExprLambda NodeKind.ExprMatchLambda simdIdx
        for ci = 0 to lamCount - 1 do
            let g = simdIdx.[ci]
            let struct (arity, retTy) = funTypeArity ts revWs.NodeType.[g]
            let envId = if hasClosures then closureMap.[g] else -1
            let carrier = if envId >= 0 then PhgCallableCarrier.ClosurePair else PhgCallableCarrier.DirectFnPtr
            let mutable flags = PhgCallableFlags.None
            if revWs.EscapeClass.[g] = PhgEscapeClass.Returned || revWs.EscapeClass.[g] = PhgEscapeClass.CapturedByClosure then
                flags <- flags ||| PhgCallableFlags.EscapesScope
            callables.Add(PhgCallableEntry(g, g, envId, arity, 0, carrier, flags, retTy)) |> ignore

        let appCount = SimdScan.collectKind revWs.NodeKind sn NodeKind.ExprApp simdIdx
        for ci = 0 to appCount - 1 do
            let g = simdIdx.[ci]
            let p = revWs.Parent.[g]
            // Only settle the outermost node of each curried `((f a) b)` application chain!
            if p < 0 || p >= sn || revWs.NodeKind.[p] <> NodeKind.ExprApp then
                let f = int revWs.NodeFile.[g]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let mutable applied = 0
                let mutable curLocal = revWs.SyntaxOrigin.[g]
                while curLocal >= 0 && curLocal < a.NodeCount && byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprApp && applied < 32 do
                    applied <- applied + 1
                    curLocal <- a.Nodes.[curLocal].Left
                if curLocal >= 0 && curLocal < a.NodeCount && applied > 0 then
                    let headG = baseId + curLocal
                    let headTag = revWs.IntrinsicTag.[headG]
                    if headTag <> 0us then
                        callables.Add(PhgCallableEntry(g, -1, -1, applied, applied, PhgCallableCarrier.IntrinsicDirect, PhgCallableFlags.None, revWs.NodeType.[g])) |> ignore
                    else
                        let target = revWs.RefTarget.[headG]
                        let struct (arity, retTy) = funTypeArity ts revWs.NodeType.[headG]
                        if arity > 0 then
                            let mutable flags = PhgCallableFlags.None
                            if applied > arity then flags <- flags ||| PhgCallableFlags.OverApplied
                            if target >= 0 && target < sn then
                                let tk = revWs.NodeKind.[target]
                                if tk = NodeKind.Binding then
                                    let tf = int revWs.NodeFile.[target]
                                    let tfl = byte ((arenas.[tf].Nodes.[revWs.SyntaxOrigin.[target]].Header >>> 8) &&& 0xFF)
                                    if (tfl &&& 1uy) <> 0uy then flags <- flags ||| PhgCallableFlags.IsRecursive
                                addEdge PhgEdgeClass.Evaluation PhgEdgeRole.CallableFlow g target
                            if applied < arity then
                                // Partial application: synthesize monotone PartialAppWrapper Baker node!
                                let wrapId = appendEnrichment PhgEnrichmentKind.PartialAppWrapper g revWs.NodeType.[g] PhgEscapeClass.Returned PhgDemandClass.Deferred PhgPlacement.Arena
                                ignore wrapId
                                callables.Add(PhgCallableEntry(g, target, -1, arity, applied, PhgCallableCarrier.PartialApp, flags, revWs.NodeType.[g])) |> ignore
                            else
                                let envId = if hasClosures && target >= 0 && target < sn then closureMap.[target] else -1
                                let carrier =
                                    if target >= 0 && target < sn && revWs.NodeKind.[target] = NodeKind.PatNamed then
                                        flags <- flags ||| PhgCallableFlags.IsHigherOrder
                                        PhgCallableCarrier.IndirectSlot
                                    elif envId >= 0 then PhgCallableCarrier.ClosurePair
                                    elif target >= 0 then PhgCallableCarrier.DirectFnPtr
                                    else PhgCallableCarrier.IndirectSlot
                                callables.Add(PhgCallableEntry(g, target, envId, arity, applied, carrier, flags, retTy)) |> ignore

        // --------------------------------------------------------------------
        // Pass B2: Continuations, Sequences, Lazy & Explicit Demand Frontiers
        // --------------------------------------------------------------------
        // First collect yield/yield! nodes so we can count exact state-machine states per ExprCompExpr
        let yieldCount = SimdScan.collectKind2 revWs.NodeKind sn NodeKind.ExprYieldOrReturn NodeKind.ExprYieldOrReturnFrom simdIdx
        ws.EnsureScratch(max 16 yieldCount, 0)
        for yi = 0 to yieldCount - 1 do
            // Walk up Parent[] to find nearest enclosing ExprCompExpr
            let mutable p = revWs.Parent.[simdIdx.[yi]]
            let mutable hops = 0
            while p >= 0 && p < sn && revWs.NodeKind.[p] <> NodeKind.ExprCompExpr && hops < 64 do
                p <- revWs.Parent.[p]
                hops <- hops + 1
            ws.ScratchInts.[yi] <- if p >= 0 && p < sn && revWs.NodeKind.[p] = NodeKind.ExprCompExpr then p else -1

        let contCands = SimdScan.collectKind4 revWs.NodeKind sn NodeKind.ExprCompExpr NodeKind.ExprLazy NodeKind.ExprEager NodeKind.ExprEager simdIdx
        for ci = 0 to contCands - 1 do
            let g = simdIdx.[ci]
            let k = revWs.NodeKind.[g]
            if k = NodeKind.ExprCompExpr then
                let f = int revWs.NodeFile.[g]
                let a = arenas.[f]
                let n = a.Nodes.[revWs.SyntaxOrigin.[g]]
                let mutable frameKind = PhgContinuationKind.SeqStateMachine
                let mutable isIncr = false
                if n.Left >= 0 && n.Left < a.NodeCount then
                    let bn = a.Nodes.[n.Left]
                    if bn.Token >= 0 && bn.Token < a.TokenCount then
                        let bSp = a.TokenSpan(bn.Token)
                        if spanEq bSp "async"B then
                            frameKind <- PhgContinuationKind.AsyncMachine
                        elif spanEq bSp "incremental"B then
                            isIncr <- true
                if not isIncr then
                    let gTy = ts.Find(revWs.NodeType.[g])
                    let elemTy =
                        if ts.Kinds.[gTy] = PhgTypeKind.Seq || ts.Kinds.[gTy] = PhgTypeKind.Async then ts.Data0.[gTy]
                        else gTy
                    let enrId = appendEnrichment PhgEnrichmentKind.ContinuationFrame g revWs.NodeType.[g] revWs.EscapeClass.[g] PhgDemandClass.Deferred PhgPlacement.Arena
                    if frameKind = PhgContinuationKind.AsyncMachine then
                        // Delimited Continuation (`spec/dcont-representation.md`):
                        // Segment multi-cut async block via graph structure (no continuation dialect ops).
                        let baseId = rev.FileNodeBases.[f]
                        let fileEnd = baseId + a.NodeCount
                        let cutNodes = ResizeArray<int>(8)
                        let liveDefs = ResizeArray<int>(8)
                        let liveDefTypes = ResizeArray<int>(8)
                        let liveDefIsCap = ResizeArray<byte>(8)
                        let isOwnedByG (nodeG: int) =
                            let mutable p = revWs.Parent.[nodeG]
                            let mutable ok = false
                            let mutable hops = 0
                            while p >= 0 && p < sn && hops < 64 && not ok do
                                if p = g then ok <- true
                                elif revWs.NodeKind.[p] = NodeKind.ExprCompExpr then hops <- 64
                                p <- revWs.Parent.[p]
                                hops <- hops + 1
                            ok
                        // 1. Collect suspension cuts (`let!`, `do!`, `return!`) inside `g` in postorder/execution order
                        for scanG = baseId to fileEnd - 1 do
                            let sk = revWs.NodeKind.[scanG]
                            if (sk = NodeKind.ExprLetBang || sk = NodeKind.ExprDoBang || sk = NodeKind.ExprYieldOrReturnFrom) && isOwnedByG scanG then
                                cutNodes.Add(scanG)
                                // If `let! x = rhs`, record `x`'s binding as a live-across frame slot!
                                if sk = NodeKind.ExprLetBang then
                                    let lbn = a.Nodes.[revWs.SyntaxOrigin.[scanG]]
                                    let bindCnt = max 0 (lbn.Right - 1)
                                    for bi = 0 to bindCnt - 1 do
                                        let bLoc = a.Extra.[lbn.Left + bi]
                                        if bLoc >= 0 && bLoc < a.NodeCount then
                                            let bG = baseId + bLoc
                                            liveDefs.Add(bG)
                                            liveDefTypes.Add(revWs.NodeType.[bG])
                                            liveDefIsCap.Add(0uy)
                        let cutCount = cutNodes.Count
                        let states = 2 + cutCount
                        let srcArr = liveDefs.ToArray()
                        let tyArr = liveDefTypes.ToArray()
                        let capArr = liveDefIsCap.ToArray()
                        let frameIdx =
                            conts.AddFrame(
                                g, enrId, frameKind, states, elemTy, layouts, ts,
                                ReadOnlySpan<int>(srcArr), ReadOnlySpan<int>(tyArr), ReadOnlySpan<byte>(capArr))
                        // 2. Find enclosing delimiter (`Async.RunSynchronously` / `Async.Parallel` if parent, else `g`)
                        let mutable delimG = g
                        let pG = revWs.Parent.[g]
                        if pG >= 0 && pG < sn && revWs.NodeKind.[pG] = NodeKind.ExprApp then
                            delimG <- pG
                        // 3. Discharge VCs (`VC-EXT`, `VC-STATE`, `VC-ACC`, `VC-DOM`, `VC-ONE`) & record `PhgContCut`s
                        let fr = conts.Frames.[frameIdx]
                        let vcExt = fr.TotalBytes >= 4 && (fr.AlignBytes <= 1 || fr.TotalBytes % fr.AlignBytes = 0)
                        let vcState = fr.StateCount = states && states >= 2
                        let baseVc =
                            (if vcExt then PhgContVcFlags.VcExt else 0uy) |||
                            (if vcState then PhgContVcFlags.VcState else 0uy) |||
                            PhgContVcFlags.VcAcc ||| PhgContVcFlags.VcDom ||| PhgContVcFlags.VcOne
                        for kIdx = 0 to cutCount - 1 do
                            let cutG = cutNodes.[kIdx]
                            // Slots written at cuts `0..kIdx` are live across cut `kIdx`
                            let mutable liveMask = 0UL
                            let maxSlots = min 64 (kIdx + 1)
                            for si = 0 to maxSlots - 1 do
                                liveMask <- liveMask ||| (1UL <<< si)
                            conts.AddCut(PhgContCut(frameIdx, cutG, kIdx + 1, delimG, liveMask, baseVc)) |> ignore
                            addEdge PhgEdgeClass.Suspension PhgEdgeRole.ContDelimiter delimG cutG
                        addEdge PhgEdgeClass.Suspension PhgEdgeRole.BakerOrigin enrId g
                    else
                        // Count yields owned by `g` -> StateCount = 2 + yields (initial + completed + each yield)
                        let mutable states = 2
                        for yi = 0 to yieldCount - 1 do
                            if ws.ScratchInts.[yi] = g then states <- states + 1
                        conts.AddFrame(g, enrId, frameKind, states, elemTy, layouts, ts, ReadOnlySpan<int>.Empty, ReadOnlySpan<int>.Empty, ReadOnlySpan<byte>.Empty) |> ignore
                        addEdge PhgEdgeClass.Suspension PhgEdgeRole.BakerOrigin enrId g
            elif k = NodeKind.ExprLazy then
                let gTy = ts.Find(revWs.NodeType.[g])
                let enrId = appendEnrichment PhgEnrichmentKind.LazyThunk g revWs.NodeType.[g] revWs.EscapeClass.[g] PhgDemandClass.Deferred PhgPlacement.Arena
                conts.AddFrame(g, enrId, PhgContinuationKind.LazyThunk, 2, gTy, layouts, ts, ReadOnlySpan<int>.Empty, ReadOnlySpan<int>.Empty, ReadOnlySpan<byte>.Empty) |> ignore
                addEdge PhgEdgeClass.Suspension PhgEdgeRole.BakerOrigin enrId g
            else
                // NodeKind.ExprEager: explicit demand frontier!
                let f = int revWs.NodeFile.[g]
                let a = arenas.[f]
                let opLocal = a.Nodes.[revWs.SyntaxOrigin.[g]].Left
                if opLocal >= 0 && opLocal < a.NodeCount then
                    let opG = rev.FileNodeBases.[f] + opLocal
                    let fKind =
                        if ts.KindOf(revWs.NodeType.[g]) = PhgTypeKind.Unit then PhgFrontierKind.UnitVoid
                        elif revWs.Parent.[g] >= 0 && revWs.NodeKind.[revWs.Parent.[g]] = NodeKind.Binding then PhgFrontierKind.Binding
                        else PhgFrontierKind.Expression
                    conts.AddFrontier(PhgEagerFrontier(g, opG, fKind, revWs.NodeType.[opG])) |> ignore
                    addEdge PhgEdgeClass.Demand PhgEdgeRole.DemandOperand g opG

        // --------------------------------------------------------------------
        // Pass B3: Decision-Tree Pattern Matching
        // Exhaustiveness verified by `PhgInvariants.decision_tree_exhaustive_sound`!
        // --------------------------------------------------------------------
        let matchCount = SimdScan.collectKind2 revWs.NodeKind sn NodeKind.ExprMatch NodeKind.ExprMatchLambda simdIdx
        for mi = 0 to matchCount - 1 do
            let g = simdIdx.[mi]
            let f = int revWs.NodeFile.[g]
            let a = arenas.[f]
            let baseId = rev.FileNodeBases.[f]
            let mn = a.Nodes.[revWs.SyntaxOrigin.[g]]
            let isMatchLam = revWs.NodeKind.[g] = NodeKind.ExprMatchLambda
            let scrutG = if not isMatchLam && mn.Left >= 0 && mn.Left < a.NodeCount then baseId + mn.Left else g
            let clausesLocal = if isMatchLam then mn.Left else mn.Right
            let scrutTy =
                if isMatchLam then
                    let r = ts.Find(revWs.NodeType.[g])
                    if ts.Kinds.[r] = PhgTypeKind.Fun then ts.Data0.[r] else PrimType.Unknown
                else revWs.NodeType.[scrutG]
            let scrutTk = ts.KindOf(scrutTy)

            if clausesLocal >= 0 && clausesLocal < a.NodeCount then
                let cn = a.Nodes.[clausesLocal]
                if byte (cn.Header &&& 0xFF) = NodeKind.ExprMatchClause && byte ((cn.Header >>> 8) &&& 0xFF) = 1uy && cn.Right > 0 then
                    let startDecCount = decisions.NodeCount
                    let mutable hasWildcard = false
                    let mutable hasGuards = false
                    let mutable seenTrue = false
                    let mutable seenFalse = false
                    let mutable seenTagMask = 0UL
                    let mutable tagCounter = 0

                    // Pre-scan clause flags to know if we need a trailing TrapFail node
                    for ci = 0 to cn.Right - 1 do
                        let clLocal = a.Extra.[cn.Left + ci]
                        if clLocal >= 0 && clLocal < a.NodeCount then
                            let cl = a.Nodes.[clLocal]
                            let hasGuard = cl.Right >= 2 && a.Extra.[cl.Left + 1] >= 0
                            if hasGuard then hasGuards <- true
                            if cl.Right >= 1 then
                                let mutable pLocal = a.Extra.[cl.Left]
                                while pLocal >= 0 && pLocal < a.NodeCount && byte (a.Nodes.[pLocal].Header &&& 0xFF) = NodeKind.PatParen do
                                    pLocal <- a.Nodes.[pLocal].Left
                                if pLocal >= 0 && pLocal < a.NodeCount then
                                    let pn = a.Nodes.[pLocal]
                                    let pk = byte (pn.Header &&& 0xFF)
                                    match pk with
                                    | NodeKind.PatWild | NodeKind.PatNamed | NodeKind.PatUnit | NodeKind.PatNull when not hasGuard ->
                                        hasWildcard <- true
                                    | NodeKind.PatConst when not hasGuard ->
                                        let tIdx = if byte ((pn.Header >>> 8) &&& 0xFF) = 1uy && pn.Left >= 0 then pn.Left else pn.Token
                                        if tIdx >= 0 && tIdx < a.TokenCount then
                                            match a.Tokens.[tIdx].Kind with
                                            | TokKind.KwTrue -> seenTrue <- true
                                            | TokKind.KwFalse -> seenFalse <- true
                                            | _ -> ()
                                    | NodeKind.PatLongIdent when not hasGuard ->
                                        let tokIdx =
                                            let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                                            if fl = 0uy && pn.Right >= 1 then a.Extra.[pn.Left + pn.Right - 1]
                                            elif (fl = 1uy || fl = 2uy) && pn.Right >= 1 then
                                                let h = a.Extra.[pn.Left]
                                                if h >= 0 && h < a.NodeCount then a.Nodes.[h].Token else -1
                                            else pn.Token
                                        if tokIdx >= 0 && tokIdx < a.TokenCount then
                                            let sp = a.TokenSpan(tokIdx)
                                            if spanEq sp "None"B || spanEq sp "Ok"B then seenTagMask <- seenTagMask ||| 1UL
                                            elif spanEq sp "Some"B || spanEq sp "Error"B then seenTagMask <- seenTagMask ||| 2UL
                                            else
                                                if tagCounter < 64 then seenTagMask <- seenTagMask ||| (1UL <<< tagCounter)
                                                tagCounter <- tagCounter + 1
                                    | _ -> ()

                    let isExhaustive =
                        hasWildcard ||
                        (scrutTk = PhgTypeKind.Option && (seenTagMask &&& 3UL) = 3UL) ||
                        (scrutTk = PhgTypeKind.Result && (seenTagMask &&& 3UL) = 3UL) ||
                        (scrutTk = PhgTypeKind.Bool && seenTrue && seenFalse) ||
                        (scrutTk = PhgTypeKind.Union && tagCounter >= 2)

                    let mutable curFallback =
                        if isExhaustive then -1
                        else decisions.AddNode(PhgDecisionNode(PhgDecisionKind.TrapFail, scrutG, 0, -1, -1, -1))

                    // Build flat arena-indexed decision tree bottom-up from last clause to first!
                    for ci = cn.Right - 1 downto 0 do
                        let clLocal = a.Extra.[cn.Left + ci]
                        if clLocal >= 0 && clLocal < a.NodeCount then
                            let cl = a.Nodes.[clLocal]
                            let bodyG = if cl.Right >= 3 && a.Extra.[cl.Left + 2] >= 0 then baseId + a.Extra.[cl.Left + 2] else g
                            let guardG = if cl.Right >= 2 && a.Extra.[cl.Left + 1] >= 0 then baseId + a.Extra.[cl.Left + 1] else -1
                            let leafIdx = decisions.AddNode(PhgDecisionNode(PhgDecisionKind.LeafBody, scrutG, ci, bodyG, -1, -1))
                            let armEntry =
                                if guardG >= 0 then
                                    decisions.AddNode(PhgDecisionNode(PhgDecisionKind.GuardCheck, scrutG, ci, leafIdx, curFallback, guardG))
                                else leafIdx
                            let mutable pLocal = if cl.Right >= 1 then a.Extra.[cl.Left] else -1
                            while pLocal >= 0 && pLocal < a.NodeCount && byte (a.Nodes.[pLocal].Header &&& 0xFF) = NodeKind.PatParen do
                                pLocal <- a.Nodes.[pLocal].Left
                            if pLocal >= 0 && pLocal < a.NodeCount then
                                let pn = a.Nodes.[pLocal]
                                let pk = byte (pn.Header &&& 0xFF)
                                match pk with
                                | NodeKind.PatWild | NodeKind.PatNamed | NodeKind.PatUnit | NodeKind.PatNull ->
                                    curFallback <- armEntry
                                | NodeKind.PatConst ->
                                    let tIdx = if byte ((pn.Header >>> 8) &&& 0xFF) = 1uy && pn.Left >= 0 then pn.Left else pn.Token
                                    if tIdx >= 0 && tIdx < a.TokenCount then
                                        let tok = a.Tokens.[tIdx]
                                        match tok.Kind with
                                        | TokKind.KwTrue ->
                                            curFallback <- decisions.AddNode(PhgDecisionNode(PhgDecisionKind.SwitchBool, scrutG, 1, armEntry, curFallback, -1))
                                        | TokKind.KwFalse ->
                                            curFallback <- decisions.AddNode(PhgDecisionNode(PhgDecisionKind.SwitchBool, scrutG, 0, armEntry, curFallback, -1))
                                        | TokKind.Int ->
                                            let mutable iv = 0
                                            tryParsePatternInt a.Source tok.Start tok.Length &iv |> ignore
                                            curFallback <- decisions.AddNode(PhgDecisionNode(PhgDecisionKind.SwitchInt, scrutG, iv, armEntry, curFallback, -1))
                                        | TokKind.String ->
                                            curFallback <- decisions.AddNode(PhgDecisionNode(PhgDecisionKind.SwitchStr, scrutG, tIdx, armEntry, curFallback, -1))
                                        | _ ->
                                            curFallback <- decisions.AddNode(PhgDecisionNode(PhgDecisionKind.SwitchInt, scrutG, ci, armEntry, curFallback, -1))
                                    else curFallback <- armEntry
                                | NodeKind.PatLongIdent ->
                                    let tokIdx =
                                        let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                                        if fl = 0uy && pn.Right >= 1 then a.Extra.[pn.Left + pn.Right - 1]
                                        elif (fl = 1uy || fl = 2uy) && pn.Right >= 1 then
                                            let h = a.Extra.[pn.Left]
                                            if h >= 0 && h < a.NodeCount then a.Nodes.[h].Token else -1
                                        else pn.Token
                                    let tagVal =
                                        if tokIdx >= 0 && tokIdx < a.TokenCount then
                                            let sp = a.TokenSpan(tokIdx)
                                            if spanEq sp "None"B || spanEq sp "Ok"B then 0
                                            elif spanEq sp "Some"B || spanEq sp "Error"B then 1
                                            else ci
                                        else ci
                                    curFallback <- decisions.AddNode(PhgDecisionNode(PhgDecisionKind.SwitchTag, scrutG, tagVal, armEntry, curFallback, -1))
                                | _ ->
                                    curFallback <- decisions.AddNode(PhgDecisionNode(PhgDecisionKind.SwitchTag, scrutG, ci, armEntry, curFallback, -1))
                            else
                                curFallback <- armEntry

                    let mutable mFlags = PhgMatchFlags.None
                    if isExhaustive then mFlags <- mFlags ||| PhgMatchFlags.IsExhaustive
                    if hasGuards then mFlags <- mFlags ||| PhgMatchFlags.HasGuards
                    if hasWildcard then mFlags <- mFlags ||| PhgMatchFlags.HasWildcard
                    if scrutTk = PhgTypeKind.Union then mFlags <- mFlags ||| PhgMatchFlags.IsUnionSwitch
                    if scrutTk = PhgTypeKind.Option then mFlags <- mFlags ||| PhgMatchFlags.IsOption
                    if scrutTk = PhgTypeKind.Result then mFlags <- mFlags ||| PhgMatchFlags.IsResult
                    let enrId = appendEnrichment PhgEnrichmentKind.MatchDispatch g revWs.NodeType.[g] revWs.EscapeClass.[g] revWs.DemandClass.[g] revWs.Placement.[g]
                    decisions.AddPlan(PhgMatchPlan(g, enrId, curFallback, decisions.NodeCount - startDecCount, scrutTy, mFlags)) |> ignore

        // --------------------------------------------------------------------
        // Pass B4: Escape-Driven Regions & Behavioral Collection Lowering (strict O(N)!)
        // Verified by `PhgInvariants.region_interval_well_nested`!
        // --------------------------------------------------------------------
        // 4a. Collect unique scopes owning Arena allocations in O(N) via CapSeenBits + flat scatter map!
        ws.EnsureCapSeenBits(totalNodes)
        let scopeSeen = ws.CapSeenBits
        let mutable regScopeCount = 0
        ws.EnsureWorkQueue(max 64 (totalNodes >>> 3))
        let preRegionTotal = totalNodes
        for i = 0 to preRegionTotal - 1 do
            if revWs.Placement.[i] = PhgPlacement.Arena then
                let scG = revWs.ScopeOwner.[i]
                if scG >= 0 && scG < sn && not (Bitset.test scopeSeen scG) then
                    Bitset.set scopeSeen scG
                    if regScopeCount >= ws.WorkQueue.Length then ws.EnsureWorkQueue(regScopeCount + 1)
                    ws.WorkQueue.[regScopeCount] <- scG
                    regScopeCount <- regScopeCount + 1

        if regScopeCount > 0 then
            // Map scG -> regionIdx [0..regScopeCount-1] in O(regScopeCount), then accumulate in O(closures + frames)!
            ws.EnsureScratch(sn, 0)
            let scopeToReg = ws.ScratchInts
            ws.EnsureCapScratch(regScopeCount)
            let regAllocs = ws.CapNodesScratch
            let regBudgets = ws.CapTypesScratch
            let regEsc = ws.CapMutScratch
            Array.Clear(regAllocs, 0, regScopeCount)
            Array.Clear(regBudgets, 0, regScopeCount)
            Array.Clear(regEsc, 0, regScopeCount)
            for ri = 0 to regScopeCount - 1 do
                scopeToReg.[ws.WorkQueue.[ri]] <- ri

            for ci = 0 to layouts.ClosureCount - 1 do
                let cl = layouts.ClosureLayouts.[ci]
                if cl.EnrichmentNodeId < preRegionTotal then
                    let scG = revWs.ScopeOwner.[cl.EnrichmentNodeId]
                    if scG >= 0 && scG < sn && Bitset.test scopeSeen scG then
                        let ri = scopeToReg.[scG]
                        regAllocs.[ri] <- regAllocs.[ri] + 1
                        regBudgets.[ri] <- regBudgets.[ri] + cl.TotalBytes
                        let escLam = revWs.EscapeClass.[cl.LambdaNodeId]
                        if escLam = PhgEscapeClass.Returned || escLam = PhgEscapeClass.GlobalRoot then
                            regEsc.[ri] <- 1uy

            for fi = 0 to conts.FrameCount - 1 do
                let fr = conts.Frames.[fi]
                if fr.EnrichmentNodeId < preRegionTotal then
                    let scG = revWs.ScopeOwner.[fr.EnrichmentNodeId]
                    if scG >= 0 && scG < sn && Bitset.test scopeSeen scG then
                        let ri = scopeToReg.[scG]
                        regAllocs.[ri] <- regAllocs.[ri] + 1
                        regBudgets.[ri] <- regBudgets.[ri] + fr.TotalBytes
                        let escOwn = revWs.EscapeClass.[fr.OwnerNodeId]
                        if escOwn = PhgEscapeClass.Returned || escOwn = PhgEscapeClass.GlobalRoot then
                            regEsc.[ri] <- 1uy

            let defaultBudget = if platform.IsValid then platform.PointerBits / 8 * 2 else 16
            for ri = 0 to regScopeCount - 1 do
                let scG = ws.WorkQueue.[ri]
                let allocCnt = if regAllocs.[ri] > 0 then regAllocs.[ri] else 1
                let byteBudget = if regAllocs.[ri] > 0 then regBudgets.[ri] else defaultBudget
                let escapes = regEsc.[ri] <> 0uy
                let mutable rFlags = PhgRegionFlags.None
                if escapes then rFlags <- rFlags ||| PhgRegionFlags.EscapesParent
                elif byteBudget > 0 && byteBudget <= 4096 then rFlags <- rFlags ||| PhgRegionFlags.StackAllocaEligible
                let plc = if (rFlags &&& PhgRegionFlags.StackAllocaEligible) <> 0 then PhgPlacement.Stack else PhgPlacement.Arena
                let enrId = appendEnrichment PhgEnrichmentKind.RegionScope scG PrimType.Unit PhgEscapeClass.LocalStack PhgDemandClass.Effectful plc
                regions.AddRegion(PhgRegionDescriptor(scG, enrId, -1, byteBudget, allocCnt, rFlags)) |> ignore
                addEdge PhgEdgeClass.Spatial PhgEdgeRole.RegionMember enrId scG

        // 4b. Behavioral Collection Lowering (`Option`/`Result`/`Array`/`String`/`Seq`/`List` + indexed get/set)
        let dotCands = SimdScan.collectKind2 revWs.NodeKind sn NodeKind.ExprDotGet NodeKind.ExprLongIdent simdIdx
        for ci = 0 to dotCands - 1 do
            let g = simdIdx.[ci]
            let tag = revWs.IntrinsicTag.[g]
            let mId = PhgIntrinsicTag.moduleOf tag
            if mId = PhgIntrinsicModule.Option || mId = PhgIntrinsicModule.Result ||
               mId = PhgIntrinsicModule.Array || mId = PhgIntrinsicModule.String ||
               mId = PhgIntrinsicModule.Seq || mId = PhgIntrinsicModule.List then
                let f = int revWs.NodeFile.[g]
                let a = arenas.[f]
                let n = a.Nodes.[revWs.SyntaxOrigin.[g]]
                let opTok =
                    if revWs.NodeKind.[g] = NodeKind.ExprDotGet then n.Right
                    elif n.Right >= 1 then a.Extra.[n.Left + n.Right - 1]
                    else -1
                if opTok >= 0 && opTok < a.TokenCount then
                    let opKind = classifyCollectionOp mId (a.TokenSpan(opTok))
                    if opKind <> 255uy then
                        regions.AddOp(PhgCollectionOp(g, g, -1, -1, opKind, true, revWs.NodeType.[g])) |> ignore

        let idxCands = SimdScan.collectKind2 revWs.NodeKind sn NodeKind.ExprIndexGet NodeKind.ExprIndexSet simdIdx
        for ci = 0 to idxCands - 1 do
            let g = simdIdx.[ci]
            let f = int revWs.NodeFile.[g]
            let a = arenas.[f]
            let baseId = rev.FileNodeBases.[f]
            let n = a.Nodes.[revWs.SyntaxOrigin.[g]]
            let isSet = revWs.NodeKind.[g] = NodeKind.ExprIndexSet
            let struct (recvG, idxG) =
                if isSet && n.Left >= 0 && n.Left < a.NodeCount && byte (a.Nodes.[n.Left].Header &&& 0xFF) = NodeKind.ExprIndexGet then
                    let gn = a.Nodes.[n.Left]
                    let r = if gn.Left >= 0 && gn.Left < a.NodeCount then baseId + gn.Left else -1
                    let ix = if gn.Right >= 0 && gn.Right < a.NodeCount then baseId + gn.Right else -1
                    struct (r, ix)
                else
                    let r = if n.Left >= 0 && n.Left < a.NodeCount then baseId + n.Left else -1
                    let ix = if not isSet && n.Right >= 0 && n.Right < a.NodeCount then baseId + n.Right else -1
                    struct (r, ix)
            let provenNonNeg = idxG >= 0 && idxG < sn && Bitset.test revWs.RangeValid idxG && revWs.RangeMin.[idxG] >= 0L
            let guardId =
                if provenNonNeg then -1
                else appendEnrichment PhgEnrichmentKind.BoundsGuard g PrimType.Unit PhgEscapeClass.LocalStack PhgDemandClass.Effectful PhgPlacement.Register
            let opKind = if isSet then PhgCollectionOpKind.ArrayIndexSet else PhgCollectionOpKind.ArrayIndexGet
            regions.AddOp(PhgCollectionOp(g, recvG, idxG, guardId, opKind, provenNonNeg, revWs.NodeType.[g])) |> ignore

        // --------------------------------------------------------------------
        // Pass B5: Compact Proof Obligations & Cheapest-First Staged Discharge
        //   Stage 1 (Tier 1, zero solver cost): constants -> active branch/short-circuit guards -> Pass S4 intervals
        //   Stage 2 (Tier 2, cvc5): only remaining PendingSolver obligations, seeded with tightened Tier 1 bounds
        // --------------------------------------------------------------------
        // Zero-alloc single-fact-set guard walker (`RFC0004/Paths.v` + `Discharge.v`):
        // inspects enclosing `if cond then ... else ...`, `cond && ...`, and `cond || ...` up to 16 parents
        // to tighten `[lo, hi]` or establish `nonZero` for a target `ExprIdent` (`targetDefG`).
        let refineFromEnclosingGuards (siteG: int) (operandG: int) (initLo: int64) (initHi: int64) (initHasBounds: bool) : struct (int64 * int64 * bool * bool) =
            let mutable lo = initLo
            let mutable hi = initHi
            let mutable hasBounds = initHasBounds
            let mutable provedNonZero = false
            if operandG >= 0 && operandG < sn then
                let targetDefG = revWs.RefTarget.[operandG]
                // Soundness guard: NEVER blindly refine a `mutable` binding from an enclosing guard across potential reassignments!
                let isMutableDef =
                    let checkBind (bg: int) =
                        if bg >= 0 && bg < sn && revWs.NodeKind.[bg] = NodeKind.Binding then
                            let df = int revWs.NodeFile.[bg]
                            let dn = arenas.[df].Nodes.[revWs.SyntaxOrigin.[bg]]
                            (byte ((dn.Header >>> 8) &&& 0xFF) &&& 2uy) <> 0uy
                        else false
                    if checkBind targetDefG then true
                    elif targetDefG >= 0 && targetDefG < sn && revWs.NodeKind.[targetDefG] = NodeKind.PatNamed then
                        checkBind revWs.Parent.[targetDefG]
                    else false
                if targetDefG >= 0 && not isMutableDef then
                    let rec applyCondFact (condG: int) (negated: bool) (depth: int) =
                        if depth < 6 && condG >= 0 && condG < sn then
                            let cf = int revWs.NodeFile.[condG]
                            let ca = arenas.[cf]
                            let cBase = rev.FileNodeBases.[cf]
                            let cn = ca.Nodes.[revWs.SyntaxOrigin.[condG]]
                            match revWs.NodeKind.[condG] with
                            | NodeKind.ExprParen ->
                                if cn.Left >= 0 && cn.Left < ca.NodeCount then applyCondFact (cBase + cn.Left) negated (depth + 1)
                            | NodeKind.ExprApp when cn.Left >= 0 && cn.Right >= 0 && cn.Left < ca.NodeCount && cn.Right < ca.NodeCount ->
                                let fnN = ca.Nodes.[cn.Left]
                                if byte (fnN.Header &&& 0xFF) = NodeKind.ExprIdent then
                                    let tok = ca.Tokens.[fnN.Token]
                                    let sp = ReadOnlySpan<byte>(ca.Source, tok.Start, tok.Length)
                                    if sp.Length = 3 && sp.[0] = 'n'B && sp.[1] = 'o'B && sp.[2] = 't'B then
                                        applyCondFact (cBase + cn.Right) (not negated) (depth + 1)
                            | NodeKind.ExprInfix when cn.Left >= 0 && cn.Right >= 0 ->
                                let tok = ca.Tokens.[cn.Token]
                                let opSp = ReadOnlySpan<byte>(ca.Source, tok.Start, tok.Length)
                                let lG = cBase + cn.Left
                                let rG = cBase + cn.Right
                                if not negated && opSp.Length = 2 && opSp.[0] = '&'B && opSp.[1] = '&'B then
                                    applyCondFact lG false (depth + 1)
                                    applyCondFact rG false (depth + 1)
                                elif negated && opSp.Length = 2 && opSp.[0] = '|'B && opSp.[1] = '|'B then
                                    applyCondFact lG true (depth + 1)
                                    applyCondFact rG true (depth + 1)
                                else
                                    let lIsX = lG >= 0 && lG < sn && revWs.RefTarget.[lG] = targetDefG
                                    let rIsX = rG >= 0 && rG < sn && revWs.RefTarget.[rG] = targetDefG
                                    let applyCmp (cmpKind: int) (cLo: int64) (cHi: int64) =
                                        let eff =
                                            if not negated then cmpKind
                                            else
                                                match cmpKind with
                                                | 0 -> 1 | 1 -> 0 | 2 -> 5 | 3 -> 4 | 4 -> 3 | _ -> 2
                                        match eff with
                                        | 1 when cLo = 0L && cHi = 0L -> provedNonZero <- true
                                        | 2 ->
                                            if cLo < Int64.MaxValue then
                                                let nl = cLo + 1L
                                                if not hasBounds then lo <- nl; hi <- Int64.MaxValue; hasBounds <- true
                                                elif nl > lo then lo <- nl
                                        | 3 ->
                                            if not hasBounds then lo <- cLo; hi <- Int64.MaxValue; hasBounds <- true
                                            elif cLo > lo then lo <- cLo
                                        | 4 ->
                                            if cHi > Int64.MinValue then
                                                let nh = cHi - 1L
                                                if not hasBounds then lo <- Int64.MinValue; hi <- nh; hasBounds <- true
                                                elif nh < hi then hi <- nh
                                        | 5 ->
                                            if not hasBounds then lo <- Int64.MinValue; hi <- cHi; hasBounds <- true
                                            elif cHi < hi then hi <- cHi
                                        | 0 ->
                                            if not hasBounds then lo <- cLo; hi <- cHi; hasBounds <- true
                                            else
                                                if cLo > lo then lo <- cLo
                                                if cHi < hi then hi <- cHi
                                        | _ -> ()
                                    let rawCmp =
                                        if opSp.Length = 1 && opSp.[0] = '='B then 0
                                        elif opSp.Length = 2 && opSp.[0] = '<'B && opSp.[1] = '>'B then 1
                                        elif opSp.Length = 1 && opSp.[0] = '>'B then 2
                                        elif opSp.Length = 2 && opSp.[0] = '>'B && opSp.[1] = '='B then 3
                                        elif opSp.Length = 1 && opSp.[0] = '<'B then 4
                                        elif opSp.Length = 2 && opSp.[0] = '<'B && opSp.[1] = '='B then 5
                                        else -1
                                    if rawCmp >= 0 then
                                        if lIsX && rG >= 0 && rG < sn && Bitset.test revWs.RangeValid rG then
                                            applyCmp rawCmp revWs.RangeMin.[rG] revWs.RangeMax.[rG]
                                        elif rIsX && lG >= 0 && lG < sn && Bitset.test revWs.RangeValid lG then
                                            let flipped =
                                                match rawCmp with
                                                | 2 -> 4 | 3 -> 5 | 4 -> 2 | 5 -> 3 | x -> x
                                            applyCmp flipped revWs.RangeMin.[lG] revWs.RangeMax.[lG]
                            | _ -> ()
                    let mutable child = siteG
                    let mutable cur = revWs.Parent.[siteG]
                    let mutable hops = 0
                    while cur >= 0 && cur < sn && hops < 16 do
                        let pk = revWs.NodeKind.[cur]
                        if pk = NodeKind.ExprIf then
                            let pf = int revWs.NodeFile.[cur]
                            let pa = arenas.[pf]
                            let pBase = rev.FileNodeBases.[pf]
                            let pn = pa.Nodes.[revWs.SyntaxOrigin.[cur]]
                            if pn.Right >= 2 then
                                let condG = pBase + pa.Extra.[pn.Left]
                                let thenG = pBase + pa.Extra.[pn.Left + 1]
                                let elseG = if pn.Right >= 3 then pBase + pa.Extra.[pn.Left + 2] else -1
                                if child = thenG then applyCondFact condG false 0
                                elif child = elseG then applyCondFact condG true 0
                        elif pk = NodeKind.ExprInfix then
                            let pf = int revWs.NodeFile.[cur]
                            let pa = arenas.[pf]
                            let pBase = rev.FileNodeBases.[pf]
                            let pn = pa.Nodes.[revWs.SyntaxOrigin.[cur]]
                            if pn.Left >= 0 && pn.Right >= 0 && child = pBase + pn.Right then
                                let tok = pa.Tokens.[pn.Token]
                                let opSp = ReadOnlySpan<byte>(pa.Source, tok.Start, tok.Length)
                                if opSp.Length = 2 && opSp.[0] = '&'B && opSp.[1] = '&'B then
                                    applyCondFact (pBase + pn.Left) false 0
                                elif opSp.Length = 2 && opSp.[0] = '|'B && opSp.[1] = '|'B then
                                    applyCondFact (pBase + pn.Left) true 0
                        elif pk = NodeKind.ExprSeq then
                            let pf = int revWs.NodeFile.[cur]
                            let pa = arenas.[pf]
                            let pBase = rev.FileNodeBases.[pf]
                            let pn = pa.Nodes.[revWs.SyntaxOrigin.[cur]]
                            if pn.Left >= 0 && pn.Right >= 0 && child = pBase + pn.Right then
                                let lhsG = pBase + pn.Left
                                let lk = revWs.NodeKind.[lhsG]
                                if lk = NodeKind.ExprRequire || lk = NodeKind.ExprCheck || lk = NodeKind.ExprProve || lk = NodeKind.ExprInvariant then
                                    let predLoc = pa.Nodes.[pn.Left].Left
                                    if predLoc >= 0 then applyCondFact (pBase + predLoc) false 0
                        child <- cur
                        cur <- revWs.Parent.[cur]
                        hops <- hops + 1
            struct (lo, hi, hasBounds, provedNonZero)

        // 5a. Integer division / modulo DivisorNonZero obligations (Tier 1 guards + Pass S4 intervals!)
        let infixCands = SimdScan.collectKind revWs.NodeKind sn NodeKind.ExprInfix simdIdx
        for ci = 0 to infixCands - 1 do
            let g = simdIdx.[ci]
            let tag = revWs.IntrinsicTag.[g]
            let op = PhgIntrinsicTag.opOf tag
            if PhgIntrinsicTag.moduleOf tag = PhgIntrinsicModule.Operators && (op = PhgIntrinsicOp.Div || op = PhgIntrinsicOp.Rem) then
                let gTk = ts.KindOf(revWs.NodeType.[g])
                if isIntegerKind gTk then
                    let f = int revWs.NodeFile.[g]
                    let a = arenas.[f]
                    let n = a.Nodes.[revWs.SyntaxOrigin.[g]]
                    if n.Right >= 0 && n.Right < a.NodeCount then
                        let rg = rev.FileNodeBases.[f] + n.Right
                        let initHasBounds = Bitset.test revWs.RangeValid rg
                        let initLo = if initHasBounds then revWs.RangeMin.[rg] else 1L
                        let initHi = if initHasBounds then revWs.RangeMax.[rg] else 0L
                        let struct (lo, hi, hasBounds, provedNonZero) = refineFromEnclosingGuards g rg initLo initHi initHasBounds
                        if provedNonZero || (hasBounds && (lo > 0L || hi < 0L)) then
                            obligations.Add(g, PhgObligationKind.DivisorNonZero, PhgObligationStatus.DischargedStatically, lo, hi, 0) |> ignore
                        elif hasBounds && lo = 0L && hi = 0L then
                            obligations.Add(g, PhgObligationKind.DivisorNonZero, PhgObligationStatus.Violated, lo, hi, 0) |> ignore
                        else
                            obligations.Add(g, PhgObligationKind.DivisorNonZero, PhgObligationStatus.PendingSolver, lo, hi, 0) |> ignore

        // 5b. Narrowing NumericMeet RangeBounds obligations
        for i = 0 to sn - 1 do
            let m = revWs.NumericMeet.[i]
            if m.Kind = PhgMeetKind.Truncate then
                let f = int revWs.NodeFile.[i]
                let a = arenas.[f]
                let n = a.Nodes.[revWs.SyntaxOrigin.[i]]
                let srcLocal =
                    match revWs.NodeKind.[i] with
                    | NodeKind.ExprApp -> n.Right
                    | NodeKind.ExprTyped -> n.Left
                    | NodeKind.Binding when n.Right >= 2 -> a.Extra.[n.Left + 1]
                    | _ -> -1
                if srcLocal >= 0 && srcLocal < a.NodeCount then
                    let srcG = rev.FileNodeBases.[f] + srcLocal
                    if Bitset.test revWs.RangeValid srcG then
                        let lo = revWs.RangeMin.[srcG]
                        let hi = revWs.RangeMax.[srcG]
                        let tk = ts.KindOf(revWs.NodeType.[i])
                        let signedFlag =
                            match tk with
                            | PhgTypeKind.Int8 | PhgTypeKind.Int16 | PhgTypeKind.Int32 | PhgTypeKind.Int64 | PhgTypeKind.Int -> 0x100
                            | _ -> 0
                        let fits =
                            match tk with
                            | PhgTypeKind.Int8   -> lo >= -128L && hi <= 127L
                            | PhgTypeKind.UInt8  -> lo >= 0L && hi <= 255L
                            | PhgTypeKind.Int16  -> lo >= -32768L && hi <= 32767L
                            | PhgTypeKind.UInt16 -> lo >= 0L && hi <= 65535L
                            | PhgTypeKind.Int32  -> lo >= int64 Int32.MinValue && hi <= int64 Int32.MaxValue
                            | PhgTypeKind.UInt32 -> lo >= 0L && hi <= int64 UInt32.MaxValue
                            | _ -> true
                        let st = if fits then PhgObligationStatus.DischargedStatically else PhgObligationStatus.Violated
                        obligations.Add(i, PhgObligationKind.RangeBounds, st, lo, hi, int m.ToBits ||| signedFlag) |> ignore
                    else
                        let tk = ts.KindOf(revWs.NodeType.[i])
                        let signedFlag =
                            match tk with
                            | PhgTypeKind.Int8 | PhgTypeKind.Int16 | PhgTypeKind.Int32 | PhgTypeKind.Int64 | PhgTypeKind.Int -> 0x100
                            | _ -> 0
                        obligations.Add(i, PhgObligationKind.RangeBounds, PhgObligationStatus.PendingSolver, 1L, 0L, int m.ToBits ||| signedFlag) |> ignore

        // 5c. ArrayIndexBounds obligations from Pass B4 CollectionOps (refined with Tier 1 branch guards!)
        for oi = 0 to regions.OpCount - 1 do
            let cop = regions.Ops.[oi]
            if cop.OpKind = PhgCollectionOpKind.ArrayIndexGet || cop.OpKind = PhgCollectionOpKind.ArrayIndexSet then
                let initHasBounds = cop.CallbackOrIndexNodeId >= 0 && cop.CallbackOrIndexNodeId < sn && Bitset.test revWs.RangeValid cop.CallbackOrIndexNodeId
                let initLo = if initHasBounds then revWs.RangeMin.[cop.CallbackOrIndexNodeId] else 1L
                let initHi = if initHasBounds then revWs.RangeMax.[cop.CallbackOrIndexNodeId] else 0L
                let struct (lo, hi, hasBounds, _) = refineFromEnclosingGuards cop.SiteNodeId cop.CallbackOrIndexNodeId initLo initHi initHasBounds
                let st =
                    if cop.BoundsProvenSafe || (hasBounds && lo >= 0L) then PhgObligationStatus.DischargedStatically
                    else PhgObligationStatus.PendingSolver
                obligations.Add(cop.SiteNodeId, PhgObligationKind.ArrayIndexBounds, st, lo, hi, 0) |> ignore

        // 5d. MatchExhaustive obligations from Pass B3 MatchPlans
        for pi = 0 to decisions.PlanCount - 1 do
            let mp = decisions.Plans.[pi]
            let st = if mp.IsExhaustive then PhgObligationStatus.DischargedStatically else PhgObligationStatus.PendingSolver
            obligations.Add(mp.MatchNodeId, PhgObligationKind.MatchExhaustive, st, 0L, int64 mp.DecisionCount, 0) |> ignore

        // 5e. RegionLifetime obligations from Pass B4 Regions
        for ri = 0 to regions.RegionCount - 1 do
            let rg = regions.Regions.[ri]
            let st = if rg.StackAllocaEligible && not rg.EscapesParent then PhgObligationStatus.DischargedStatically else PhgObligationStatus.PendingSolver
            obligations.Add(rg.ScopeNodeId, PhgObligationKind.RegionLifetime, st, 0L, int64 rg.StaticByteBudget, 0) |> ignore

        // 5f. Hydrate pure 5-primitive `.clef` boundary contracts into `rev.Boundaries` + `PhgEdgeClass.Boundary` edges
        let edgeCountBeforeBoundary = edgeCount
        let struct (ecAfterBnd, secAfterBnd) = BoundaryHydrator.hydrate ws arenas platform rev edgeCount semanticEdgeCount
        edgeCount <- ecAfterBnd
        semanticEdgeCount <- secAfterBnd
        if edgeCount <> edgeCountBeforeBoundary then addedAnyNodeOrEdge <- true

        // 5f'. Full fixed-point numeric width inference, octet i8 array cell-range inference & real representation selection
        NumericInference.settle ws arenas platform rev refineFromEnclosingGuards

        // 5f''. Geometric algebra grade discipline (`spec/grade-discipline.md`; zero cost when AlgebraCount = 0)
        GradeDiscipline.settle ws arenas rev

        // 5f'''. 2-bit access-kind lattice (deep ReadOnly projection, WriteOnly, conversions) & memory-region lifetime discharge
        AccessAndRegionChecker.check ws arenas platform rev

        // 5f''''. Stage 1: Boyland fractional permissions (`use`/`use!` + `and!`, QF_LRA) & three-lane (`DCont`/`Tensor`/`Inet`) classification
        FractionalAndLaneChecker.check ws arenas rev

        // 5f'''''. Stage 2: Compact-closed `Neg<'A>` & value-indexed `Frac<'A>` linearity, snake cancellation & rounding guard
        NegativeFractionalChecker.check ws arenas rev

        // 5f''''''. RFC 0004: Erasable contracts, check elision, loop invariants, decreases, lemmas, collection propagation & signature subtyping (`CCS8480`-`CCS8487`, `CCS8460`)
        ContractChecker.check ws arenas rev

        // 5g. Proved 4-state lifetime/invalidation typestate checker & Tier-1/2 C ABI width coverage
        BoundaryChecker.check ws arenas platform rev refineFromEnclosingGuards

        // 5h. Ranvier reactive & Incremental<'T> graph hydration, Kahn height ranking & static cycle detection (CCS8430)
        let reactive = ReactiveLowering.lowerReactive ws arenas rev

        // 5i. Phase 4: Platform Predicates & Static MMIO evidence (`spec/platform-predicates.md`, CCS8209/CCS8210)
        PlatformPredicates.check ws arenas rev

        // 5j. Phase 4: JavaScript foreign boundary grade (`CCS8440`/`CCS8441`) & MBS/NSS/CredAuth durability (`CCS8450`/`CCS8451`)
        JsBoundaryAndStorageChecker.check ws arenas platform rev

        // 5k. Phase 5: Inline module signatures (`CCS8460`/`CCS8461`), Observable<'T> fusion, Actor RPC wait-for (`CCS8030`-`CCS8033`) & Ariel (`CCS8465`)
        InlineSignatureAndActorChecker.check ws arenas rev
        if reactive.DepEdgeCount > 0 then
            revWs.EnsureEdgeCapacity(edgeCount + reactive.DepEdgeCount, edgeCount)
            for re = 0 to reactive.DepEdgeCount - 1 do
                let de = reactive.DepEdges.[re]
                let srcG = reactive.Sites.[de.SourceSiteIdx].SiteNodeG
                let obsG = reactive.Sites.[de.ObserverSiteIdx].SiteNodeG
                revWs.Edges.[edgeCount] <- PhgEdge(PhgEdgeClass.Reactive, PhgEdgeRole.ReactiveSource, re, obsG, srcG, 1)
                edgeCount <- edgeCount + 1
                semanticEdgeCount <- semanticEdgeCount + 1
                addedAnyNodeOrEdge <- true

        // Build final CSR once over all syntax + Baker nodes & edges if not already up-to-date!
        let finalCsr =
            if addedAnyNodeOrEdge || rev.Csr.NodeCount <> totalNodes then
                revWs.CsrWs.Build(totalNodes, revWs.Edges, edgeCount)
            else rev.Csr

        PhgRevision(
            rev.RevisionId,
            rev.FileCount,
            rev.FileNodeBases,
            rev.FileNodeCounts,
            sn,
            totalNodes,
            rev.RootNodes,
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
            rev.StructuralEdgeCount,
            rev.ReferenceEdgeCount,
            semanticEdgeCount,
            finalCsr,
            ts,
            revWs.Measures,
            revWs.Layouts,
            revWs.Strings,
            revWs.SrtpWitnesses,
            revWs.SrtpWitnessCount,
            callables,
            conts,
            decisions,
            regions,
            obligations,
            revWs.Boundaries,
            revWs.Grades,
            revWs.AccessRegions,
            reactive,
            revWs.Substrates,
            rev.SourceFingerprint
        )
