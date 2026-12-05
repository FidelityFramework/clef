module ClefCompilerService.ReactiveLowering

open System
open System.Collections.Generic
open ClefArena.SyntaxKinds
open ClefArena.IncrementalArena
open Fidelity.PHG.GeneratedRanvierPlan
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgReactiveStore
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker

let inline private spanEq (s: ReadOnlySpan<byte>) (lit: string) : bool =
    if s.Length <> lit.Length then false
    else
        let mutable ok = true
        let mutable i = 0
        while i < lit.Length && ok do
            if s.[i] <> byte lit.[i] then ok <- false
            i <- i + 1
        ok

/// Classify a module-qualified call (`Module.op`) as a Ranvier reactive primitive (`PhgReactiveOpKind`, or `255uy`).
let classifyReactiveCall (a: inref<ParseArena>) (headLoc: int) : byte =
    if headLoc < 0 || headLoc >= a.NodeCount then 255uy
    else
        let hn = a.Nodes.[headLoc]
        let mutable modTok = -1
        let mutable opTok = -1
        match byte (hn.Header &&& 0xFF) with
        | NodeKind.ExprDotGet ->
            opTok <- if hn.Right >= 0 && hn.Right < a.NodeCount then a.Nodes.[hn.Right].Token else hn.Token
            if hn.Left >= 0 && hn.Left < a.NodeCount then modTok <- a.Nodes.[hn.Left].Token
        | NodeKind.ExprLongIdent when hn.Right >= 2 ->
            modTok <- a.Extra.[hn.Left + hn.Right - 2]
            opTok <- a.Extra.[hn.Left + hn.Right - 1]
        | _ -> ()
        if modTok >= 0 && modTok < a.TokenCount && opTok >= 0 && opTok < a.TokenCount then
            let ms = a.TokenSpan(modTok)
            let os = a.TokenSpan(opTok)
            if spanEq ms "Signal" then
                if spanEq os "create" then PhgReactiveOpKind.SignalCreate
                elif spanEq os "get" then PhgReactiveOpKind.SignalGet
                elif spanEq os "set" then PhgReactiveOpKind.SignalSet
                elif spanEq os "update" then PhgReactiveOpKind.SignalUpdate
                else 255uy
            elif spanEq ms "Memo" || spanEq ms "Incremental" then
                if spanEq os "create" then PhgReactiveOpKind.MemoCreate
                elif spanEq os "createOn" then PhgReactiveOpKind.MemoCreateOn
                elif spanEq os "get" then PhgReactiveOpKind.MemoGet
                else 255uy
            elif spanEq ms "Effect" then
                if spanEq os "create" then PhgReactiveOpKind.EffectCreate
                elif spanEq os "createOn" then PhgReactiveOpKind.EffectCreateOn
                elif spanEq os "createWithCleanup" then PhgReactiveOpKind.EffectCreateWithCleanup
                elif spanEq os "detach" then PhgReactiveOpKind.EffectDetach
                else 255uy
            elif spanEq ms "Store" then
                if spanEq os "create" then PhgReactiveOpKind.StoreCreate
                elif spanEq os "state" then PhgReactiveOpKind.StoreState
                elif spanEq os "setState" then PhgReactiveOpKind.StoreSetState
                elif spanEq os "subscribe" then PhgReactiveOpKind.StoreSubscribe
                else 255uy
            elif spanEq ms "Batch" then
                if spanEq os "run" then PhgReactiveOpKind.BatchRun else 255uy
            elif spanEq ms "Untrack" then
                if spanEq os "run" then PhgReactiveOpKind.UntrackRun else 255uy
            elif spanEq ms "Owner" then
                if spanEq os "createRoot" then PhgReactiveOpKind.OwnerCreateRoot
                elif spanEq os "dispose" then PhgReactiveOpKind.OwnerDispose
                elif spanEq os "onCleanup" then PhgReactiveOpKind.OwnerOnCleanup
                else 255uy
            elif spanEq ms "AsyncSource" then
                if spanEq os "create" then PhgReactiveOpKind.AsyncCreate
                elif spanEq os "get" then PhgReactiveOpKind.AsyncGet
                elif spanEq os "setPending" then PhgReactiveOpKind.AsyncSetPending
                elif spanEq os "setReady" then PhgReactiveOpKind.AsyncSetReady
                elif spanEq os "setFailed" then PhgReactiveOpKind.AsyncSetFailed
                else 255uy
            elif spanEq ms "Boundary" then
                if spanEq os "create" then PhgReactiveOpKind.BoundaryCreate
                elif spanEq os "get" then PhgReactiveOpKind.BoundaryGet
                else 255uy
            elif spanEq ms "MemoTable" then
                if spanEq os "create" then PhgReactiveOpKind.MemoTableCreate
                elif spanEq os "get" then PhgReactiveOpKind.MemoTableGet
                elif spanEq os "remove" then PhgReactiveOpKind.MemoTableRemove
                elif spanEq os "count" then PhgReactiveOpKind.MemoTableCount
                elif spanEq os "residentCount" then PhgReactiveOpKind.MemoTableResidentCount
                else 255uy
            elif spanEq ms "Ranvier" then
                if spanEq os "signal" then PhgReactiveOpKind.SignalCreate
                elif spanEq os "get" then PhgReactiveOpKind.SignalGet
                elif spanEq os "set" then PhgReactiveOpKind.SignalSet
                elif spanEq os "update" then PhgReactiveOpKind.SignalUpdate
                elif spanEq os "memo" || spanEq os "incremental" then PhgReactiveOpKind.MemoCreate
                elif spanEq os "memoOn" then PhgReactiveOpKind.MemoCreateOn
                elif spanEq os "memoGet" then PhgReactiveOpKind.MemoGet
                elif spanEq os "effect" then PhgReactiveOpKind.EffectCreate
                elif spanEq os "effectOn" then PhgReactiveOpKind.EffectCreateOn
                elif spanEq os "effectWithCleanup" then PhgReactiveOpKind.EffectCreateWithCleanup
                elif spanEq os "detach" then PhgReactiveOpKind.EffectDetach
                elif spanEq os "store" then PhgReactiveOpKind.StoreCreate
                elif spanEq os "storeState" then PhgReactiveOpKind.StoreState
                elif spanEq os "storeSetState" then PhgReactiveOpKind.StoreSetState
                elif spanEq os "storeSubscribe" then PhgReactiveOpKind.StoreSubscribe
                elif spanEq os "batch" then PhgReactiveOpKind.BatchRun
                elif spanEq os "untrack" then PhgReactiveOpKind.UntrackRun
                elif spanEq os "createRoot" then PhgReactiveOpKind.OwnerCreateRoot
                elif spanEq os "dispose" then PhgReactiveOpKind.OwnerDispose
                elif spanEq os "onCleanup" then PhgReactiveOpKind.OwnerOnCleanup
                elif spanEq os "asyncSource" then PhgReactiveOpKind.AsyncCreate
                elif spanEq os "asyncGet" then PhgReactiveOpKind.AsyncGet
                elif spanEq os "setPending" then PhgReactiveOpKind.AsyncSetPending
                elif spanEq os "setReady" then PhgReactiveOpKind.AsyncSetReady
                elif spanEq os "setFailed" then PhgReactiveOpKind.AsyncSetFailed
                elif spanEq os "boundary" then PhgReactiveOpKind.BoundaryCreate
                elif spanEq os "boundaryGet" then PhgReactiveOpKind.BoundaryGet
                elif spanEq os "memoTable" then PhgReactiveOpKind.MemoTableCreate
                elif spanEq os "memoTableGet" then PhgReactiveOpKind.MemoTableGet
                elif spanEq os "memoTableRemove" then PhgReactiveOpKind.MemoTableRemove
                elif spanEq os "memoTableCount" then PhgReactiveOpKind.MemoTableCount
                elif spanEq os "memoTableResidentCount" then PhgReactiveOpKind.MemoTableResidentCount
                else 255uy
            else 255uy
        else 255uy

let private reactiveKindOfOp (op: byte) : byte =
    match op with
    | PhgReactiveOpKind.SignalCreate
    | PhgReactiveOpKind.AsyncCreate
    | PhgReactiveOpKind.StoreCreate     -> RanvierNodeKind.Signal
    | PhgReactiveOpKind.MemoCreate
    | PhgReactiveOpKind.MemoCreateOn
    | PhgReactiveOpKind.BoundaryCreate
    | PhgReactiveOpKind.MemoTableCreate
    | PhgReactiveOpKind.IncrementalComp -> RanvierNodeKind.Memo
    | PhgReactiveOpKind.EffectCreate
    | PhgReactiveOpKind.EffectCreateOn
    | PhgReactiveOpKind.EffectCreateWithCleanup
    | PhgReactiveOpKind.StoreSubscribe  -> RanvierNodeKind.Effect
    | _ -> 255uy

/// Walk upward through parent pointers to find an enclosing `Binding` definition node (`let m = Memo.create fn`)
/// OR mutable handle assignment target (`m <- Memo.create fn` via `ExprSet`), or `-1` if not bound.
let private findDirectEnclosingBinding (arenas: ParseArena[]) (rev: PhgRevision) (siteG: int) : int =
    let mutable cur = rev.Parent.[siteG]
    let mutable res = -1
    let mutable hops = 0
    while cur >= 0 && cur < rev.SyntaxNodeCount && res < 0 && hops < 4 do
        let k = rev.NodeKind.[cur]
        if k = NodeKind.Binding then
            res <- cur
        elif k = NodeKind.ExprSet || k = NodeKind.ExprLongIdentSet then
            let f = int rev.NodeFile.[cur]
            let a = arenas.[f]
            let sn = a.Nodes.[rev.SyntaxOrigin.[cur]]
            if sn.Left >= 0 && sn.Left < a.NodeCount then
                let tgt = rev.RefTarget.[rev.FileNodeBases.[f] + sn.Left]
                if tgt >= 0 && tgt < rev.SyntaxNodeCount then res <- tgt
            cur <- -1
        elif k = NodeKind.ExprParen || k = NodeKind.ExprTyped then
            cur <- rev.Parent.[cur]
        else
            cur <- -1
        hops <- hops + 1
    res

/// Walk upward through parent pointers to find the enclosing top-level function `Binding` or `ExprLambda` node containing `nodeG`.
let private findEnclosingFnBinding (arenas: ParseArena[]) (rev: PhgRevision) (nodeG: int) : int =
    let mutable cur = nodeG
    let mutable found = -1
    let mutable steps = 0
    while cur >= 0 && cur < rev.SyntaxNodeCount && found < 0 && steps < 128 do
        let k = rev.NodeKind.[cur]
        if k = NodeKind.ExprLambda then
            found <- cur
        elif k = NodeKind.Binding then
            let f = int rev.NodeFile.[cur]
            let a = arenas.[f]
            let bn = a.Nodes.[rev.SyntaxOrigin.[cur]]
            if bn.Right >= 2 then
                let hp = a.Extra.[bn.Left]
                if hp >= 0 && hp < a.NodeCount then
                    let hpn = a.Nodes.[hp]
                    let isFn =
                        byte (hpn.Header &&& 0xFF) = NodeKind.PatLongIdent &&
                        (let fl = byte ((hpn.Header >>> 8) &&& 0xFF) in fl = 1uy || fl = 2uy) &&
                        hpn.Right >= 2
                    if isFn then found <- cur
        cur <- rev.Parent.[cur]
        steps <- steps + 1
    found

/// Hydrate the Ranvier `PhgReactiveStore` directly from `ParseArena` + `PhgRevision`,
/// compute static topological ranks via Kahn's algorithm, and emit `CCS8430` on static cycles.
let lowerReactive (ws: CompilerWorkspace) (arenas: ParseArena[]) (rev: PhgRevision) : PhgReactiveStore =
    let sn = rev.SyntaxNodeCount
    let mutable sites : ResizeArray<PhgReactiveSite> = null
    let mutable sigCnt = 0
    let mutable memoCnt = 0
    let mutable effCnt = 0
    let mutable rootCnt = 0

    // Pass 1: discover all Ranvier reactive primitive call sites AND `incremental { ... }` CEs (zero alloc if none exist!)
    for g = 0 to sn - 1 do
        if rev.NodeKind.[g] = NodeKind.ExprCompExpr then
            let f = int rev.NodeFile.[g]
            let a = arenas.[f]
            let loc = rev.SyntaxOrigin.[g]
            let nd = a.Nodes.[loc]
            let isIncr =
                nd.Left >= 0 && nd.Left < a.NodeCount &&
                byte (a.Nodes.[nd.Left].Header &&& 0xFF) = NodeKind.ExprIdent &&
                a.Nodes.[nd.Left].Token >= 0 && a.Nodes.[nd.Left].Token < a.TokenCount &&
                spanEq (a.TokenSpan(a.Nodes.[nd.Left].Token)) "incremental"
            if isIncr then
                if isNull sites then sites <- ResizeArray<PhgReactiveSite>(16)
                let bindG = findDirectEnclosingBinding arenas rev g
                // Classify Applicative vs Monadic (`spec/incremental-computation.md §5`):
                // Applicative iff no `let!` RHS references an earlier `let!`-bound variable inside this block.
                let mutable isApplicative = true
                let letBangDefs = HashSet<int>()
                let baseId = rev.FileNodeBases.[f]
                let mutable scanG = baseId
                let fileEnd = baseId + a.NodeCount
                while scanG < fileEnd do
                    if rev.NodeKind.[scanG] = NodeKind.ExprLetBang then
                        // Check if `scanG` is owned by `g`
                        let mutable p = rev.Parent.[scanG]
                        let mutable owned = false
                        let mutable hops = 0
                        while p >= 0 && p < sn && hops < 64 && not owned do
                            if p = g then owned <- true
                            elif rev.NodeKind.[p] = NodeKind.ExprCompExpr then hops <- 64
                            p <- rev.Parent.[p]
                            hops <- hops + 1
                        if owned then
                            let lbn = a.Nodes.[rev.SyntaxOrigin.[scanG]]
                            let bindCnt = max 0 (lbn.Right - 1)
                            for bi = 0 to bindCnt - 1 do
                                let bLoc = a.Extra.[lbn.Left + bi]
                                if bLoc >= 0 && bLoc < a.NodeCount then
                                    let bn = a.Nodes.[bLoc]
                                    if byte (bn.Header &&& 0xFF) = NodeKind.Binding && bn.Right >= 2 then
                                        let patLoc = a.Extra.[bn.Left]
                                        let rhsLoc = a.Extra.[bn.Left + 1]
                                        // Check if any node inside RHS references a prior let!-bound def
                                        if letBangDefs.Count > 0 && rhsLoc >= 0 then
                                            let mutable r = baseId + rhsLoc
                                            while r >= baseId && isApplicative do
                                                // Walk descendants bounded by parent chain to rhsLoc
                                                let mutable cp = rev.Parent.[r]
                                                let mutable inRhs = (r = baseId + rhsLoc)
                                                let mutable ch = 0
                                                while cp >= 0 && cp < sn && not inRhs && ch < 32 do
                                                    if cp = baseId + rhsLoc then inRhs <- true
                                                    cp <- rev.Parent.[cp]
                                                    ch <- ch + 1
                                                if inRhs && letBangDefs.Contains(rev.RefTarget.[r]) then
                                                    isApplicative <- false
                                                r <- r - 1
                                                if r < baseId || (r < baseId + rhsLoc - 64) then r <- -1
                                        letBangDefs.Add(baseId + bLoc) |> ignore
                                        if patLoc >= 0 then letBangDefs.Add(baseId + patLoc) |> ignore
                    scanG <- scanG + 1
                let mutable hasCutoff = false
                if bindG >= 0 && bindG < sn then
                    let bf = int rev.NodeFile.[bindG]
                    let ba = arenas.[bf]
                    let bnd = ba.Nodes.[rev.SyntaxOrigin.[bindG]]
                    if bnd.Right >= 3 && ba.Extra.[bnd.Left + 2] >= 0 then
                        hasCutoff <- hasAttributeName &arenas.[bf] ba.Extra.[bnd.Left + 2] "IncrementalCutoff"B
                let flags =
                    (if isApplicative then PhgReactiveSiteFlags.IsApplicative else 0uy) |||
                    (if hasCutoff then PhgReactiveSiteFlags.HasCustomCutoff else 0uy)
                memoCnt <- memoCnt + 1
                sites.Add(PhgReactiveSite(g, bindG, g, RanvierNodeKind.Memo, PhgReactiveOpKind.IncrementalComp, 0, flags))
        elif rev.NodeKind.[g] = NodeKind.ExprApp then
            let f = int rev.NodeFile.[g]
            let a = arenas.[f]
            let loc = rev.SyntaxOrigin.[g]
            let nd = a.Nodes.[loc]
            let mutable cur = nd.Left
            let mutable arg0Loc = nd.Right
            let mutable steps = 0
            // Unwind curried apps (`Signal.set s v` -> head = `Signal.set`, arg0 = `s`)
            while cur >= 0 && cur < a.NodeCount && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprApp && steps < 4 do
                arg0Loc <- a.Nodes.[cur].Right
                cur <- a.Nodes.[cur].Left
                steps <- steps + 1
            // Only process outermost ExprApp for this head (avoid duplicate detection on partial apps)
            let pG = rev.Parent.[g]
            let isInnerOfApp =
                pG >= 0 && pG < sn && rev.NodeKind.[pG] = NodeKind.ExprApp &&
                (let pf = int rev.NodeFile.[pG]
                 pf = f && arenas.[pf].Nodes.[rev.SyntaxOrigin.[pG]].Left = loc)
            if not isInnerOfApp then
                let op = classifyReactiveCall &arenas.[f] cur
                if op <> 255uy then
                    if isNull sites then sites <- ResizeArray<PhgReactiveSite>(16)
                    let baseId = rev.FileNodeBases.[f]
                    let rKind = reactiveKindOfOp op
                    let bindG = findDirectEnclosingBinding arenas rev g
                    // Resolve function target for `Memo.create (FnPtr.ofFunction fn)`, `Memo.create fn`, or `Memo.create (fun () -> ...)`
                    let mutable fnTgtG = -1
                    if arg0Loc >= 0 && arg0Loc < a.NodeCount then
                        let mutable candLoc = arg0Loc
                        // Unwrap parens
                        while candLoc >= 0 && candLoc < a.NodeCount && byte (a.Nodes.[candLoc].Header &&& 0xFF) = NodeKind.ExprParen do
                            candLoc <- a.Nodes.[candLoc].Left
                        if candLoc >= 0 && candLoc < a.NodeCount then
                            let cn = a.Nodes.[candLoc]
                            let ck = byte (cn.Header &&& 0xFF)
                            if ck = NodeKind.ExprLambda then
                                fnTgtG <- baseId + candLoc
                            elif ck = NodeKind.ExprApp && cn.Right >= 0 && cn.Right < a.NodeCount then
                                // e.g. `FnPtr.ofFunction fn`
                                let t = rev.RefTarget.[baseId + cn.Right]
                                if t >= 0 && t < sn then fnTgtG <- t
                            else
                                let t = rev.RefTarget.[baseId + candLoc]
                                if t >= 0 && t < sn then fnTgtG <- t
                    match op with
                    | PhgReactiveOpKind.SignalCreate
                    | PhgReactiveOpKind.AsyncCreate
                    | PhgReactiveOpKind.StoreCreate     -> sigCnt <- sigCnt + 1
                    | PhgReactiveOpKind.MemoCreate
                    | PhgReactiveOpKind.MemoCreateOn
                    | PhgReactiveOpKind.BoundaryCreate
                    | PhgReactiveOpKind.MemoTableCreate -> memoCnt <- memoCnt + 1
                    | PhgReactiveOpKind.EffectCreate
                    | PhgReactiveOpKind.EffectCreateOn
                    | PhgReactiveOpKind.EffectCreateWithCleanup
                    | PhgReactiveOpKind.StoreSubscribe  -> effCnt <- effCnt + 1
                    | PhgReactiveOpKind.OwnerCreateRoot -> rootCnt <- rootCnt + 1
                    | _ -> ()
                    sites.Add(PhgReactiveSite(g, bindG, fnTgtG, rKind, op, 0, 0uy))

    if isNull sites || sites.Count = 0 then
        PhgReactiveStore.Empty
    else
        // Pass 2: build lookup maps `bindingG -> siteIdx` (for Signal/Memo bindings) and `fnBindingG -> siteIdx` (for Memo/Effect body functions)
        let siteArr = sites.ToArray()
        let siteCount = siteArr.Length
        let defToSite = Dictionary<int, int>(siteCount)
        let fnToSite = Dictionary<int, int>(siteCount)
        for i = 0 to siteCount - 1 do
            let s = siteArr.[i]
            if s.ReactiveKind = RanvierNodeKind.Signal || s.ReactiveKind = RanvierNodeKind.Memo then
                if s.BindingNodeG >= 0 then
                    defToSite.[s.BindingNodeG] <- i
                    // Also map the binding's head pattern node (what `RefTarget` points to!)
                    let bf = int rev.NodeFile.[s.BindingNodeG]
                    let ba = arenas.[bf]
                    let bn = ba.Nodes.[rev.SyntaxOrigin.[s.BindingNodeG]]
                    if bn.Right >= 1 then
                        let patLoc = ba.Extra.[bn.Left]
                        if patLoc >= 0 && patLoc < ba.NodeCount then
                            defToSite.[rev.FileNodeBases.[bf] + patLoc] <- i
            if s.ReactiveKind = RanvierNodeKind.Memo || s.ReactiveKind = RanvierNodeKind.Effect then
                if s.FnTargetG >= 0 then
                    fnToSite.[s.FnTargetG] <- i
                    let p = rev.Parent.[s.FnTargetG]
                    if p >= 0 && p < sn && rev.NodeKind.[p] = NodeKind.Binding then
                        fnToSite.[p] <- i

        // Pass 3: discover static `Source -> Observer` dependency edges from `Signal.get`/`Memo.get`/`Store.state` AND `incremental { let! ... }`
        let depEdges = ResizeArray<PhgReactiveDepEdge>(16)
        for i = 0 to siteCount - 1 do
            let s = siteArr.[i]
            if s.OpKind = PhgReactiveOpKind.SignalGet || s.OpKind = PhgReactiveOpKind.MemoGet ||
               s.OpKind = PhgReactiveOpKind.AsyncGet || s.OpKind = PhgReactiveOpKind.BoundaryGet ||
               s.OpKind = PhgReactiveOpKind.MemoTableGet || s.OpKind = PhgReactiveOpKind.StoreState then
                let encFn = findEnclosingFnBinding arenas rev s.SiteNodeG
                if encFn >= 0 then
                    match fnToSite.TryGetValue(encFn) with
                    | true, obsSiteIdx ->
                        // Find the target Signal/Memo/AsyncSource/Boundary/MemoTable binding passed as arg0
                        let f = int rev.NodeFile.[s.SiteNodeG]
                        let a = arenas.[f]
                        let mutable appLoc = rev.SyntaxOrigin.[s.SiteNodeG]
                        // Unwind 2-arg reads like `MemoTable.get tbl key` so arg0Loc = `tbl`
                        let mutable argLoc = a.Nodes.[appLoc].Right
                        let mutable curL = a.Nodes.[appLoc].Left
                        let mutable uw = 0
                        while curL >= 0 && curL < a.NodeCount && byte (a.Nodes.[curL].Header &&& 0xFF) = NodeKind.ExprApp && uw < 4 do
                            argLoc <- a.Nodes.[curL].Right
                            curL <- a.Nodes.[curL].Left
                            uw <- uw + 1
                        if argLoc >= 0 && argLoc < a.NodeCount then
                            let tgtDef = rev.RefTarget.[rev.FileNodeBases.[f] + argLoc]
                            if tgtDef >= 0 then
                                match defToSite.TryGetValue(tgtDef) with
                                | true, srcSiteIdx ->
                                    depEdges.Add(PhgReactiveDepEdge(srcSiteIdx, obsSiteIdx, s.SiteNodeG))
                                | _ -> ()
                    | _ -> ()
            elif s.OpKind = PhgReactiveOpKind.IncrementalComp then
                let f = int rev.NodeFile.[s.SiteNodeG]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let fileEnd = baseId + a.NodeCount
                for scanG = baseId to fileEnd - 1 do
                    if rev.NodeKind.[scanG] = NodeKind.ExprLetBang then
                        let mutable p = rev.Parent.[scanG]
                        let mutable owned = false
                        let mutable hops = 0
                        while p >= 0 && p < sn && hops < 64 && not owned do
                            if p = s.SiteNodeG then owned <- true
                            elif rev.NodeKind.[p] = NodeKind.ExprCompExpr then hops <- 64
                            p <- rev.Parent.[p]
                            hops <- hops + 1
                        if owned then
                            let lbn = a.Nodes.[rev.SyntaxOrigin.[scanG]]
                            let bindCnt = max 0 (lbn.Right - 1)
                            for bi = 0 to bindCnt - 1 do
                                let bLoc = a.Extra.[lbn.Left + bi]
                                if bLoc >= 0 && bLoc < a.NodeCount then
                                    let bn = a.Nodes.[bLoc]
                                    if byte (bn.Header &&& 0xFF) = NodeKind.Binding && bn.Right >= 2 then
                                        let rhsLoc = a.Extra.[bn.Left + 1]
                                        if rhsLoc >= 0 && rhsLoc < a.NodeCount then
                                            let tgtDef = rev.RefTarget.[baseId + rhsLoc]
                                            if tgtDef >= 0 then
                                                match defToSite.TryGetValue(tgtDef) with
                                                | true, srcSiteIdx ->
                                                    depEdges.Add(PhgReactiveDepEdge(srcSiteIdx, i, baseId + rhsLoc))
                                                | _ -> ()

        let edgeArr = depEdges.ToArray()
        let cycleCount = computeStaticTopology siteArr siteCount edgeArr edgeArr.Length

        // Pass 4: report compile-time `CCS8430` error on any statically cyclic Memo/Incremental dependency!
        if cycleCount > 0 then
            for i = 0 to siteCount - 1 do
                let s = siteArr.[i]
                if s.HasCycle && s.ReactiveKind = RanvierNodeKind.Memo then
                    let f = int rev.NodeFile.[s.SiteNodeG]
                    let loc = rev.SyntaxOrigin.[s.SiteNodeG]
                    ws.AddDiag(CompilerDiagCode.ReactiveStaticCycle, CompilerSeverity.Error, f, loc, i)

        PhgReactiveStore(siteArr, siteCount, edgeArr, edgeArr.Length, cycleCount, sigCnt, memoCnt, effCnt, rootCnt)
