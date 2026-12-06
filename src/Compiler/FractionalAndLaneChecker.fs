module ClefCompilerService.FractionalAndLaneChecker

open System
open System.Collections.Generic
open System.Runtime.CompilerServices
open ClefArena.SyntaxKinds
open Fidelity.PHG.GeneratedAccessLattice
open Fidelity.PHG.PhgCsrGraph
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgBehavioralStores
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private spanEq (s: ReadOnlySpan<byte>) (lit: string) : bool =
    if s.Length <> lit.Length then false
    else
        let mutable ok = true
        let mutable i = 0
        while i < s.Length && ok do
            if s.[i] <> byte lit.[i] then ok <- false
            i <- i + 1
        ok

let private isInsideSubtree (par: int[]) (sn: int) (nodeG: int) (ancestorG: int) : bool =
    if ancestorG < 0 || ancestorG >= sn then false
    else
        let mutable cur = nodeG
        let mutable hops = 0
        let mutable found = false
        while cur >= 0 && cur < sn && hops < 128 && not found do
            if cur = ancestorG then found <- true
            else
                cur <- par.[cur]
                hops <- hops + 1
        found

let private isDisposeCall (arenas: ParseArena[]) (rev: PhgRevision) (appG: int) : bool =
    let f = int rev.NodeFile.[appG]
    let a = arenas.[f]
    let n = a.Nodes.[rev.SyntaxOrigin.[appG]]
    let baseId = rev.FileNodeBases.[f]
    let mutable cur = if n.Left >= 0 && n.Left < a.NodeCount then baseId + n.Left else -1
    let mutable hops = 0
    while cur >= 0 && cur < rev.SyntaxNodeCount && rev.NodeKind.[cur] = NodeKind.ExprApp && hops < 8 do
        let cf = int rev.NodeFile.[cur]
        let ca = arenas.[cf]
        let cn = ca.Nodes.[rev.SyntaxOrigin.[cur]]
        cur <- if cn.Left >= 0 && cn.Left < ca.NodeCount then rev.FileNodeBases.[cf] + cn.Left else -1
        hops <- hops + 1
    if cur < 0 || cur >= rev.SyntaxNodeCount then false
    else
        let hf = int rev.NodeFile.[cur]
        let ha = arenas.[hf]
        let hn = ha.Nodes.[rev.SyntaxOrigin.[cur]]
        let checkTok (tokIdx: int) : bool =
            if tokIdx >= 0 && tokIdx < ha.TokenCount then
                let sp = ha.TokenSpan(tokIdx)
                spanEq sp "dispose" || spanEq sp "free" || spanEq sp "release" || spanEq sp "close"
            else false
        match rev.NodeKind.[cur] with
        | NodeKind.ExprIdent -> checkTok hn.Token
        | NodeKind.ExprLongIdent when hn.Right >= 1 ->
            checkTok ha.Extra.[hn.Left + hn.Right - 1]
        | NodeKind.ExprDotGet -> checkTok hn.Right
        | _ -> false

/// Check if an expression returns `targetBindG` directly (or via local alias/match/check/tuple/record/list/array) as the final value of a `use`/`use!` body.
let rec private exprReturnsBinding (arenas: ParseArena[]) (rev: PhgRevision) (exprG: int) (targetBindG: int) (depth: int) : bool =
    if depth > 24 || exprG < 0 || exprG >= rev.SyntaxNodeCount then false
    else
        let sn = rev.SyntaxNodeCount
        let f = int rev.NodeFile.[exprG]
        let a = arenas.[f]
        let n = a.Nodes.[rev.SyntaxOrigin.[exprG]]
        let baseId = rev.FileNodeBases.[f]
        match rev.NodeKind.[exprG] with
        | NodeKind.ExprIdent | NodeKind.ExprLongIdent -> rev.RefTarget.[exprG] = targetBindG
        | NodeKind.ExprParen | NodeKind.ExprTyped ->
            exprReturnsBinding arenas rev (baseId + n.Left) targetBindG (depth + 1)
        | NodeKind.ExprSeq ->
            let leftElseEscapes =
                if n.Left >= 0 && n.Left < a.NodeCount && byte (a.Nodes.[n.Left].Header &&& 0xFF) = NodeKind.ExprCheck then
                    let chkElse = a.Nodes.[n.Left].Right
                    chkElse >= 0 && exprReturnsBinding arenas rev (baseId + chkElse) targetBindG (depth + 1)
                else false
            leftElseEscapes || exprReturnsBinding arenas rev (baseId + n.Right) targetBindG (depth + 1)
        | NodeKind.ExprCheck ->
            n.Right >= 0 && exprReturnsBinding arenas rev (baseId + n.Right) targetBindG (depth + 1)
        | NodeKind.ExprLetOrUse | NodeKind.ExprLetBang when n.Right >= 1 ->
            let bodyL = a.Extra.[n.Left + n.Right - 1]
            if bodyL < 0 then false
            else
                let bodyG = baseId + bodyL
                if exprReturnsBinding arenas rev bodyG targetBindG (depth + 1) then true
                else
                    // Track local alias `let alias = r in alias`
                    let mutable aliasEscaped = false
                    for bi = 0 to n.Right - 2 do
                        if not aliasEscaped then
                            let bL = a.Extra.[n.Left + bi]
                            if bL >= 0 && bL < a.NodeCount && byte (a.Nodes.[bL].Header &&& 0xFF) = NodeKind.Binding then
                                let bn = a.Nodes.[bL]
                                if bn.Right >= 2 && a.Extra.[bn.Left + 1] >= 0 then
                                    let rhsG = baseId + a.Extra.[bn.Left + 1]
                                    if exprReturnsBinding arenas rev rhsG targetBindG (depth + 1) then
                                        let aliasBindG = baseId + bL
                                        if exprReturnsBinding arenas rev bodyG aliasBindG (depth + 1) then
                                            aliasEscaped <- true
                                        else
                                            let hpL = a.Extra.[bn.Left]
                                            if hpL >= 0 && exprReturnsBinding arenas rev bodyG (baseId + hpL) (depth + 1) then
                                                aliasEscaped <- true
                    aliasEscaped
        | NodeKind.ExprIf when n.Right >= 2 ->
            let thenL = a.Extra.[n.Left + 1]
            let elseL = if n.Right >= 3 then a.Extra.[n.Left + 2] else -1
            (thenL >= 0 && exprReturnsBinding arenas rev (baseId + thenL) targetBindG (depth + 1)) ||
            (elseL >= 0 && exprReturnsBinding arenas rev (baseId + elseL) targetBindG (depth + 1))
        | NodeKind.ExprMatch ->
            let clausesL = n.Right
            if clausesL >= 0 && clausesL < a.NodeCount then
                let cn = a.Nodes.[clausesL]
                let mutable hit = false
                for ci = 0 to cn.Right - 1 do
                    if not hit then
                        let clL = a.Extra.[cn.Left + ci]
                        if clL >= 0 && clL < a.NodeCount then
                            let cln = a.Nodes.[clL]
                            if cln.Right >= 3 && a.Extra.[cln.Left + 2] >= 0 then
                                if exprReturnsBinding arenas rev (baseId + a.Extra.[cln.Left + 2]) targetBindG (depth + 1) then
                                    hit <- true
                hit
            else false
        | NodeKind.ExprRecordField ->
            n.Right >= 0 && exprReturnsBinding arenas rev (baseId + n.Right) targetBindG (depth + 1)
        | NodeKind.ExprTuple | NodeKind.ExprList | NodeKind.ExprArray | NodeKind.ExprRecord | NodeKind.ExprAnonRecd ->
            let mutable hit = false
            for i = 0 to n.Right - 1 do
                let el = a.Extra.[n.Left + i]
                if el >= 0 && exprReturnsBinding arenas rev (baseId + el) targetBindG (depth + 1) then hit <- true
            hit
        | _ -> false

let private isWriteToBinding (arenas: ParseArena[]) (rev: PhgRevision) (refG: int) : bool =
    let sn = rev.SyntaxNodeCount
    let par = rev.Parent
    let nk = rev.NodeKind
    let pG = par.[refG]
    if pG >= 0 && pG < sn then
        let pf = int rev.NodeFile.[pG]
        let pa = arenas.[pf]
        let pn = pa.Nodes.[rev.SyntaxOrigin.[pG]]
        let pBase = rev.FileNodeBases.[pf]
        match nk.[pG] with
        | NodeKind.ExprSet | NodeKind.ExprLongIdentSet when pBase + pn.Left = refG -> true
        | NodeKind.ExprIndexGet when pBase + pn.Left = refG ->
            let gp = par.[pG]
            gp >= 0 && gp < sn && (nk.[gp] = NodeKind.ExprSet || nk.[gp] = NodeKind.ExprIndexSet) &&
            (let gf = int rev.NodeFile.[gp] in rev.FileNodeBases.[gf] + arenas.[gf].Nodes.[rev.SyntaxOrigin.[gp]].Left = pG)
        | NodeKind.ExprIndexSet when pBase + pn.Left = refG -> true
        | NodeKind.ExprDotGet when pBase + pn.Left = refG ->
            let gp = par.[pG]
            gp >= 0 && gp < sn && (nk.[gp] = NodeKind.ExprSet || nk.[gp] = NodeKind.ExprDotSet) &&
            (let gf = int rev.NodeFile.[gp] in rev.FileNodeBases.[gf] + arenas.[gf].Nodes.[rev.SyntaxOrigin.[gp]].Left = pG)
        | NodeKind.ExprDotSet when pBase + pn.Left = refG -> true
        | NodeKind.ExprApp ->
            // Check `Array.set buf i v` or `dispose buf`
            let gp = par.[pG]
            let outerApp =
                let mutable cur = pG
                let mutable hops = 0
                while par.[cur] >= 0 && par.[cur] < sn && nk.[par.[cur]] = NodeKind.ExprApp && hops < 4 do
                    cur <- par.[cur]
                    hops <- hops + 1
                cur
            if isDisposeCall arenas rev outerApp then true
            else
                // Check if outerApp head is `Array.set` / `View.set`
                let mutable head = outerApp
                let mutable hh = 0
                while head >= 0 && head < sn && nk.[head] = NodeKind.ExprApp && hh < 6 do
                    let hf = int rev.NodeFile.[head]
                    head <- rev.FileNodeBases.[hf] + arenas.[hf].Nodes.[rev.SyntaxOrigin.[head]].Left
                    hh <- hh + 1
                if head >= 0 && head < sn && nk.[head] = NodeKind.ExprLongIdent then
                    let hf = int rev.NodeFile.[head]
                    let ha = arenas.[hf]
                    let hn = ha.Nodes.[rev.SyntaxOrigin.[head]]
                    if hn.Right >= 2 then
                        let opTok = ha.Extra.[hn.Left + hn.Right - 1]
                        if opTok >= 0 && opTok < ha.TokenCount && spanEq (ha.TokenSpan(opTok)) "set" then true
                        else false
                    else false
                else false
        | _ -> false
    else false

let private isInsideLambdaWithin (par: int[]) (nk: byte[]) (sn: int) (nodeG: int) (armRootG: int) : bool =
    let mutable cur = par.[nodeG]
    let mutable hops = 0
    let mutable hitLambda = false
    while cur >= 0 && cur < sn && cur <> armRootG && hops < 64 do
        if nk.[cur] = NodeKind.ExprLambda then hitLambda <- true
        cur <- par.[cur]
        hops <- hops + 1
    hitLambda

let private hasDeclAttr (arenas: ParseArena[]) (rev: PhgRevision) (bindG: int) (attrName: byte[]) : bool =
    let f = int rev.NodeFile.[bindG]
    let a = arenas.[f]
    let n = a.Nodes.[rev.SyntaxOrigin.[bindG]]
    let nk = rev.NodeKind.[bindG]
    let direct =
        if nk = NodeKind.Binding && n.Right >= 4 then
            let attrsId = a.Extra.[n.Left + 3]
            attrsId >= 0 && hasAttributeName &a attrsId attrName
        else false
    if direct then true
    else
        // Also check anonymous-module first-decl attributes (`Module.Extra.[1]`)
        let pG = rev.Parent.[bindG]
        let declG = if pG >= 0 && pG < rev.SyntaxNodeCount && rev.NodeKind.[pG] = NodeKind.LetDecl then pG else bindG
        let mG = if declG >= 0 && declG < rev.SyntaxNodeCount then rev.Parent.[declG] else -1
        if mG >= 0 && mG < rev.SyntaxNodeCount && rev.NodeKind.[mG] = NodeKind.Module then
            let mn = a.Nodes.[rev.SyntaxOrigin.[mG]]
            let declLoc = rev.SyntaxOrigin.[declG]
            if mn.Right >= 3 && a.Extra.[mn.Left + 2] = declLoc then
                let fbAttrs = a.Extra.[mn.Left + 1]
                fbAttrs >= 0 && hasAttributeName &a fbAttrs attrName
            else false
        else false

/// Stage 1: Boyland Fractional Permissions (`use`/`use!` + `and!`, `QF_LRA`) & Three-Lane Classification
/// (`spec/fractional-permissions.md`, `FractionalPermissions.v`).
let check (ws: CompilerWorkspace) (arenas: ParseArena[]) (rev: PhgRevision) : unit =
    let sn = rev.SyntaxNodeCount
    if sn <= 0 then ()
    else
        let revWs = ws.RevWs
        let nk = revWs.NodeKind
        let nf = revWs.NodeFile
        let so = revWs.SyntaxOrigin
        let par = revWs.Parent
        let refT = revWs.RefTarget
        let ar = revWs.AccessRegions
        let frac = revWs.Fractional
        let obligations = revWs.Obligations

        // AVX2 vectorized fast optionality pre-scan: zero allocation if no `use`, `and!`, CE, or lane-attributed binding exists.
        ws.EnsurePassScratch(sn)
        let simdIdx = ws.SimdScratch
        let mutable needsFracPass =
            SimdScan.anyKind4 nk sn NodeKind.ExprAndBang NodeKind.ExprCompExpr NodeKind.ExprLetBang NodeKind.ExprAndBang
        if not needsFracPass then
            let letCnt = SimdScan.collectKind nk sn NodeKind.ExprLetOrUse simdIdx
            let mutable li = 0
            while li < letCnt && not needsFracPass do
                let g = simdIdx.[li]
                let f = int nf.[g]
                let flags = byte ((arenas.[f].Nodes.[so.[g]].Header >>> 8) &&& 0xFF)
                if (flags &&& 2uy) <> 0uy then needsFracPass <- true
                li <- li + 1
        if not needsFracPass then
            let bindCnt = SimdScan.collectKind nk sn NodeKind.Binding simdIdx
            let mutable bi = 0
            while bi < bindCnt && not needsFracPass do
                let g = simdIdx.[bi]
                if hasDeclAttr arenas rev g "InetLane"B || hasDeclAttr arenas rev g "TensorLane"B then
                    needsFracPass <- true
                bi <- bi + 1

        if not needsFracPass then
            frac.Reset()
        else
            frac.Reset()
            frac.Prepare(sn)
            let diagReported = ws.PassBool0
            Array.Clear(diagReported, 0, sn)
            let reportDiag (g: int) (code: int) =
                if g >= 0 && g < sn && not diagReported.[g] then
                    diagReported.[g] <- true
                    ws.AddDiag(code, CompilerSeverity.Error, int nf.[g], so.[g], 0)

            // ----------------------------------------------------------------
            // 1. Identify all owned `use` / `use!` resource bindings (share = 1/1)
            // ----------------------------------------------------------------
            let isUseResource = ws.PassBool1
            Array.Clear(isUseResource, 0, sn)
            let canonUseBind = ws.PassInt0
            Array.Fill(canonUseBind, -1, 0, sn)
            let useOwnerLetNode = ws.PassInt1
            Array.Fill(useOwnerLetNode, -1, 0, sn)
            let useResources = ws.PassList0
            useResources.Clear()

            let letOrBangCnt = SimdScan.collectKind2 nk sn NodeKind.ExprLetOrUse NodeKind.ExprLetBang simdIdx
            for lbi = 0 to letOrBangCnt - 1 do
                let g = simdIdx.[lbi]
                let f = int nf.[g]
                let a = arenas.[f]
                let n = a.Nodes.[so.[g]]
                let flags = byte ((n.Header >>> 8) &&& 0xFF)
                let isUse = (flags &&& 2uy) <> 0uy
                if isUse && n.Right >= 2 then
                    let baseId = rev.FileNodeBases.[f]
                    let bindCount = n.Right - 1
                    for bi = 0 to bindCount - 1 do
                        let rawB = a.Extra.[n.Left + bi]
                        let actualB =
                            if rawB >= 0 && rawB < a.NodeCount && byte (a.Nodes.[rawB].Header &&& 0xFF) = NodeKind.ExprAndBang then
                                a.Nodes.[rawB].Left
                            else rawB
                        if actualB >= 0 && actualB < a.NodeCount then
                            let bindG = baseId + actualB
                            if bindG >= 0 && bindG < sn && not isUseResource.[bindG] then
                                isUseResource.[bindG] <- true
                                canonUseBind.[bindG] <- bindG
                                useOwnerLetNode.[bindG] <- g
                                useResources.Add(bindG)
                                frac.SetShare(bindG, 1u, 1u, bindG)
                                // Also map head pattern node (PatNamed/PatLongIdent) -> canonical bindG
                                let bn = a.Nodes.[actualB]
                                if byte (bn.Header &&& 0xFF) = NodeKind.Binding && bn.Right >= 1 then
                                    let hpL = a.Extra.[bn.Left]
                                    if hpL >= 0 && hpL < a.NodeCount then
                                        let hpG = baseId + hpL
                                        if hpG >= 0 && hpG < sn then
                                            isUseResource.[hpG] <- true
                                            canonUseBind.[hpG] <- bindG

            // ----------------------------------------------------------------
            // 2. Check `let! ... and! ...` fractional splits & joins (`QF_LRA`)
            // ----------------------------------------------------------------
            let hasFracErrorOnNode = ws.PassBool2
            Array.Clear(hasFracErrorOnNode, 0, sn)

            let letBangCnt = SimdScan.collectKind nk sn NodeKind.ExprLetBang simdIdx
            for lbi = 0 to letBangCnt - 1 do
                let g = simdIdx.[lbi]
                if true then
                    let f = int nf.[g]
                    let a = arenas.[f]
                    let n = a.Nodes.[so.[g]]
                    let baseId = rev.FileNodeBases.[f]
                    let bindCount = n.Right - 1
                    if bindCount >= 2 then
                        let mutable hasAndBang = false
                        for bi = 1 to bindCount - 1 do
                            let rawB = a.Extra.[n.Left + bi]
                            if rawB >= 0 && rawB < a.NodeCount && byte (a.Nodes.[rawB].Header &&& 0xFF) = NodeKind.ExprAndBang then
                                hasAndBang <- true
                        if hasAndBang then
                            // Collect RHS root node for each parallel arm
                            let armRhs = Array.create bindCount -1
                            for bi = 0 to bindCount - 1 do
                                let rawB = a.Extra.[n.Left + bi]
                                let actualB =
                                    if rawB >= 0 && rawB < a.NodeCount && byte (a.Nodes.[rawB].Header &&& 0xFF) = NodeKind.ExprAndBang then
                                        a.Nodes.[rawB].Left
                                    else rawB
                                if actualB >= 0 && actualB < a.NodeCount && byte (a.Nodes.[actualB].Header &&& 0xFF) = NodeKind.Binding then
                                    let bn = a.Nodes.[actualB]
                                    if bn.Right >= 2 && a.Extra.[bn.Left + 1] >= 0 then
                                        armRhs.[bi] <- baseId + a.Extra.[bn.Left + 1]

                            let joinBodyG =
                                let bL = a.Extra.[n.Left + n.Right - 1]
                                if bL >= 0 then baseId + bL else g

                            // Track every owned resource (or WriteOnly binding) referenced across arms (file-scoped O(fileNodes)!)
                            let armTouched = Dictionary<int, int[]>()
                            let armLeaked = Dictionary<int, bool[]>()
                            let armFirstRef = Dictionary<int, int>()

                            let fileEnd = baseId + a.NodeCount
                            for r = baseId to fileEnd - 1 do
                                let rawTgt = refT.[r]
                                if rawTgt >= 0 && rawTgt < sn then
                                    let tgt = if canonUseBind.[rawTgt] >= 0 then canonUseBind.[rawTgt] else rawTgt
                                    let isTracked =
                                        isUseResource.[tgt] ||
                                        (ar.NodeCount > tgt && ar.Permitted.[tgt] = AccessMaskBits.WriteOnly)
                                    if isTracked then
                                        let mutable armIdx = -1
                                        let mutable ai = 0
                                        while ai < bindCount && armIdx < 0 do
                                            if armRhs.[ai] >= 0 && isInsideSubtree par sn r armRhs.[ai] then
                                                armIdx <- ai
                                            ai <- ai + 1
                                        if armIdx >= 0 then
                                            let touched =
                                                match armTouched.TryGetValue(tgt) with
                                                | true, arr -> arr
                                                | false, _ ->
                                                    let arr = Array.zeroCreate<int> bindCount
                                                    armTouched.[tgt] <- arr
                                                    armLeaked.[tgt] <- Array.zeroCreate<bool> bindCount
                                                    armFirstRef.[tgt] <- r
                                                    arr
                                            touched.[armIdx] <- touched.[armIdx] + 1
                                            // Record split share 1/bindCount on this reference
                                            frac.SetShare(r, 1u, uint32 bindCount, g)
                                            // Check WriteOnly split (`CCS8472`)
                                            if ar.NodeCount > tgt && ar.Permitted.[tgt] = AccessMaskBits.WriteOnly then
                                                reportDiag r CompilerDiagCode.WriteOnlySplitForbidden
                                                hasFracErrorOnNode.[g] <- true
                                            // Check mutation or disposal while holding fractional share 1/k (`CCS8470`)
                                            let isWrite =
                                                isWriteToBinding arenas rev r ||
                                                (ar.NodeCount > r && (ar.Used.[r] &&& AccessMaskBits.WriteOnly) <> 0uy)
                                            if isWrite then
                                                reportDiag r CompilerDiagCode.FractionalShareWriteForbidden
                                                hasFracErrorOnNode.[g] <- true
                                            // Check if this arm captures the resource into an escaping lambda
                                            if isInsideLambdaWithin par nk sn r armRhs.[armIdx] then
                                                armLeaked.[tgt].[armIdx] <- true

                            // Verify conservation at the join point (separate QF_LRA obligation!)
                            for kv in armTouched do
                                let resG = kv.Key
                                let touched = kv.Value
                                let leaked = armLeaked.[resG]
                                let mutable activeArms = 0
                                let mutable leakedArms = 0
                                for ai = 0 to bindCount - 1 do
                                    if touched.[ai] > 0 then
                                        activeArms <- activeArms + 1
                                        if leaked.[ai] then leakedArms <- leakedArms + 1
                                // Only resources shared across >= 2 arms OR leaked during a split generate join obligations
                                if activeArms >= 2 || leakedArms > 0 then
                                    let k = max 2 activeArms
                                    let returnedNum = max 0 (k - leakedArms)
                                    let balanced = (returnedNum = k)
                                    let st = if balanced then PhgObligationStatus.DischargedStatically else PhgObligationStatus.Violated
                                    obligations.Add(joinBodyG, PhgObligationKind.FractionalConservation, st, int64 returnedNum, int64 k, 1) |> ignore
                                    frac.AddJoin(PhgFractionalJoin(g, joinBodyG, resG, k, uint32 returnedNum, uint32 k, balanced)) |> ignore
                                    if not balanced then
                                        reportDiag armFirstRef.[resG] CompilerDiagCode.FractionalShareLeakOrImbalance
                                        hasFracErrorOnNode.[g] <- true
                                    else
                                        // Structured join restores exclusive share 1/1 on the join body
                                        frac.SetShare(joinBodyG, 1u, 1u, g)

            // ----------------------------------------------------------------
            // 3. Deterministic `use` / `use!` scope-exit verification (`CCS8471`)
            // ----------------------------------------------------------------
            for ui = 0 to useResources.Count - 1 do
                let bindG = useResources.[ui]
                let letG = useOwnerLetNode.[bindG]
                if letG >= 0 && letG < sn then
                    let lf = int nf.[letG]
                    let la = arenas.[lf]
                    let ln = la.Nodes.[so.[letG]]
                    let lBase = rev.FileNodeBases.[lf]
                    let bodyG =
                        if ln.Right >= 1 && la.Extra.[ln.Left + ln.Right - 1] >= 0 then
                            lBase + la.Extra.[ln.Left + ln.Right - 1]
                        else -1
                    let escapedByReturn =
                        bodyG >= 0 && exprReturnsBinding arenas rev bodyG bindG 0
                    let escapedByFlag =
                        revWs.EscapeClass.[bindG] = PhgEscapeClass.Returned ||
                        revWs.EscapeClass.[bindG] = PhgEscapeClass.EscapesScope
                    if escapedByReturn || escapedByFlag then
                        reportDiag bindG CompilerDiagCode.FractionalShareLeakOrImbalance
                        obligations.Add(bindG, PhgObligationKind.FractionalConservation, PhgObligationStatus.Violated, 0L, 1L, 1) |> ignore
                    else
                        frac.AddUseCleanup(bindG)
                        obligations.Add(bindG, PhgObligationKind.FractionalConservation, PhgObligationStatus.DischargedStatically, 1L, 1L, 1) |> ignore

            // ----------------------------------------------------------------
            // 4. Three-Lane Execution Classification (`DCont` / `Tensor` / `Inet`)
            // Strict O(N) zero-alloc SoA bottom-up 4-bit flag propagation + AVX2 root scan!
            //   bit 0 (1): ImpOrFfi    bit 1 (2): AndBang
            //   bit 2 (4): DenseTensor bit 3 (8): Unbalanced
            // ----------------------------------------------------------------
            let laneAcc = ws.PassInt2
            Array.Clear(laneAcc, 0, sn)
            let inline propagateLaneBits (startNode: int) (bits: int) =
                let mutable cur = startNode
                let mutable hops = 0
                while cur >= 0 && cur < sn && hops < 128 && (laneAcc.[cur] &&& bits) <> bits do
                    laneAcc.[cur] <- laneAcc.[cur] ||| bits
                    cur <- par.[cur]
                    hops <- hops + 1

            for x = 0 to sn - 1 do
                let mutable selfBits = 0
                if hasFracErrorOnNode.[x] then selfBits <- selfBits ||| 8
                let xk = nk.[x]
                if xk = NodeKind.ExprWhile || xk = NodeKind.ExprFor || xk = NodeKind.ExprForEach ||
                   xk = NodeKind.ExprSet || xk = NodeKind.ExprLongIdentSet || xk = NodeKind.ExprDotSet || xk = NodeKind.ExprIndexSet then
                    selfBits <- selfBits ||| 1
                elif xk = NodeKind.ExprAndBang then
                    selfBits <- selfBits ||| 2
                elif xk = NodeKind.ExprLongIdent then
                    let tag = revWs.IntrinsicTag.[x]
                    if tag <> 0us then
                        let modId = PhgIntrinsicTag.moduleOf tag
                        if modId = PhgIntrinsicModule.Mmio || modId = PhgIntrinsicModule.Actor || modId = PhgIntrinsicModule.Atomic then
                            selfBits <- selfBits ||| 1
                        elif modId = PhgIntrinsicModule.Array && PhgIntrinsicTag.opOf tag = PhgIntrinsicOp.MapOp then
                            selfBits <- selfBits ||| 4
                elif xk = NodeKind.Binding then
                    let xf = int nf.[x]
                    let xFlags = byte ((arenas.[xf].Nodes.[so.[x]].Header >>> 8) &&& 0xFF)
                    if (xFlags &&& 2uy) <> 0uy then
                        // Mutable binding marks strict enclosing regions (`x <> g`) as ImpOrFfi
                        propagateLaneBits par.[x] 1
                let rt = refT.[x]
                if rt >= 0 && rt < sn && nk.[rt] = NodeKind.ValDecl then
                    selfBits <- selfBits ||| 1
                if selfBits <> 0 then
                    propagateLaneBits x selfBits

            let rootCandCnt = SimdScan.collectKind2 nk sn NodeKind.ExprCompExpr NodeKind.Binding simdIdx
            for ri = 0 to rootCandCnt - 1 do
                let g = simdIdx.[ri]
                let k = nk.[g]
                let isRegionRoot =
                    k = NodeKind.ExprCompExpr ||
                    (par.[g] < 0 || nk.[par.[g]] = NodeKind.LetDecl || nk.[par.[g]] = NodeKind.Module || nk.[par.[g]] = NodeKind.File)
                if isRegionRoot then
                    let bits = laneAcc.[g]
                    let hasImpOrFfi = (bits &&& 1) <> 0
                    let hasAndBang = (bits &&& 2) <> 0
                    let hasDenseTensor = (bits &&& 4) <> 0
                    let balanced = (bits &&& 8) = 0

                    let lane =
                        if hasImpOrFfi || not balanced then PhgExecutionLane.DContSequential
                        elif hasDenseTensor then PhgExecutionLane.TensorParallel
                        elif hasAndBang then PhgExecutionLane.InetParallel
                        else PhgExecutionLane.DContSequential
                    frac.SetLane(g, lane)

                    if k = NodeKind.Binding then
                        let wantsInet = hasDeclAttr arenas rev g "InetLane"B
                        let wantsTensor = hasDeclAttr arenas rev g "TensorLane"B
                        if (wantsInet && lane <> PhgExecutionLane.InetParallel) ||
                           (wantsTensor && lane <> PhgExecutionLane.TensorParallel) then
                            reportDiag g CompilerDiagCode.SequentialLaneConstraintViolation
