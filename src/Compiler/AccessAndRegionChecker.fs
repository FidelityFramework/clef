module ClefCompilerService.AccessAndRegionChecker

open System
open System.Collections.Generic
open System.Runtime.CompilerServices
open ClefArena.SyntaxKinds
open Fidelity.PHG.GeneratedAccessLattice
open Fidelity.PHG.PhgTypeStore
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

let private unwrapPatNamedLocal (a: inref<ParseArena>) (patId: int) : int =
    let mutable cur = patId
    let mutable guard = 0
    while cur >= 0 && cur < a.NodeCount && guard < 16 do
        guard <- guard + 1
        let p = a.Nodes.[cur]
        match byte (p.Header &&& 0xFF) with
        | NodeKind.PatParen | NodeKind.PatTyped -> cur <- p.Left
        | NodeKind.PatAttrib -> cur <- p.Right
        | NodeKind.PatNamed -> guard <- 100
        | _ -> cur <- -1; guard <- 100
    cur

let private hasPatAttr (a: inref<ParseArena>) (patId: int) (target: byte[]) : bool =
    let mutable cur = patId
    let mutable guard = 0
    let mutable found = false
    while cur >= 0 && cur < a.NodeCount && guard < 16 && not found do
        guard <- guard + 1
        let p = a.Nodes.[cur]
        match byte (p.Header &&& 0xFF) with
        | NodeKind.PatParen | NodeKind.PatTyped -> cur <- p.Left
        | NodeKind.PatAttrib ->
            if hasAttributeName &a p.Left target then found <- true
            cur <- p.Right
        | _ -> guard <- 100
    found

/// Execute 2-bit Access-Kind Lattice Checking (`spec/access-kinds.md`, `AccessLattice.v`)
/// and Memory-Region Lifetime Discharge (`spec/memory-regions.md`, `MemoryRegions.v`):
///   - Transitive deep `ReadOnly` projection (`projectPermMask`): blocks nested mutable field/array writes (`CCS8020`)
///   - `WriteOnly` (`outref`, `WriteOnlyView`, `[<WriteOnly>]`) read rejection (`CCS8021`) while allowing pure forwarding
///   - Option 3 explicit permission conversions (`canConvertMask`): rejects widening/switching (`CCS8022`)
///   - Target region reachability (`CCS8030` on `TargetSubstrate.Jsir` for `Arena`/`Mmio`/`Region`)
///   - Scope-depth region lifetime discharge & stack/arena view escape rejection (`CCS8031`)
let check (ws: CompilerWorkspace) (arenas: ParseArena[]) (platform: PlatformProfile) (rev: PhgRevision) : unit =
    let sn = rev.SyntaxNodeCount
    if sn <= 0 then ()
    else
        let revWs = ws.RevWs
        let ar = revWs.AccessRegions
        ar.Prepare(sn)
        let perm = ar.Permitted
        let used = ar.Used
        let regK = ar.RegionKind
        let scDepth = ar.ScopeDepth
        let backDepth = ar.BackingScopeDepth

        let nk = revWs.NodeKind
        let nf = revWs.NodeFile
        let so = revWs.SyntaxOrigin
        let par = revWs.Parent
        let refT = revWs.RefTarget
        let nodeTy = revWs.NodeType
        let ts = rev.Types
        let obligations = revWs.Obligations

        let safeFindTy (tyId: int) : int =
            if tyId >= 0 && tyId < ts.Count then ts.Find(tyId) else -1

        ws.EnsurePassScratch(sn)
        let simdIdx = ws.SimdScratch

        let diagReported = ws.PassBool0
        Array.Clear(diagReported, 0, sn)
        let reportDiag (g: int) (code: int) =
            if g >= 0 && g < sn && not diagReported.[g] then
                diagReported.[g] <- true
                ws.AddDiag(code, CompilerSeverity.Error, int nf.[g], so.[g], 0)

        let callArgBuf = ws.PassCallArgBuf
        let tryDecomposeApp (appG: int) : struct (bool * int * int) =
            let pG = par.[appG]
            let isOuter =
                if pG >= 0 && pG < sn && nk.[pG] = NodeKind.ExprApp then
                    let pf = int nf.[pG]
                    let pa = arenas.[pf]
                    let pn = pa.Nodes.[so.[pG]]
                    rev.FileNodeBases.[pf] + pn.Left <> appG
                else true
            if not isOuter then struct (false, -1, 0)
            else
                let mutable cur = appG
                let mutable cnt = 0
                while cur >= 0 && cur < sn && nk.[cur] = NodeKind.ExprApp && cnt < callArgBuf.Length do
                    let f = int nf.[cur]
                    let a = arenas.[f]
                    let n = a.Nodes.[so.[cur]]
                    let baseId = rev.FileNodeBases.[f]
                    callArgBuf.[cnt] <- if n.Right >= 0 && n.Right < a.NodeCount then baseId + n.Right else -1
                    cnt <- cnt + 1
                    cur <- if n.Left >= 0 && n.Left < a.NodeCount then baseId + n.Left else -1
                let mutable l = 0
                let mutable r = cnt - 1
                while l < r do
                    let tmp = callArgBuf.[l]
                    callArgBuf.[l] <- callArgBuf.[r]
                    callArgBuf.[r] <- tmp
                    l <- l + 1; r <- r - 1
                struct (cnt > 0 && cur >= 0 && cur < sn, cur, cnt)

        let tryGetQualOp (headG: int) : struct (bool * int * int * int) =
            if headG < 0 || headG >= sn then struct (false, -1, -1, -1)
            else
                let f = int nf.[headG]
                let a = arenas.[f]
                let hn = a.Nodes.[so.[headG]]
                match nk.[headG] with
                | NodeKind.ExprLongIdent when hn.Right >= 2 ->
                    let mTok = a.Extra.[hn.Left + hn.Right - 2]
                    let oTok = a.Extra.[hn.Left + hn.Right - 1]
                    if mTok >= 0 && mTok < a.TokenCount && oTok >= 0 && oTok < a.TokenCount then
                        struct (true, f, mTok, oTok)
                    else struct (false, -1, -1, -1)
                | NodeKind.ExprDotGet when hn.Left >= 0 && hn.Left < a.NodeCount && hn.Right >= 0 && hn.Right < a.TokenCount ->
                    let ln = a.Nodes.[hn.Left]
                    if byte (ln.Header &&& 0xFF) = NodeKind.ExprIdent && ln.Token >= 0 && ln.Token < a.TokenCount then
                        struct (true, f, ln.Token, hn.Right)
                    else struct (false, -1, -1, -1)
                | _ -> struct (false, -1, -1, -1)

        // --------------------------------------------------------------------
        // 1. Pre-scan lexical scope depths (O(1)/node top-down), record mutable fields, and function metadata (AVX2 SimdScan!)
        // --------------------------------------------------------------------
        let mutableFields = ws.PassDictStrBool0
        mutableFields.Clear()
        let isMutableBinding = ws.PassBool1
        Array.Clear(isMutableBinding, 0, sn)
        let isExplicitReadOnly = ws.PassBool2
        Array.Clear(isExplicitReadOnly, 0, sn)
        let isExplicitWriteOnly = ws.PassBool3
        Array.Clear(isExplicitWriteOnly, 0, sn)
        let fnParamStart = ws.PassInt0
        Array.Clear(fnParamStart, 0, sn)
        let fnParamCount = ws.PassInt1
        Array.Clear(fnParamCount, 0, sn)
        let fnBodyNode = ws.PassInt2
        Array.Fill(fnBodyNode, -1, 0, sn)
        let fnParams = ws.PassList0
        fnParams.Clear()

        // Reverse top-down scope-depth pass: in postorder arenas parent > child, so O(1)/node!
        // Fallback loop handles any non-postorder edge safely.
        Array.Clear(scDepth, 0, sn)
        for g = sn - 1 downto 0 do
            let p = par.[g]
            if p > g && p < sn then
                let pk = nk.[p]
                let inc =
                    if pk = NodeKind.Binding || pk = NodeKind.ExprLambda || pk = NodeKind.ExprMatchLambda ||
                       pk = NodeKind.ExprLetOrUse || pk = NodeKind.ExprFor || pk = NodeKind.ExprWhile then 1us
                    else 0us
                let d = uint32 scDepth.[p] + uint32 inc
                scDepth.[g] <- uint16 (if d > 65535u then 65535u else d)
            elif p >= 0 && p < g then
                let mutable d = 0
                let mutable cp = p
                let mutable hops = 0
                while cp >= 0 && cp < sn && hops < 64 do
                    match nk.[cp] with
                    | NodeKind.Binding | NodeKind.ExprLambda | NodeKind.ExprMatchLambda
                    | NodeKind.ExprLetOrUse | NodeKind.ExprFor | NodeKind.ExprWhile -> d <- d + 1
                    | _ -> ()
                    cp <- par.[cp]
                    hops <- hops + 1
                scDepth.[g] <- uint16 (min 65535 d)

        let metaCnt = SimdScan.collectKind3 nk sn NodeKind.RecordField NodeKind.ValDecl NodeKind.Binding simdIdx
        for mi = 0 to metaCnt - 1 do
            let g = simdIdx.[mi]
            let f = int nf.[g]
            let a = &arenas.[f]
            let baseId = rev.FileNodeBases.[f]
            let n = a.Nodes.[so.[g]]
            match nk.[g] with
            | NodeKind.RecordField ->
                let pG = par.[g]
                if pG >= 0 && pG < sn then
                    let pTy = safeFindTy nodeTy.[pG]
                    if pTy >= 0 && ts.Kinds.[pTy] = PhgTypeKind.Record then
                        let fTok = n.Header >>> 16
                        if fTok >= 0 && fTok < a.TokenCount then
                            let isMutF = (byte ((n.Header >>> 8) &&& 0xFF) &&& 1uy) <> 0uy
                            let fName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(fTok))
                            mutableFields.[$"{ts.Data0.[pTy]}:{fName}"] <- isMutF
            | NodeKind.ValDecl when (byte ((n.Header >>> 8) &&& 0xFF) &&& 64uy) <> 0uy && n.Right >= 4 ->
                let headPat = a.Extra.[n.Left]
                if headPat >= 0 && headPat < a.NodeCount then
                    let pn = a.Nodes.[headPat]
                    let pk = byte (pn.Header &&& 0xFF)
                    let pfl = byte ((pn.Header >>> 8) &&& 0xFF)
                    if pk = NodeKind.PatLongIdent && (pfl = 1uy || pfl = 2uy) && pn.Right >= 2 then
                        let pCnt = pn.Right - 1
                        let pSt = fnParams.Count
                        for j = 0 to pCnt - 1 do
                            let outerP = a.Extra.[pn.Left + 1 + j]
                            let pLoc = unwrapPatNamedLocal &arenas.[f] outerP
                            let pG = if pLoc >= 0 then baseId + pLoc else -1
                            fnParams.Add(pG)
                            if pG >= 0 && pG < sn then
                                if hasPatAttr &arenas.[f] outerP "ReadOnly"B then isExplicitReadOnly.[pG] <- true
                                if hasPatAttr &arenas.[f] outerP "WriteOnly"B then isExplicitWriteOnly.[pG] <- true
                        fnParamStart.[g] <- pSt
                        fnParamCount.[g] <- pCnt
                        fnBodyNode.[g] <- -1
            | NodeKind.Binding ->
                let isMut = (byte ((n.Header >>> 8) &&& 0xFF) &&& 2uy) <> 0uy
                if isMut then isMutableBinding.[g] <- true
                if n.Right >= 4 then
                    let attrsId = a.Extra.[n.Left + 3]
                    if hasAttributeName &arenas.[f] attrsId "ReadOnly"B then isExplicitReadOnly.[g] <- true
                    if hasAttributeName &arenas.[f] attrsId "WriteOnly"B then isExplicitWriteOnly.[g] <- true
                if n.Right >= 2 then
                    let headPat = a.Extra.[n.Left]
                    let rhsLoc = a.Extra.[n.Left + 1]
                    if headPat >= 0 && headPat < a.NodeCount then
                        let pn = a.Nodes.[headPat]
                        let pk = byte (pn.Header &&& 0xFF)
                        let pfl = byte ((pn.Header >>> 8) &&& 0xFF)
                        if pk = NodeKind.PatLongIdent && (pfl = 1uy || pfl = 2uy) && pn.Right >= 2 then
                            let pCnt = pn.Right - 1
                            let pSt = fnParams.Count
                            for j = 0 to pCnt - 1 do
                                let outerP = a.Extra.[pn.Left + 1 + j]
                                let pLoc = unwrapPatNamedLocal &arenas.[f] outerP
                                let pG = if pLoc >= 0 then baseId + pLoc else -1
                                fnParams.Add(pG)
                                if pG >= 0 && pG < sn then
                                    if hasPatAttr &arenas.[f] outerP "ReadOnly"B then isExplicitReadOnly.[pG] <- true
                                    if hasPatAttr &arenas.[f] outerP "WriteOnly"B then isExplicitWriteOnly.[pG] <- true
                            fnParamStart.[g] <- pSt
                            fnParamCount.[g] <- pCnt
                            fnBodyNode.[g] <- if rhsLoc >= 0 && rhsLoc < a.NodeCount then baseId + rhsLoc else -1
                        else
                            if hasPatAttr &arenas.[f] headPat "ReadOnly"B then isExplicitReadOnly.[g] <- true
                            if hasPatAttr &arenas.[f] headPat "WriteOnly"B then isExplicitWriteOnly.[g] <- true
            | _ -> ()

        // --------------------------------------------------------------------
        // 2. Intrinsic permission & region classification from type + attributes
        // --------------------------------------------------------------------
        let intrinsicPermOfType (tyId: int) : byte =
            let r = safeFindTy tyId
            if r < 0 then AccessMaskBits.ReadOnly
            else
                match ts.Kinds.[r] with
                | PhgTypeKind.ReadOnlyView | PhgTypeKind.String -> AccessMaskBits.ReadOnly
                | PhgTypeKind.ByRef ->
                    match ts.Data1.[r] with
                    | 1 -> AccessMaskBits.ReadOnly
                    | 2 -> AccessMaskBits.WriteOnly
                    | _ -> AccessMaskBits.ReadWrite
                | PhgTypeKind.View ->
                    let m = byte ts.Data1.[r]
                    if m >= 1uy && m <= 3uy then m else AccessMaskBits.ReadWrite
                | PhgTypeKind.Array | PhgTypeKind.ByteArray | PhgTypeKind.Arena | PhgTypeKind.Record ->
                    AccessMaskBits.ReadWrite
                | _ -> AccessMaskBits.ReadOnly

        let isViewOrArenaOrRefType (tyId: int) : bool =
            let r = safeFindTy tyId
            if r < 0 then false
            else
                match ts.Kinds.[r] with
                | PhgTypeKind.View | PhgTypeKind.ReadOnlyView | PhgTypeKind.Arena | PhgTypeKind.ByRef -> true
                | _ -> false

        // Seed initial permissions & regions for bindings, params, and literals
        for g = 0 to sn - 1 do
            let rTy = safeFindTy nodeTy.[g]
            if isExplicitReadOnly.[g] then
                perm.[g] <- AccessMaskBits.ReadOnly
            elif isExplicitWriteOnly.[g] then
                perm.[g] <- AccessMaskBits.WriteOnly
            elif nk.[g] = NodeKind.Binding then
                if isMutableBinding.[g] then
                    perm.[g] <- AccessMaskBits.ReadWrite
                else
                    perm.[g] <- intrinsicPermOfType nodeTy.[g]
                if scDepth.[g] = 0us then
                    regK.[g] <- if isMutableBinding.[g] || perm.[g] = AccessMaskBits.ReadWrite then PhgMemoryRegion.Sram else PhgMemoryRegion.Flash
                    backDepth.[g] <- 0us
                else
                    regK.[g] <- PhgMemoryRegion.Stack
                    backDepth.[g] <- scDepth.[g]
            elif nk.[g] = NodeKind.PatNamed then
                perm.[g] <- intrinsicPermOfType nodeTy.[g]
                // Function parameters outlive the function body (backing depth <= function scope depth)
                let fnParD = if scDepth.[g] > 0us then scDepth.[g] - 1us else 0us
                backDepth.[g] <- fnParD
                regK.[g] <- PhgMemoryRegion.Stack
            else
                perm.[g] <- intrinsicPermOfType nodeTy.[g]
                backDepth.[g] <- scDepth.[g]

            // String literals live in Flash (`ReadOnly`, depth 0)
            if nk.[g] = NodeKind.ExprConst then
                let f = int nf.[g]
                let a = arenas.[f]
                let tokIdx = a.Nodes.[so.[g]].Token
                if tokIdx >= 0 && tokIdx < a.TokenCount && a.Tokens.[tokIdx].Kind = TokKind.String then
                    perm.[g] <- AccessMaskBits.ReadOnly
                    regK.[g] <- PhgMemoryRegion.Flash
                    backDepth.[g] <- 0us
            elif nk.[g] = NodeKind.ExprArray then
                regK.[g] <- if scDepth.[g] = 0us then PhgMemoryRegion.Sram else PhgMemoryRegion.Stack
                backDepth.[g] <- scDepth.[g]

        // --------------------------------------------------------------------
        // 3. Forward Propagation of `Permitted` (`projectPermMask`), `RegionKind`,
        //    `BackingScopeDepth`, Target Reachability (`CCS8030`), and Conversions (`CCS8022`)
        // --------------------------------------------------------------------
        let mutable iter = 0
        let mutable changed = true
        while changed && iter < 6 do
            changed <- false
            for g = 0 to sn - 1 do
                let f = int nf.[g]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let n = a.Nodes.[so.[g]]
                let inline updatePerm (idx: int) (p: byte) =
                    if perm.[idx] <> p then perm.[idx] <- p; changed <- true
                let inline updateReg (idx: int) (rk: byte) (bd: uint16) =
                    if regK.[idx] <> rk || backDepth.[idx] <> bd then
                        regK.[idx] <- rk; backDepth.[idx] <- bd; changed <- true

                match nk.[g] with
                | NodeKind.ExprIdent ->
                    let d = refT.[g]
                    if d >= 0 && d < sn then
                        updatePerm g perm.[d]
                        updateReg g regK.[d] backDepth.[d]
                | NodeKind.ExprParen | NodeKind.ExprTyped | NodeKind.ExprEager ->
                    if n.Left >= 0 && n.Left < a.NodeCount then
                        let cg = baseId + n.Left
                        updatePerm g (projectPermMask perm.[cg] (intrinsicPermOfType nodeTy.[g]))
                        updateReg g regK.[cg] backDepth.[cg]
                | NodeKind.ExprAddressOf ->
                    if n.Left >= 0 && n.Left < a.NodeCount then
                        let cg = baseId + n.Left
                        updatePerm g perm.[cg]
                        updateReg g regK.[cg] backDepth.[cg]
                | NodeKind.ExprSeq ->
                    if n.Right >= 0 && n.Right < a.NodeCount then
                        let rg = baseId + n.Right
                        updatePerm g perm.[rg]
                        updateReg g regK.[rg] backDepth.[rg]
                | NodeKind.ExprLetOrUse when n.Right >= 1 ->
                    let bodyG = baseId + a.Extra.[n.Left + n.Right - 1]
                    if bodyG >= 0 && bodyG < sn then
                        updatePerm g perm.[bodyG]
                        updateReg g regK.[bodyG] backDepth.[bodyG]
                | NodeKind.Binding when n.Right >= 2 && fnParamCount.[g] = 0 ->
                    let rhsG = baseId + a.Extra.[n.Left + 1]
                    if rhsG >= 0 && rhsG < sn then
                        let ownPerm =
                            if isExplicitReadOnly.[g] then AccessMaskBits.ReadOnly
                            elif isExplicitWriteOnly.[g] then AccessMaskBits.WriteOnly
                            elif isMutableBinding.[g] then
                                // Mutable binding initialized from a view/ref still cannot widen its backing permission!
                                if isViewOrArenaOrRefType nodeTy.[rhsG] then perm.[rhsG]
                                else AccessMaskBits.ReadWrite
                            else
                                projectPermMask perm.[rhsG] (intrinsicPermOfType nodeTy.[g])
                        updatePerm g ownPerm
                        if isViewOrArenaOrRefType nodeTy.[g] || isViewOrArenaOrRefType nodeTy.[rhsG] then
                            updateReg g regK.[rhsG] backDepth.[rhsG]
                        elif regK.[rhsG] <> PhgMemoryRegion.Unassigned then
                            // Arrays/records bound in this scope take this binding's scope depth if freshly allocated
                            let effD =
                                if nk.[rhsG] = NodeKind.ExprArray || nk.[rhsG] = NodeKind.ExprApp then scDepth.[g]
                                else backDepth.[rhsG]
                            updateReg g regK.[rhsG] effD
                | NodeKind.ExprDotGet when n.Left >= 0 && n.Left < a.NodeCount && n.Right >= 0 && n.Right < a.TokenCount ->
                    // Deep transitive access projection (`AccessLattice.projectPerm`):
                    // `child.permitted = parent.permitted &&& child.intrinsic`!
                    let recG = baseId + n.Left
                    let recTy = safeFindTy nodeTy.[recG]
                    if recTy >= 0 && ts.Kinds.[recTy] = PhgTypeKind.Record then
                        let fName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(n.Right))
                        let isMutF =
                            match mutableFields.TryGetValue($"{ts.Data0.[recTy]}:{fName}") with
                            | true, m -> m
                            | false, _ -> false
                        let fldIntr =
                            if isMutF then AccessMaskBits.ReadWrite
                            else intrinsicPermOfType nodeTy.[g]
                        let eff = projectPermMask perm.[recG] fldIntr
                        updatePerm g eff
                        updateReg g regK.[recG] backDepth.[recG]
                | NodeKind.ExprLongIdent when n.Right >= 2 ->
                    let d = refT.[g]
                    if d >= 0 && d < sn then
                        let dTy = safeFindTy nodeTy.[d]
                        if dTy >= 0 && ts.Kinds.[dTy] = PhgTypeKind.Record then
                            let fldTok = a.Extra.[n.Left + n.Right - 1]
                            if fldTok >= 0 && fldTok < a.TokenCount then
                                let fName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(fldTok))
                                let isMutF =
                                    match mutableFields.TryGetValue($"{ts.Data0.[dTy]}:{fName}") with
                                    | true, m -> m
                                    | false, _ -> false
                                let fldIntr = if isMutF then AccessMaskBits.ReadWrite else intrinsicPermOfType nodeTy.[g]
                                updatePerm g (projectPermMask perm.[d] fldIntr)
                                updateReg g regK.[d] backDepth.[d]
                        else
                            updatePerm g perm.[d]
                            updateReg g regK.[d] backDepth.[d]
                | NodeKind.ExprIndexGet when n.Left >= 0 && n.Left < a.NodeCount ->
                    // Indexing through a ReadOnly container/view/array inherits ReadOnly transitively!
                    let recvG = baseId + n.Left
                    let elemIntr =
                        let rRecv = safeFindTy nodeTy.[recvG]
                        if rRecv >= 0 && (ts.Kinds.[rRecv] = PhgTypeKind.Array || ts.Kinds.[rRecv] = PhgTypeKind.ByteArray || ts.Kinds.[rRecv] = PhgTypeKind.View) then
                            AccessMaskBits.ReadWrite
                        else AccessMaskBits.ReadOnly
                    updatePerm g (projectPermMask perm.[recvG] elemIntr)
                    updateReg g regK.[recvG] backDepth.[recvG]
                | NodeKind.ExprIf when n.Right >= 3 ->
                    let tg = baseId + a.Extra.[n.Left + 1]
                    let eg = baseId + a.Extra.[n.Left + 2]
                    if tg >= 0 && tg < sn && eg >= 0 && eg < sn then
                        updatePerm g (projectPermMask perm.[tg] perm.[eg])
                        let maxD = max backDepth.[tg] backDepth.[eg]
                        let rk = if regK.[tg] <> PhgMemoryRegion.Unassigned then regK.[tg] else regK.[eg]
                        updateReg g rk maxD
                | NodeKind.ExprApp ->
                    let struct (okApp, hG, cnt) = tryDecomposeApp g
                    if okApp then
                        let struct (isQ, qf, mTok, oTok) = tryGetQualOp hG
                        if isQ then
                            let qa = arenas.[qf]
                            let ms = qa.TokenSpan(mTok)
                            let os = qa.TokenSpan(oTok)
                            // Target reachability gate (`spec/memory-regions.md`, `CCS8030` on JSIR)
                            if platform.Substrate = TargetSubstrate.Jsir &&
                               (spanEq ms "Arena" || spanEq ms "Mmio" || spanEq ms "Region") then
                                reportDiag g CompilerDiagCode.RegionUnavailableOnTarget
                            if spanEq ms "Array" && (spanEq os "zeroCreate" || spanEq os "create" || spanEq os "init" || spanEq os "copy" || spanEq os "sub") then
                                updatePerm g AccessMaskBits.ReadWrite
                                updateReg g (if scDepth.[g] = 0us then PhgMemoryRegion.Sram else PhgMemoryRegion.Stack) scDepth.[g]
                            elif spanEq ms "View" && cnt >= 1 then
                                let srcG = callArgBuf.[0]
                                if srcG >= 0 && srcG < sn then
                                    if spanEq os "ofArray" then
                                        updatePerm g (projectPermMask perm.[srcG] AccessMaskBits.ReadWrite)
                                        updateReg g regK.[srcG] backDepth.[srcG]
                                    elif spanEq os "asReadOnly" then
                                        if not (canConvertMask perm.[srcG] AccessMaskBits.ReadOnly) then
                                            reportDiag g CompilerDiagCode.AccessKindWidening
                                        updatePerm g AccessMaskBits.ReadOnly
                                        updateReg g regK.[srcG] backDepth.[srcG]
                                    elif spanEq os "asWriteOnly" then
                                        if not (canConvertMask perm.[srcG] AccessMaskBits.WriteOnly) then
                                            reportDiag g CompilerDiagCode.AccessKindWidening
                                        updatePerm g AccessMaskBits.WriteOnly
                                        updateReg g regK.[srcG] backDepth.[srcG]
                                    elif spanEq os "asReadWrite" then
                                        if not (canConvertMask perm.[srcG] AccessMaskBits.ReadWrite) then
                                            reportDiag g CompilerDiagCode.AccessKindWidening
                                        updatePerm g AccessMaskBits.ReadWrite
                                        updateReg g regK.[srcG] backDepth.[srcG]
                                    elif spanEq os "slice" then
                                        updatePerm g perm.[srcG]
                                        updateReg g regK.[srcG] backDepth.[srcG]
                            elif (spanEq ms "ReadOnlyView" || spanEq ms "BorrowedView") && cnt >= 1 then
                                let srcG = callArgBuf.[0]
                                if srcG >= 0 && srcG < sn then
                                    if spanEq os "ofArray" then
                                        if not (canConvertMask perm.[srcG] AccessMaskBits.ReadOnly) then
                                            reportDiag g CompilerDiagCode.AccessKindWidening
                                        updatePerm g AccessMaskBits.ReadOnly
                                        updateReg g regK.[srcG] backDepth.[srcG]
                                    elif spanEq os "ofString" then
                                        updatePerm g AccessMaskBits.ReadOnly
                                        updateReg g PhgMemoryRegion.Flash 0us
                                    elif spanEq os "slice" then
                                        updatePerm g AccessMaskBits.ReadOnly
                                        updateReg g regK.[srcG] backDepth.[srcG]
                            elif spanEq ms "Arena" && cnt >= 1 then
                                let srcG = callArgBuf.[0]
                                if srcG >= 0 && srcG < sn then
                                    if spanEq os "fromArray" then
                                        updatePerm g (projectPermMask perm.[srcG] AccessMaskBits.ReadWrite)
                                        updateReg g PhgMemoryRegion.Arena backDepth.[srcG]
                                    elif spanEq os "alloc" || spanEq os "allocAligned" then
                                        updatePerm g (projectPermMask perm.[srcG] AccessMaskBits.ReadWrite)
                                        updateReg g PhgMemoryRegion.Arena backDepth.[srcG]
                            elif spanEq ms "Mmio" then
                                updateReg g PhgMemoryRegion.Peripheral 0us
                | _ -> ()
            iter <- iter + 1

        // --------------------------------------------------------------------
        // 4. Backward `Used` Demand & Containment Check (`used ⊆ permitted`)
        //    - Write where permitted lacks Write -> CCS8020
        //    - Read where permitted lacks Read   -> CCS8021
        //    - Pure forwarding (arg to outref/WriteOnly param) -> Neither (00) (zero spurious loads!)
        // --------------------------------------------------------------------
        let checkDemand (siteG: int) (targetG: int) (demand: byte) =
            if targetG >= 0 && targetG < sn then
                used.[targetG] <- used.[targetG] ||| demand
                let p = perm.[targetG]
                if (demand &&& AccessMaskBits.WriteOnly) <> 0uy && (p &&& AccessMaskBits.WriteOnly) = 0uy then
                    reportDiag siteG CompilerDiagCode.AccessWriteToReadOnly
                if (demand &&& AccessMaskBits.ReadOnly) <> 0uy && (p &&& AccessMaskBits.ReadOnly) = 0uy then
                    reportDiag siteG CompilerDiagCode.AccessReadFromWriteOnly

        // Track nodes that appear strictly as LHS write targets or pure forwarding args (NOT reads!)
        let isWriteOnlyPosition = ws.PassBool4
        Array.Clear(isWriteOnlyPosition, 0, sn)
        let writeSetCnt = SimdScan.collectKind4 nk sn NodeKind.ExprSet NodeKind.ExprLongIdentSet NodeKind.ExprIndexSet NodeKind.ExprDotSet simdIdx
        for wi = 0 to writeSetCnt - 1 do
            let g = simdIdx.[wi]
            let f = int nf.[g]
            let a = &arenas.[f]
            let baseId = rev.FileNodeBases.[f]
            let n = a.Nodes.[so.[g]]
            match nk.[g] with
            | NodeKind.ExprSet | NodeKind.ExprLongIdentSet ->
                if n.Left >= 0 && n.Left < a.NodeCount then
                    isWriteOnlyPosition.[baseId + n.Left] <- true
            | NodeKind.ExprIndexSet ->
                if n.Left >= 0 && n.Left < a.NodeCount then
                    isWriteOnlyPosition.[baseId + n.Left] <- true
                    let lhsN = a.Nodes.[n.Left]
                    if byte (lhsN.Header &&& 0xFF) = NodeKind.ExprIndexGet && lhsN.Left >= 0 && lhsN.Left < a.NodeCount then
                        isWriteOnlyPosition.[baseId + lhsN.Left] <- true
            | NodeKind.ExprDotSet when n.Right >= 1 ->
                let lhsLoc = a.Extra.[n.Left]
                if lhsLoc >= 0 && lhsLoc < a.NodeCount then
                    isWriteOnlyPosition.[baseId + lhsLoc] <- true
            | _ -> ()

        let appCnt = SimdScan.collectKind nk sn NodeKind.ExprApp simdIdx
        for ai = 0 to appCnt - 1 do
            let g = simdIdx.[ai]
            let f = int nf.[g]
            let a = &arenas.[f]
            let baseId = rev.FileNodeBases.[f]
            let n = a.Nodes.[so.[g]]
            if true then
                let struct (okApp, hG, cnt) = tryDecomposeApp g
                if okApp then
                    // Pure forwarding of a WriteOnly binding into a WriteOnly parameter or `View.set`/`View.length`
                    let defG = refT.[hG]
                    if defG >= 0 && defG < sn && fnParamCount.[defG] = cnt then
                        let pSt = fnParamStart.[defG]
                        for pi = 0 to cnt - 1 do
                            let pG = fnParams.[pSt + pi]
                            let argG = callArgBuf.[pi]
                            if pG >= 0 && argG >= 0 then
                                // Check Option 3 conversion at function-call boundary (`canConvertMask argPerm paramPerm`)
                                if isViewOrArenaOrRefType nodeTy.[pG] && isViewOrArenaOrRefType nodeTy.[argG] then
                                    if not (canConvertMask perm.[argG] perm.[pG]) then
                                        reportDiag argG CompilerDiagCode.AccessKindWidening
                                // Forwarding a WriteOnly value to a WriteOnly param contributes Neither (00) (not a read!)
                                if perm.[argG] = AccessMaskBits.WriteOnly && perm.[pG] = AccessMaskBits.WriteOnly then
                                    isWriteOnlyPosition.[argG] <- true
                    let struct (isQ, qf, mTok, oTok) = tryGetQualOp hG
                    if isQ then
                        let qa = arenas.[qf]
                        let ms = qa.TokenSpan(mTok)
                        let os = qa.TokenSpan(oTok)
                        if spanEq ms "View" &&
                           (spanEq os "set" || spanEq os "length" || spanEq os "asReadOnly" || spanEq os "asWriteOnly" || spanEq os "asReadWrite" || spanEq os "slice") &&
                           cnt >= 1 && callArgBuf.[0] >= 0 then
                            isWriteOnlyPosition.[callArgBuf.[0]] <- true

        for g = 0 to sn - 1 do
            let k = nk.[g]
            if k = NodeKind.ExprSet || k = NodeKind.ExprLongIdentSet || k = NodeKind.ExprDotSet ||
               k = NodeKind.ExprIndexSet || k = NodeKind.ExprIndexGet || k = NodeKind.ExprIdent || k = NodeKind.ExprApp then
                let f = int nf.[g]
                let a = &arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let n = a.Nodes.[so.[g]]
                match k with
                | NodeKind.ExprSet | NodeKind.ExprLongIdentSet ->
                    if n.Left >= 0 && n.Left < a.NodeCount then
                        let lhsG = baseId + n.Left
                        checkDemand g lhsG AccessMaskBits.WriteOnly
                | NodeKind.ExprDotSet when n.Right >= 2 ->
                    let recG = baseId + a.Extra.[n.Left]
                    let fldTok = n.Token
                    let recTy = safeFindTy nodeTy.[recG]
                    let fldIntr =
                        if recTy >= 0 && ts.Kinds.[recTy] = PhgTypeKind.Record && fldTok >= 0 && fldTok < a.TokenCount then
                            let fName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(fldTok))
                            match mutableFields.TryGetValue($"{ts.Data0.[recTy]}:{fName}") with
                            | true, true -> AccessMaskBits.ReadWrite
                            | _ -> AccessMaskBits.ReadOnly
                        else AccessMaskBits.ReadWrite
                    let effPerm = projectPermMask perm.[recG] fldIntr
                    used.[recG] <- used.[recG] ||| AccessMaskBits.WriteOnly
                    if (effPerm &&& AccessMaskBits.WriteOnly) = 0uy then
                        reportDiag g CompilerDiagCode.AccessWriteToReadOnly
                | NodeKind.ExprIndexSet when n.Left >= 0 && n.Left < a.NodeCount ->
                    let lhsG = baseId + n.Left
                    checkDemand g lhsG AccessMaskBits.WriteOnly
                    let lhsN = a.Nodes.[n.Left]
                    if byte (lhsN.Header &&& 0xFF) = NodeKind.ExprIndexGet && lhsN.Left >= 0 && lhsN.Left < a.NodeCount then
                        let recvG = baseId + lhsN.Left
                        checkDemand g recvG AccessMaskBits.WriteOnly
                | NodeKind.ExprIndexGet when not isWriteOnlyPosition.[g] ->
                    if n.Left >= 0 && n.Left < a.NodeCount then
                        let recvG = baseId + n.Left
                        checkDemand g recvG AccessMaskBits.ReadOnly
                | NodeKind.ExprIdent when not isWriteOnlyPosition.[g] ->
                    if perm.[g] = AccessMaskBits.WriteOnly then
                        // Reading a WriteOnly binding/outref/WriteOnlyView outside a write/forward position -> CCS8021!
                        checkDemand g g AccessMaskBits.ReadOnly
                | NodeKind.ExprApp ->
                    let struct (okApp, hG, cnt) = tryDecomposeApp g
                    if okApp then
                        let struct (isQ, qf, mTok, oTok) = tryGetQualOp hG
                        if isQ then
                            let qa = arenas.[qf]
                            let ms = qa.TokenSpan(mTok)
                            let os = qa.TokenSpan(oTok)
                            if spanEq ms "View" && cnt >= 2 then
                                let vG = callArgBuf.[0]
                                if spanEq os "set" && cnt = 3 then
                                    checkDemand g vG AccessMaskBits.WriteOnly
                                elif spanEq os "get" || spanEq os "item" then
                                    checkDemand g vG AccessMaskBits.ReadOnly
                            elif (spanEq ms "ReadOnlyView" || spanEq ms "BorrowedView") && spanEq os "set" && cnt >= 1 then
                                checkDemand g callArgBuf.[0] AccessMaskBits.WriteOnly
                            elif spanEq ms "Array" && spanEq os "set" && cnt = 3 then
                                checkDemand g callArgBuf.[0] AccessMaskBits.WriteOnly
                            elif cnt >= 1 && nk.[hG] = NodeKind.ExprLongIdent then
                                let qhn = qa.Nodes.[so.[hG]]
                                if qhn.Right >= 3 && spanEq (qa.TokenSpan(qa.Extra.[qhn.Left])) "Atomic" then
                                    let mutable tgtG = callArgBuf.[0]
                                    if tgtG >= 0 && tgtG < sn && nk.[tgtG] = NodeKind.ExprAddressOf then
                                        let tf = int nf.[tgtG]
                                        let ta = arenas.[tf]
                                        let tn = ta.Nodes.[so.[tgtG]]
                                        if tn.Left >= 0 && tn.Left < ta.NodeCount then
                                            tgtG <- rev.FileNodeBases.[tf] + tn.Left
                                    if spanEq os "load" then
                                        checkDemand g callArgBuf.[0] AccessMaskBits.ReadOnly
                                        checkDemand g tgtG AccessMaskBits.ReadOnly
                                    elif spanEq os "store" then
                                        checkDemand g callArgBuf.[0] AccessMaskBits.WriteOnly
                                        checkDemand g tgtG AccessMaskBits.WriteOnly
                                    elif spanEq os "exchange" || spanEq os "compareExchange" ||
                                         spanEq os "fetchAdd" || spanEq os "fetchSub" ||
                                         spanEq os "fetchAnd" || spanEq os "fetchOr" || spanEq os "fetchXor" then
                                        checkDemand g callArgBuf.[0] AccessMaskBits.ReadWrite
                                        checkDemand g tgtG AccessMaskBits.ReadWrite
                | _ -> ()

        // --------------------------------------------------------------------
        // 5. Region-Lifetime Discharge & Stack/Arena View Escape Rejection (`CCS8031`)
        // --------------------------------------------------------------------
        let rec checkReturnEscape (fnG: int) (fnDepth: uint16) (exprG: int) (depth: int) =
            if depth < 16 && exprG >= 0 && exprG < sn then
                let f = int nf.[exprG]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let n = a.Nodes.[so.[exprG]]
                match nk.[exprG] with
                | NodeKind.ExprParen | NodeKind.ExprTyped | NodeKind.ExprEager ->
                    if n.Left >= 0 && n.Left < a.NodeCount then checkReturnEscape fnG fnDepth (baseId + n.Left) (depth + 1)
                | NodeKind.ExprSeq ->
                    if n.Right >= 0 && n.Right < a.NodeCount then checkReturnEscape fnG fnDepth (baseId + n.Right) (depth + 1)
                | NodeKind.ExprLetOrUse when n.Right >= 1 ->
                    checkReturnEscape fnG fnDepth (baseId + a.Extra.[n.Left + n.Right - 1]) (depth + 1)
                | NodeKind.ExprIf when n.Right >= 2 ->
                    checkReturnEscape fnG fnDepth (baseId + a.Extra.[n.Left + 1]) (depth + 1)
                    if n.Right >= 3 then checkReturnEscape fnG fnDepth (baseId + a.Extra.[n.Left + 2]) (depth + 1)
                | _ ->
                    if isViewOrArenaOrRefType nodeTy.[exprG] &&
                       (regK.[exprG] = PhgMemoryRegion.Stack || regK.[exprG] = PhgMemoryRegion.Arena) then
                        let bd = backDepth.[exprG]
                        if bd > fnDepth then
                            reportDiag exprG CompilerDiagCode.RegionLifetimeEscape
                            obligations.Add(exprG, PhgObligationKind.RegionLifetime, PhgObligationStatus.Violated, int64 bd, int64 fnDepth, 1) |> ignore
                        else
                            obligations.Add(exprG, PhgObligationKind.RegionLifetime, PhgObligationStatus.DischargedStatically, int64 bd, int64 fnDepth, 1) |> ignore

        let escCnt = SimdScan.collectKind3 nk sn NodeKind.Binding NodeKind.ExprSet NodeKind.ExprLongIdentSet simdIdx
        for ei = 0 to escCnt - 1 do
            let g = simdIdx.[ei]
            if nk.[g] = NodeKind.Binding && fnParamCount.[g] > 0 && fnBodyNode.[g] >= 0 then
                checkReturnEscape g scDepth.[g] fnBodyNode.[g] 0
            elif nk.[g] = NodeKind.ExprSet || nk.[g] = NodeKind.ExprLongIdentSet then
                let f = int nf.[g]
                let a = &arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let n = a.Nodes.[so.[g]]
                if n.Left >= 0 && n.Right >= 0 && n.Left < a.NodeCount && n.Right < a.NodeCount then
                    let lhsG = baseId + n.Left
                    let rhsG = baseId + n.Right
                    let lhsDefG = refT.[lhsG]
                    if lhsDefG >= 0 && lhsDefG < sn && isViewOrArenaOrRefType nodeTy.[rhsG] &&
                       (regK.[rhsG] = PhgMemoryRegion.Stack || regK.[rhsG] = PhgMemoryRegion.Arena) then
                        let tgtD = scDepth.[lhsDefG]
                        let srcD = backDepth.[rhsG]
                        if srcD > tgtD then
                            reportDiag g CompilerDiagCode.RegionLifetimeEscape
                            obligations.Add(g, PhgObligationKind.RegionLifetime, PhgObligationStatus.Violated, int64 srcD, int64 tgtD, 1) |> ignore
                        else
                            obligations.Add(g, PhgObligationKind.RegionLifetime, PhgObligationStatus.DischargedStatically, int64 srcD, int64 tgtD, 1) |> ignore

        // Record statically discharged RegionLifetime obligations for non-escaping local Arena/View uses
        let appCnt2 = SimdScan.collectKind nk sn NodeKind.ExprApp simdIdx
        for ai = 0 to appCnt2 - 1 do
            let g = simdIdx.[ai]
            if isViewOrArenaOrRefType nodeTy.[g] &&
               (regK.[g] = PhgMemoryRegion.Stack || regK.[g] = PhgMemoryRegion.Arena) &&
               not diagReported.[g] then
                let bd = backDepth.[g]
                let ud = scDepth.[g]
                if bd <= ud then
                    obligations.Add(g, PhgObligationKind.RegionLifetime, PhgObligationStatus.DischargedStatically, int64 bd, int64 ud, 1) |> ignore
