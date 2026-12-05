module ClefCompilerService.GradeDiscipline

open System
open System.Runtime.CompilerServices
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgPhysicalStores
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

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private mulParity (a: byte) (b: byte) : byte =
    if a = 0uy || b = 0uy then 0uy
    elif a = b then 1uy // Even*Even = Even, Odd*Odd = Even (Z_2 torsion!)
    else 2uy            // Even*Odd = Odd, Odd*Even = Odd

let private tryGetConstInt (revWs: PhgRevisionWorkspace) (sn: int) (g: int) : struct (bool * int64) =
    if g >= 0 && g < sn && Bitset.test revWs.RangeValid g && revWs.RangeMin.[g] = revWs.RangeMax.[g] then
        struct (true, revWs.RangeMin.[g])
    else struct (false, 0L)

/// Execute Geometric Algebra Grade Discipline (`spec/grade-discipline.md`):
///   - Zero cost / zero effect when `rev.Grades.AlgebraCount = 0` (§7.1 Optionality)
///   - Exact Z_2 parity checks (`CLEF9620`)
///   - Sound blade-support bitvector coeffect propagation (`GradeSupportMask`)
///   - Parity-precedence narrowing (§4 & §7.10)
///   - Unresolvable support (`CLEF9624`), support exceeded (`CLEF9621`),
///     negative grade residual (`CLEF9622`), and wider-declared advisory (`CLEF9625`).
let settle (ws: CompilerWorkspace) (arenas: ParseArena[]) (rev: PhgRevision) : unit =
    let revWs = ws.RevWs
    let grades = revWs.Grades
    let sn = rev.SyntaxNodeCount
    if grades.AlgebraCount = 0 || sn <= 0 then ()
    else
        grades.PrepareNodes(sn)
        let nk = revWs.NodeKind
        let nf = revWs.NodeFile
        let so = revWs.SyntaxOrigin
        let par = revWs.Parent
        let refT = revWs.RefTarget
        let nodeTy = revWs.NodeType
        let ts = rev.Types
        let diagReported = Array.zeroCreate<bool> sn

        let reportDiagOnce (g: int) (code: int) (sev: byte) =
            if g >= 0 && g < sn && not diagReported.[g] then
                diagReported.[g] <- true
                ws.AddDiag(code, sev, int nf.[g], so.[g], 0)

        let callArgBuf = Array.zeroCreate<int> 16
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

        let resolveTypeAppAlgId (headG: int) : struct (bool * int * string) =
            let f = int nf.[headG]
            let a = arenas.[f]
            let baseId = rev.FileNodeBases.[f]
            let hn = a.Nodes.[so.[headG]]
            match nk.[headG] with
            | NodeKind.ExprTypeApp when hn.Right >= 2 ->
                let innerG = baseId + a.Extra.[hn.Left]
                if innerG >= 0 && innerG < sn && PhgIntrinsicTag.moduleOf revWs.IntrinsicTag.[innerG] = PhgIntrinsicModule.Clifford then
                    let inN = a.Nodes.[so.[innerG]]
                    if byte (inN.Header &&& 0xFF) = NodeKind.ExprLongIdent && inN.Right >= 2 then
                        let opTok = a.Extra.[inN.Left + inN.Right - 1]
                        let opName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(opTok))
                        let tyArgG = baseId + a.Extra.[hn.Left + 1]
                        let algDeclG = if tyArgG >= 0 && tyArgG < sn then refT.[tyArgG] else -1
                        let mutable algId = -1
                        for ai = 0 to grades.AlgebraCount - 1 do
                            if grades.Algebras.[ai].DeclNodeG = algDeclG then algId <- ai
                        if algId < 0 then
                            // Fallback: match algebra name text directly
                            let tn = a.Nodes.[so.[tyArgG]]
                            if byte (tn.Header &&& 0xFF) = NodeKind.TypeLongIdent && tn.Right >= 1 then
                                let tName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(a.Extra.[tn.Left + tn.Right - 1]))
                                for ai = 0 to grades.AlgebraCount - 1 do
                                    if grades.Algebras.[ai].Name = tName then algId <- ai
                        struct (algId >= 0, algId, opName)
                    else struct (false, -1, "")
                else struct (false, -1, "")
            | NodeKind.ExprLongIdent when hn.Right >= 2 && PhgIntrinsicTag.moduleOf revWs.IntrinsicTag.[headG] = PhgIntrinsicModule.Clifford ->
                let opTok = a.Extra.[hn.Left + hn.Right - 1]
                let opName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(opTok))
                struct (true, -1, opName)
            | _ -> struct (false, -1, "")

        let setSupport (g: int) (algId: int) (beta: uint64) (pState: byte) : bool =
            if g < 0 || g >= sn || algId < 0 || algId >= grades.AlgebraCount then false
            else
                // §4 & §7.10 Parity-precedence narrowing: if node carries explicit parity annotation on its Multivector type,
                // narrow `beta` silently to parity-consistent blades!
                let mutable effBeta = beta
                let mutable effPar = pState
                let tyRoot = if nodeTy.[g] >= 0 && nodeTy.[g] < ts.Count then ts.Find(nodeTy.[g]) else -1
                if tyRoot >= 0 && ts.Kinds.[tyRoot] = PhgTypeKind.Multivector then
                    let annPar = ts.Data1.[tyRoot]
                    if annPar = 0 then
                        effBeta <- PhgGradeMath.narrowByParity &grades.Algebras.[algId] false effBeta
                        effPar <- 1uy
                    elif annPar > 0 then
                        effBeta <- PhgGradeMath.narrowByParity &grades.Algebras.[algId] true effBeta
                        effPar <- 2uy
                let prevHas = grades.NodeHasSupport.[g]
                let prevBeta = grades.NodeSupport.[g]
                let prevAlg = int grades.NodeAlgId.[g]
                let prevPar = grades.NodeParity.[g]
                if prevHas = 0uy || prevBeta <> effBeta || prevAlg <> algId || prevPar <> effPar then
                    grades.SetNodeSupport(g, algId, effBeta, effPar)
                    true
                else false

        // Pre-scan user function params & bodies for inter-procedural support joins (§3.6)
        let fnParamStart = Array.zeroCreate<int> sn
        let fnParamCount = Array.zeroCreate<int> sn
        let fnBodyNode = Array.create sn -1
        let fnParams = ResizeArray<int>(32)
        for g = 0 to sn - 1 do
            if nk.[g] = NodeKind.Binding then
                let f = int nf.[g]
                let a = arenas.[f]
                let bn = a.Nodes.[so.[g]]
                if bn.Right >= 2 then
                    let baseId = rev.FileNodeBases.[f]
                    let headPat = a.Extra.[bn.Left]
                    let rhsLoc = a.Extra.[bn.Left + 1]
                    if headPat >= 0 && headPat < a.NodeCount then
                        let pn = a.Nodes.[headPat]
                        let pk = byte (pn.Header &&& 0xFF)
                        let pfl = byte ((pn.Header >>> 8) &&& 0xFF)
                        if pk = NodeKind.PatLongIdent && (pfl = 1uy || pfl = 2uy) && pn.Right >= 2 then
                            let pCnt = pn.Right - 1
                            let pSt = fnParams.Count
                            for j = 0 to pCnt - 1 do
                                let mutable curP = a.Extra.[pn.Left + 1 + j]
                                let mutable guard = 0
                                while curP >= 0 && curP < a.NodeCount && guard < 8 do
                                    guard <- guard + 1
                                    let cp = a.Nodes.[curP]
                                    match byte (cp.Header &&& 0xFF) with
                                    | NodeKind.PatParen | NodeKind.PatTyped -> curP <- cp.Left
                                    | NodeKind.PatAttrib -> curP <- cp.Right
                                    | NodeKind.PatNamed -> guard <- 100
                                    | _ -> curP <- -1; guard <- 100
                                fnParams.Add(if curP >= 0 then baseId + curP else -1)
                            fnParamStart.[g] <- pSt
                            fnParamCount.[g] <- pCnt
                            fnBodyNode.[g] <- if rhsLoc >= 0 && rhsLoc < a.NodeCount then baseId + rhsLoc else -1

        let mutable iter = 0
        let mutable changed = true
        while changed && iter < 8 do
            changed <- false
            for i = 0 to sn - 1 do
                let f = int nf.[i]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let n = a.Nodes.[so.[i]]
                match nk.[i] with
                | NodeKind.ExprParen | NodeKind.ExprTyped | NodeKind.ExprEager ->
                    if n.Left >= 0 && n.Left < a.NodeCount then
                        let cg = baseId + n.Left
                        if grades.NodeHasSupport.[cg] <> 0uy then
                            // Check explicit type annotation parity mismatch (`let x : Multivector<VGA, 1> = oddVal` -> CLEF9620)
                            if nk.[i] = NodeKind.ExprTyped then
                                let tyRoot = if nodeTy.[i] >= 0 && nodeTy.[i] < ts.Count then ts.Find(nodeTy.[i]) else -1
                                if tyRoot >= 0 && ts.Kinds.[tyRoot] = PhgTypeKind.Multivector then
                                    let annAlg = ts.Data0.[tyRoot]
                                    if annAlg >= 0 && annAlg <> int grades.NodeAlgId.[cg] then
                                        reportDiagOnce i CompilerDiagCode.TypeMismatch CompilerSeverity.Error
                            if setSupport i (int grades.NodeAlgId.[cg]) grades.NodeSupport.[cg] grades.NodeParity.[cg] then
                                changed <- true
                | NodeKind.ExprSeq ->
                    if n.Right >= 0 && n.Right < a.NodeCount then
                        let rg = baseId + n.Right
                        if grades.NodeHasSupport.[rg] <> 0uy then
                            if setSupport i (int grades.NodeAlgId.[rg]) grades.NodeSupport.[rg] grades.NodeParity.[rg] then
                                changed <- true
                | NodeKind.ExprLetOrUse when n.Right >= 1 ->
                    let bodyG = baseId + a.Extra.[n.Left + n.Right - 1]
                    if bodyG >= 0 && bodyG < sn && grades.NodeHasSupport.[bodyG] <> 0uy then
                        if setSupport i (int grades.NodeAlgId.[bodyG]) grades.NodeSupport.[bodyG] grades.NodeParity.[bodyG] then
                            changed <- true
                | NodeKind.Binding when n.Right >= 2 ->
                    let rhsG = baseId + a.Extra.[n.Left + 1]
                    if rhsG >= 0 && rhsG < sn && grades.NodeHasSupport.[rhsG] <> 0uy then
                        if setSupport i (int grades.NodeAlgId.[rhsG]) grades.NodeSupport.[rhsG] grades.NodeParity.[rhsG] then
                            changed <- true
                | NodeKind.ExprIdent ->
                    let d = refT.[i]
                    if d >= 0 && d < sn && grades.NodeHasSupport.[d] <> 0uy then
                        if setSupport i (int grades.NodeAlgId.[d]) grades.NodeSupport.[d] grades.NodeParity.[d] then
                            changed <- true
                | NodeKind.ExprIf when n.Right >= 3 ->
                    let tg = baseId + a.Extra.[n.Left + 1]
                    let eg = baseId + a.Extra.[n.Left + 2]
                    if tg >= 0 && tg < sn && eg >= 0 && eg < sn && grades.NodeHasSupport.[tg] <> 0uy && grades.NodeHasSupport.[eg] <> 0uy then
                        let algT = int grades.NodeAlgId.[tg]
                        let algE = int grades.NodeAlgId.[eg]
                        if algT <> algE then
                            reportDiagOnce i CompilerDiagCode.TypeMismatch CompilerSeverity.Error
                        else
                            let pT, pE = grades.NodeParity.[tg], grades.NodeParity.[eg]
                            let pOut = if pT = pE then pT else 0uy
                            if setSupport i algT (grades.NodeSupport.[tg] ||| grades.NodeSupport.[eg]) pOut then
                                changed <- true
                | NodeKind.ExprInfix when n.Left >= 0 && n.Right >= 0 && n.Token >= 0 && n.Token < a.TokenCount ->
                    let lg = baseId + n.Left
                    let rg = baseId + n.Right
                    if grades.NodeHasSupport.[lg] <> 0uy && grades.NodeHasSupport.[rg] <> 0uy then
                        let algL = int grades.NodeAlgId.[lg]
                        let algR = int grades.NodeAlgId.[rg]
                        if algL <> algR then
                            reportDiagOnce i CompilerDiagCode.TypeMismatch CompilerSeverity.Error
                        else
                            let opK = a.Tokens.[n.Token].Kind
                            let bL, bR = grades.NodeSupport.[lg], grades.NodeSupport.[rg]
                            let pL, pR = grades.NodeParity.[lg], grades.NodeParity.[rg]
                            if opK = TokKind.Plus || opK = TokKind.Minus then
                                if pL <> 0uy && pR <> 0uy && pL <> pR then
                                    reportDiagOnce i CompilerDiagCode.GradeParityMismatch CompilerSeverity.Error
                                let pOut = if pL <> 0uy then pL else pR
                                if setSupport i algL (bL ||| bR) pOut then changed <- true
                            elif opK = TokKind.Star then
                                let bOut = PhgGradeMath.supGp &grades.Algebras.[algL] bL bR
                                if setSupport i algL bOut (mulParity pL pR) then changed <- true
                            elif opK = TokKind.Caret then
                                let bOut = PhgGradeMath.supOuter &grades.Algebras.[algL] bL bR
                                if setSupport i algL bOut (mulParity pL pR) then changed <- true
                | NodeKind.ExprApp ->
                    let struct (okApp, hG, cnt) = tryDecomposeApp i
                    if okApp then
                        let struct (isCliff, explicitAlgId, opName) = resolveTypeAppAlgId hG
                        if isCliff then
                            match opName with
                            | "scalar" when cnt = 1 && explicitAlgId >= 0 ->
                                if setSupport i explicitAlgId 1UL 1uy then changed <- true
                            | "basis" when cnt = 2 && explicitAlgId >= 0 ->
                                let struct (isConst, bladeIdx) = tryGetConstInt revWs sn callArgBuf.[0]
                                if not isConst then
                                    reportDiagOnce i CompilerDiagCode.GradeSupportUnresolvable CompilerSeverity.Error
                                elif bladeIdx < 0L then
                                    reportDiagOnce i CompilerDiagCode.GradeNegativeResidual CompilerSeverity.Error
                                elif bladeIdx >= int64 grades.Algebras.[explicitAlgId].BladeCount then
                                    reportDiagOnce i CompilerDiagCode.GradeSupportExceeded CompilerSeverity.Error
                                else
                                    let b = int bladeIdx
                                    let parB = if (PhgGradeMath.popcount32 (uint32 b) &&& 1) = 0 then 1uy else 2uy
                                    if setSupport i explicitAlgId (1UL <<< b) parB then changed <- true
                            | "add" | "sub" when cnt = 2 ->
                                let a0, a1 = callArgBuf.[0], callArgBuf.[1]
                                if a0 >= 0 && a1 >= 0 && grades.NodeHasSupport.[a0] <> 0uy && grades.NodeHasSupport.[a1] <> 0uy then
                                    let alg0, alg1 = int grades.NodeAlgId.[a0], int grades.NodeAlgId.[a1]
                                    if alg0 <> alg1 then
                                        reportDiagOnce i CompilerDiagCode.TypeMismatch CompilerSeverity.Error
                                    else
                                        let p0, p1 = grades.NodeParity.[a0], grades.NodeParity.[a1]
                                        if p0 <> 0uy && p1 <> 0uy && p0 <> p1 then
                                            reportDiagOnce i CompilerDiagCode.GradeParityMismatch CompilerSeverity.Error
                                        let pOut = if p0 <> 0uy then p0 else p1
                                        if setSupport i alg0 (grades.NodeSupport.[a0] ||| grades.NodeSupport.[a1]) pOut then
                                            changed <- true
                            | "gp" | "outer" | "inner" | "regressive" when cnt = 2 ->
                                let a0, a1 = callArgBuf.[0], callArgBuf.[1]
                                if a0 >= 0 && a1 >= 0 && grades.NodeHasSupport.[a0] <> 0uy && grades.NodeHasSupport.[a1] <> 0uy then
                                    let alg0, alg1 = int grades.NodeAlgId.[a0], int grades.NodeAlgId.[a1]
                                    if alg0 <> alg1 then
                                        reportDiagOnce i CompilerDiagCode.TypeMismatch CompilerSeverity.Error
                                    else
                                        let b0, b1 = grades.NodeSupport.[a0], grades.NodeSupport.[a1]
                                        let bOut =
                                            match opName with
                                            | "gp" -> PhgGradeMath.supGp &grades.Algebras.[alg0] b0 b1
                                            | "outer" -> PhgGradeMath.supOuter &grades.Algebras.[alg0] b0 b1
                                            | "inner" -> PhgGradeMath.supInner &grades.Algebras.[alg0] b0 b1
                                            | _ -> PhgGradeMath.supRegressive &grades.Algebras.[alg0] b0 b1
                                        let pOut =
                                            if opName = "regressive" then
                                                let dimPar = if (grades.Algebras.[alg0].Dim &&& 1uy) = 0uy then 1uy else 2uy
                                                mulParity (mulParity grades.NodeParity.[a0] grades.NodeParity.[a1]) dimPar
                                            else mulParity grades.NodeParity.[a0] grades.NodeParity.[a1]
                                        if setSupport i alg0 bOut pOut then changed <- true
                            | "rev" | "involute" when cnt = 1 ->
                                let a0 = callArgBuf.[0]
                                if a0 >= 0 && grades.NodeHasSupport.[a0] <> 0uy then
                                    if setSupport i (int grades.NodeAlgId.[a0]) grades.NodeSupport.[a0] grades.NodeParity.[a0] then
                                        changed <- true
                            | "dual" when cnt = 1 ->
                                let a0 = callArgBuf.[0]
                                if a0 >= 0 && grades.NodeHasSupport.[a0] <> 0uy then
                                    let alg0 = int grades.NodeAlgId.[a0]
                                    let bOut = PhgGradeMath.supComplement &grades.Algebras.[alg0] grades.NodeSupport.[a0]
                                    let dimPar = if (grades.Algebras.[alg0].Dim &&& 1uy) = 0uy then 1uy else 2uy
                                    if setSupport i alg0 bOut (mulParity grades.NodeParity.[a0] dimPar) then
                                        changed <- true
                            | "scale" when cnt = 2 ->
                                let a1 = callArgBuf.[1]
                                if a1 >= 0 && grades.NodeHasSupport.[a1] <> 0uy then
                                    if setSupport i (int grades.NodeAlgId.[a1]) grades.NodeSupport.[a1] grades.NodeParity.[a1] then
                                        changed <- true
                            | "grade" when cnt = 2 ->
                                let struct (isConst, kVal) = tryGetConstInt revWs sn callArgBuf.[0]
                                let a1 = callArgBuf.[1]
                                if not isConst then
                                    reportDiagOnce i CompilerDiagCode.GradeSupportUnresolvable CompilerSeverity.Error
                                elif kVal < 0L then
                                    reportDiagOnce i CompilerDiagCode.GradeNegativeResidual CompilerSeverity.Error
                                elif a1 >= 0 && grades.NodeHasSupport.[a1] <> 0uy then
                                    let alg1 = int grades.NodeAlgId.[a1]
                                    let bOut = PhgGradeMath.supGradeProj &grades.Algebras.[alg1] (int kVal) grades.NodeSupport.[a1]
                                    let pOut = if (int kVal &&& 1) = 0 then 1uy else 2uy
                                    if setSupport i alg1 bOut pOut then changed <- true
                            | "expectSupport" when cnt = 2 ->
                                let struct (isConst, reqVal) = tryGetConstInt revWs sn callArgBuf.[0]
                                let a1 = callArgBuf.[1]
                                if not isConst || reqVal < 0L then
                                    reportDiagOnce i CompilerDiagCode.GradeSupportUnresolvable CompilerSeverity.Error
                                elif a1 >= 0 && grades.NodeHasSupport.[a1] <> 0uy then
                                    let alg1 = int grades.NodeAlgId.[a1]
                                    let infBeta = grades.NodeSupport.[a1]
                                    let reqBeta = uint64 reqVal
                                    if (infBeta &&& (~~~reqBeta)) <> 0UL then
                                        reportDiagOnce i CompilerDiagCode.GradeSupportExceeded CompilerSeverity.Error
                                    elif infBeta <> reqBeta then
                                        // §5.4 Advisory warning CLEF9625; pack to derived support `infBeta`!
                                        reportDiagOnce i CompilerDiagCode.GradeSupportWiderAdvisory CompilerSeverity.Warning
                                    if setSupport i alg1 infBeta grades.NodeParity.[a1] then changed <- true
                            | _ -> ()
                        else
                            // Inter-procedural support join at user function call sites (§3.6: support stays out of HM generalization!)
                            let defG = refT.[hG]
                            if defG >= 0 && defG < sn && fnParamCount.[defG] = cnt then
                                let pSt = fnParamStart.[defG]
                                for pi = 0 to cnt - 1 do
                                    let pG = fnParams.[pSt + pi]
                                    let argG = callArgBuf.[pi]
                                    if pG >= 0 && argG >= 0 && grades.NodeHasSupport.[argG] <> 0uy then
                                        let algA = int grades.NodeAlgId.[argG]
                                        let joined =
                                            if grades.NodeHasSupport.[pG] <> 0uy then grades.NodeSupport.[pG] ||| grades.NodeSupport.[argG]
                                            else grades.NodeSupport.[argG]
                                        let pJoined =
                                            if grades.NodeHasSupport.[pG] <> 0uy && grades.NodeParity.[pG] <> grades.NodeParity.[argG] then 0uy
                                            else grades.NodeParity.[argG]
                                        if setSupport pG algA joined pJoined then changed <- true
                                if grades.NodeHasSupport.[defG] <> 0uy then
                                    if setSupport i (int grades.NodeAlgId.[defG]) grades.NodeSupport.[defG] grades.NodeParity.[defG] then
                                        changed <- true
                | _ -> ()
            iter <- iter + 1
