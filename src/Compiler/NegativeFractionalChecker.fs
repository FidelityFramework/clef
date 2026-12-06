module ClefCompilerService.NegativeFractionalChecker

open System
open System.Collections.Generic
open System.Runtime.CompilerServices
open ClefArena.SyntaxKinds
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

let rec private containsDualType (ts: PhgTypeStore) (tyId: int) (depth: int) : bool =
    if depth > 24 || tyId < 0 || tyId >= ts.Count then false
    else
        let r = ts.Find(tyId)
        match ts.Kinds.[r] with
        | PhgTypeKind.Neg | PhgTypeKind.Frac -> true
        | PhgTypeKind.Tuple ->
            let s, n = ts.Data0.[r], ts.Data1.[r]
            let mutable hit = false
            for i = 0 to n - 1 do
                if containsDualType ts ts.Args.[s + i] (depth + 1) then hit <- true
            hit
        | PhgTypeKind.Option | PhgTypeKind.List | PhgTypeKind.Array | PhgTypeKind.Async ->
            containsDualType ts ts.Data0.[r] (depth + 1)
        | PhgTypeKind.Result | PhgTypeKind.Fun ->
            containsDualType ts ts.Data0.[r] (depth + 1) || containsDualType ts ts.Data1.[r] (depth + 1)
        | _ -> false

let private isDirectDualType (ts: PhgTypeStore) (tyId: int) : bool =
    if tyId < 0 || tyId >= ts.Count then false
    else
        let k = ts.Kinds.[ts.Find(tyId)]
        k = PhgTypeKind.Neg || k = PhgTypeKind.Frac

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

/// Decompose outer `ExprApp` chain into `(headG, args[])`.
let private tryDecomposeOuterApp (arenas: ParseArena[]) (rev: PhgRevision) (appG: int) : struct (bool * int * int[]) =
    let sn = rev.SyntaxNodeCount
    let par = rev.Parent
    let pG = par.[appG]
    let isOuter =
        if pG >= 0 && pG < sn && rev.NodeKind.[pG] = NodeKind.ExprApp then
            let pf = int rev.NodeFile.[pG]
            rev.FileNodeBases.[pf] + arenas.[pf].Nodes.[rev.SyntaxOrigin.[pG]].Left <> appG
        else true
    if not isOuter then struct (false, -1, Array.empty)
    else
        let args = ResizeArray<int>(4)
        let mutable cur = appG
        let mutable hops = 0
        while cur >= 0 && cur < sn && rev.NodeKind.[cur] = NodeKind.ExprApp && hops < 12 do
            let f = int rev.NodeFile.[cur]
            let a = arenas.[f]
            let n = a.Nodes.[rev.SyntaxOrigin.[cur]]
            let baseId = rev.FileNodeBases.[f]
            args.Add(if n.Right >= 0 && n.Right < a.NodeCount then baseId + n.Right else -1)
            cur <- if n.Left >= 0 && n.Left < a.NodeCount then baseId + n.Left else -1
            hops <- hops + 1
        args.Reverse()
        struct (args.Count > 0 && cur >= 0 && cur < sn, cur, args.ToArray())

/// Check if `headG` is `ModName.OpName`, returning `(modId, opSpan)`.
let private tryGetDualIntrinsic (arenas: ParseArena[]) (rev: PhgRevision) (headG: int) : struct (byte * int * int) =
    if headG < 0 || headG >= rev.SyntaxNodeCount then struct (0uy, -1, -1)
    else
        let tag = rev.IntrinsicTag.[headG]
        let modId = PhgIntrinsicTag.moduleOf tag
        if (modId = PhgIntrinsicModule.Neg || modId = PhgIntrinsicModule.Frac) && rev.NodeKind.[headG] = NodeKind.ExprLongIdent then
            let f = int rev.NodeFile.[headG]
            let a = arenas.[f]
            let n = a.Nodes.[rev.SyntaxOrigin.[headG]]
            if n.Right >= 2 then
                struct (modId, f, a.Extra.[n.Left + n.Right - 1])
            else struct (0uy, -1, -1)
        else struct (0uy, -1, -1)

/// Unwrap parens/type-annotations around an expression.
let private unwrapExpr (arenas: ParseArena[]) (rev: PhgRevision) (exprG: int) : int =
    let mutable cur = exprG
    let mutable hops = 0
    while cur >= 0 && cur < rev.SyntaxNodeCount && hops < 8 do
        let k = rev.NodeKind.[cur]
        if k = NodeKind.ExprParen || k = NodeKind.ExprTyped then
            let f = int rev.NodeFile.[cur]
            let l = arenas.[f].Nodes.[rev.SyntaxOrigin.[cur]].Left
            cur <- if l >= 0 then rev.FileNodeBases.[f] + l else -1
            hops <- hops + 1
        else hops <- 100
    cur

/// Extract settled singleton or interval `[lo, hi]` for an integer expression (checking literals & PHG RangeValid).
let private tryGetIntInterval (arenas: ParseArena[]) (rev: PhgRevision) (exprG: int) : struct (bool * int64 * int64) =
    let e = unwrapExpr arenas rev exprG
    if e < 0 || e >= rev.SyntaxNodeCount then struct (false, 0L, 0L)
    elif Bitset.test rev.RangeValid e then
        struct (true, rev.RangeMin.[e], rev.RangeMax.[e])
    elif rev.NodeKind.[e] = NodeKind.ExprConst then
        let f = int rev.NodeFile.[e]
        let a = arenas.[f]
        let tok = a.Nodes.[rev.SyntaxOrigin.[e]].Token
        if tok >= 0 && tok < a.TokenCount then
            let txt = a.TokenText(tok)
            match Int64.TryParse(txt) with
            | true, v -> struct (true, v, v)
            | false, _ -> struct (false, 0L, 0L)
        else struct (false, 0L, 0L)
    elif rev.NodeKind.[e] = NodeKind.ExprIdent && rev.RefTarget.[e] >= 0 && rev.RefTarget.[e] < rev.SyntaxNodeCount then
        let tgt = rev.RefTarget.[e]
        if Bitset.test rev.RangeValid tgt then struct (true, rev.RangeMin.[tgt], rev.RangeMax.[tgt])
        else struct (false, 0L, 0L)
    else struct (false, 0L, 0L)

/// Compute `(minUses, maxUses)` of `targetBindG` across control-flow branches inside `exprG`.
let rec private countLinearUsesInExpr (arenas: ParseArena[]) (rev: PhgRevision) (exprG: int) (targetBindG: int) (depth: int) : struct (int * int) =
    if depth > 40 || exprG < 0 || exprG >= rev.SyntaxNodeCount then struct (0, 0)
    else
        let f = int rev.NodeFile.[exprG]
        let a = arenas.[f]
        let n = a.Nodes.[rev.SyntaxOrigin.[exprG]]
        let baseId = rev.FileNodeBases.[f]
        match rev.NodeKind.[exprG] with
        | NodeKind.ExprIdent ->
            if rev.RefTarget.[exprG] = targetBindG then struct (1, 1) else struct (0, 0)
        | NodeKind.ExprIf when n.Right >= 2 ->
            let condG = if a.Extra.[n.Left] >= 0 then baseId + a.Extra.[n.Left] else -1
            let thenG = if a.Extra.[n.Left + 1] >= 0 then baseId + a.Extra.[n.Left + 1] else -1
            let elseG = if n.Right >= 3 && a.Extra.[n.Left + 2] >= 0 then baseId + a.Extra.[n.Left + 2] else -1
            let struct (cMin, cMax) = countLinearUsesInExpr arenas rev condG targetBindG (depth + 1)
            let struct (tMin, tMax) = countLinearUsesInExpr arenas rev thenG targetBindG (depth + 1)
            let struct (eMin, eMax) = countLinearUsesInExpr arenas rev elseG targetBindG (depth + 1)
            struct (cMin + min tMin eMin, cMax + max tMax eMax)
        | NodeKind.ExprMatch | NodeKind.ExprMatchBang ->
            // Binary node: Left = scrutinee, Right = MatchClause container (fl=1, Extra = individual clauses)
            let scrG = if n.Left >= 0 && n.Left < a.NodeCount then baseId + n.Left else -1
            let struct (sMin, sMax) = countLinearUsesInExpr arenas rev scrG targetBindG (depth + 1)
            let mutable bMin = Int32.MaxValue
            let mutable bMax = 0
            if n.Right >= 0 && n.Right < a.NodeCount then
                let clBox = a.Nodes.[n.Right]
                for ci = 0 to clBox.Right - 1 do
                    let clL = a.Extra.[clBox.Left + ci]
                    if clL >= 0 && clL < a.NodeCount then
                        let cl = a.Nodes.[clL]
                        let bodyL = if cl.Right >= 3 then a.Extra.[cl.Left + 2] elif cl.Right >= 2 then a.Extra.[cl.Left + cl.Right - 1] else -1
                        let struct (m1, m2) =
                            if bodyL >= 0 && bodyL < a.NodeCount then
                                countLinearUsesInExpr arenas rev (baseId + bodyL) targetBindG (depth + 1)
                            else struct (0, 0)
                        if m1 < bMin then bMin <- m1
                        if m2 > bMax then bMax <- m2
            if bMin = Int32.MaxValue then bMin <- 0
            struct (sMin + bMin, sMax + bMax)
        | NodeKind.ExprParen | NodeKind.ExprTyped | NodeKind.ExprPrefix | NodeKind.ExprDo | NodeKind.ExprDoBang | NodeKind.ExprAssert | NodeKind.ExprLazy | NodeKind.ExprEager | NodeKind.ExprYieldOrReturn | NodeKind.ExprYieldOrReturnFrom ->
            let cG = if n.Left >= 0 && n.Left < a.NodeCount then baseId + n.Left else -1
            countLinearUsesInExpr arenas rev cG targetBindG (depth + 1)
        | NodeKind.ExprSeq ->
            let lG = if n.Left >= 0 && n.Left < a.NodeCount then baseId + n.Left else -1
            let rG = if n.Right >= 0 && n.Right < a.NodeCount then baseId + n.Right else -1
            // `check P else errExpr; rest` branches between `errExpr` and `rest`!
            if lG >= 0 && lG < rev.SyntaxNodeCount && rev.NodeKind.[lG] = NodeKind.ExprCheck then
                let chkN = a.Nodes.[n.Left]
                let pG = if chkN.Left >= 0 && chkN.Left < a.NodeCount then baseId + chkN.Left else -1
                let eG = if chkN.Right >= 0 && chkN.Right < a.NodeCount then baseId + chkN.Right else -1
                let struct (pMin, pMax) = countLinearUsesInExpr arenas rev pG targetBindG (depth + 1)
                let struct (rMin, rMax) = countLinearUsesInExpr arenas rev rG targetBindG (depth + 1)
                if eG >= 0 then
                    let struct (eMin, eMax) = countLinearUsesInExpr arenas rev eG targetBindG (depth + 1)
                    struct (pMin + min eMin rMin, pMax + max eMax rMax)
                else
                    struct (pMin + rMin, pMax + rMax)
            else
                let struct (lMin, lMax) = countLinearUsesInExpr arenas rev lG targetBindG (depth + 1)
                let struct (rMin, rMax) = countLinearUsesInExpr arenas rev rG targetBindG (depth + 1)
                struct (lMin + rMin, lMax + rMax)
        | NodeKind.ExprWhile | NodeKind.ExprWhileBang ->
            // Loop body executes 0..N times: any linear use inside body violates linearity (min=0, max>=2)!
            let cG = if n.Left >= 0 && n.Left < a.NodeCount then baseId + n.Left else -1
            let bG = if n.Right >= 0 && n.Right < a.NodeCount then baseId + n.Right else -1
            let struct (cMin, cMax) = countLinearUsesInExpr arenas rev cG targetBindG (depth + 1)
            let struct (_, bMax) = countLinearUsesInExpr arenas rev bG targetBindG (depth + 1)
            let effBMax = if bMax > 0 then max 2 bMax else 0
            struct (cMin, cMax + effBMax)
        | NodeKind.ExprFor ->
            let sG = if n.Right >= 2 && a.Extra.[n.Left + 1] >= 0 then baseId + a.Extra.[n.Left + 1] else -1
            let eG = if n.Right >= 3 && a.Extra.[n.Left + 2] >= 0 then baseId + a.Extra.[n.Left + 2] else -1
            let bG = if n.Right >= 4 && a.Extra.[n.Left + 3] >= 0 then baseId + a.Extra.[n.Left + 3] else -1
            let struct (sMin, sMax) = countLinearUsesInExpr arenas rev sG targetBindG (depth + 1)
            let struct (eMin, eMax) = countLinearUsesInExpr arenas rev eG targetBindG (depth + 1)
            let struct (_, bMax) = countLinearUsesInExpr arenas rev bG targetBindG (depth + 1)
            let effBMax = if bMax > 0 then max 2 bMax else 0
            struct (sMin + eMin, sMax + eMax + effBMax)
        | NodeKind.ExprForEach ->
            let sG = if n.Right >= 2 && a.Extra.[n.Left + 1] >= 0 then baseId + a.Extra.[n.Left + 1] else -1
            let bG = if n.Right >= 3 && a.Extra.[n.Left + 2] >= 0 then baseId + a.Extra.[n.Left + 2] else -1
            let struct (sMin, sMax) = countLinearUsesInExpr arenas rev sG targetBindG (depth + 1)
            let struct (_, bMax) = countLinearUsesInExpr arenas rev bG targetBindG (depth + 1)
            let effBMax = if bMax > 0 then max 2 bMax else 0
            struct (sMin, sMax + effBMax)
        | NodeKind.ExprApp | NodeKind.ExprInfix | NodeKind.ExprSet | NodeKind.ExprLongIdentSet | NodeKind.ExprDotSet | NodeKind.ExprIndexSet | NodeKind.ExprIndexGet | NodeKind.ExprCompExpr | NodeKind.ExprRecordField | NodeKind.ExprCheck ->
            let lG = if n.Left >= 0 && n.Left < a.NodeCount then baseId + n.Left else -1
            let rG = if n.Right >= 0 && n.Right < a.NodeCount then baseId + n.Right else -1
            let struct (lMin, lMax) = countLinearUsesInExpr arenas rev lG targetBindG (depth + 1)
            let struct (rMin, rMax) = countLinearUsesInExpr arenas rev rG targetBindG (depth + 1)
            struct (lMin + rMin, lMax + rMax)
        | NodeKind.ExprLambda ->
            // ExprLambda is LayoutSlice: body is Extra[Left + Right - 1]; a closure can execute 0..N times!
            let bG = if n.Right >= 1 && a.Extra.[n.Left + n.Right - 1] >= 0 then baseId + a.Extra.[n.Left + n.Right - 1] else -1
            let struct (_, bMax) = countLinearUsesInExpr arenas rev bG targetBindG (depth + 1)
            if bMax > 0 then struct (0, max 2 bMax) else struct (0, 0)
        | NodeKind.ExprTuple | NodeKind.ExprArray | NodeKind.ExprList | NodeKind.ExprRecord | NodeKind.ExprAnonRecd | NodeKind.ExprLetOrUse | NodeKind.ExprLetBang ->
            let mutable sMin = 0
            let mutable sMax = 0
            for i = 0 to n.Right - 1 do
                let cL = a.Extra.[n.Left + i]
                if cL >= 0 && cL < a.NodeCount then
                    let cG = baseId + cL
                    let struct (cMin, cMax) =
                        if rev.NodeKind.[cG] = NodeKind.Binding then
                            let bn = a.Nodes.[cL]
                            let rhsL = if bn.Right >= 2 then a.Extra.[bn.Left + 1] else -1
                            if rhsL >= 0 then countLinearUsesInExpr arenas rev (baseId + rhsL) targetBindG (depth + 1)
                            else struct (0, 0)
                        elif rev.NodeKind.[cG] = NodeKind.ExprAndBang then
                            let abL = a.Nodes.[cL].Left
                            if abL >= 0 && abL < a.NodeCount && byte (a.Nodes.[abL].Header &&& 0xFF) = NodeKind.Binding then
                                let bn = a.Nodes.[abL]
                                let rhsL = if bn.Right >= 2 then a.Extra.[bn.Left + 1] else -1
                                if rhsL >= 0 then countLinearUsesInExpr arenas rev (baseId + rhsL) targetBindG (depth + 1)
                                else struct (0, 0)
                            else struct (0, 0)
                        else countLinearUsesInExpr arenas rev cG targetBindG (depth + 1)
                    sMin <- sMin + cMin
                    sMax <- sMax + cMax
            struct (sMin, sMax)
        | NodeKind.Binding when n.Right >= 2 ->
            let rhsL = a.Extra.[n.Left + 1]
            if rhsL >= 0 then countLinearUsesInExpr arenas rev (baseId + rhsL) targetBindG (depth + 1)
            else struct (0, 0)
        | _ -> struct (0, 0)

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

/// Stage 2: Compact-Closed `Neg<'A>` & Value-Indexed `Frac<'A>` Verification
/// (`spec/negative-and-fractional-types.md`, `NegativeAndFractionalTypes.v`, `spec/rounding.md`).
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
        let nodeTy = revWs.NodeType
        let ts = rev.Types
        let frac = revWs.Fractional
        let obligations = revWs.Obligations

        // AVX2 vectorized zero-cost optionality pre-scan (`spec/negative-and-fractional-types.md` §1.1)
        let hasAnyDual =
            SimdScan.anyIntrinsicMod2 revWs.IntrinsicTag sn PhgIntrinsicModule.Neg PhgIntrinsicModule.Frac ||
            SimdScan.anyKind4 ts.Kinds ts.Count PhgTypeKind.Neg PhgTypeKind.Frac PhgTypeKind.Neg PhgTypeKind.Frac

        if not hasAnyDual then ()
        else
            if not frac.IsPrepared then frac.Prepare(sn)
            ws.EnsurePassScratch(sn)
            let diagReported = ws.PassBool0
            Array.Clear(diagReported, 0, sn)
            let reportDiag (g: int) (code: int) =
                if g >= 0 && g < sn && not diagReported.[g] then
                    diagReported.[g] <- true
                    ws.AddDiag(code, CompilerSeverity.Error, int nf.[g], so.[g], 0)

            // ----------------------------------------------------------------
            // 1. Index `Frac.alloc v` and `Neg.eta ()` producers -> bound dual patterns
            // ----------------------------------------------------------------
            let fracProducerNode = Dictionary<int, int>()   // dualBindG -> allocAppG
            let fracProducerVal = Dictionary<int, int>()    // dualBindG -> vExprG
            let negProducerNode = Dictionary<int, int>()    // dualBindG -> etaAppG

            let rec findDualPatInTuple (patG: int) (wantKind: byte) (depth: int) : int =
                if depth > 12 || patG < 0 || patG >= sn then -1
                else
                    let pf = int nf.[patG]
                    let pa = arenas.[pf]
                    let pn = pa.Nodes.[so.[patG]]
                    let pBase = rev.FileNodeBases.[pf]
                    match nk.[patG] with
                    | NodeKind.PatNamed ->
                        if nodeTy.[patG] >= 0 && nodeTy.[patG] < ts.Count && ts.Kinds.[ts.Find(nodeTy.[patG])] = wantKind then patG
                        else -1
                    | NodeKind.PatParen | NodeKind.PatTyped ->
                        if pn.Left >= 0 then findDualPatInTuple (pBase + pn.Left) wantKind (depth + 1) else -1
                    | NodeKind.PatTuple ->
                        let mutable found = -1
                        let mutable k = 0
                        while k < pn.Right && found < 0 do
                            let cL = pa.Extra.[pn.Left + k]
                            if cL >= 0 then found <- findDualPatInTuple (pBase + cL) wantKind (depth + 1)
                            k <- k + 1
                        found
                    | _ -> -1

            for g = 0 to sn - 1 do
                if nk.[g] = NodeKind.Binding then
                    let f = int nf.[g]
                    let a = arenas.[f]
                    let n = a.Nodes.[so.[g]]
                    let baseId = rev.FileNodeBases.[f]
                    if n.Right >= 2 && a.Extra.[n.Left] >= 0 && a.Extra.[n.Left + 1] >= 0 then
                        let hpG = baseId + a.Extra.[n.Left]
                        let rhsG = unwrapExpr arenas rev (baseId + a.Extra.[n.Left + 1])
                        if rhsG >= 0 && rhsG < sn && nk.[rhsG] = NodeKind.ExprApp then
                            let struct (ok, headG, args) = tryDecomposeOuterApp arenas rev rhsG
                            if ok then
                                let struct (modId, hf, opTok) = tryGetDualIntrinsic arenas rev headG
                                if modId = PhgIntrinsicModule.Frac && opTok >= 0 && spanEq (arenas.[hf].TokenSpan(opTok)) "alloc" && args.Length >= 1 then
                                    let dualPat = findDualPatInTuple hpG PhgTypeKind.Frac 0
                                    if dualPat >= 0 then
                                        fracProducerNode.[dualPat] <- rhsG
                                        fracProducerVal.[dualPat] <- args.[0]
                                elif modId = PhgIntrinsicModule.Neg && opTok >= 0 && spanEq (arenas.[hf].TokenSpan(opTok)) "eta" then
                                    let dualPat = findDualPatInTuple hpG PhgTypeKind.Neg 0
                                    if dualPat >= 0 then
                                        negProducerNode.[dualPat] <- rhsG

            // ----------------------------------------------------------------
            // 2. Strict Linear Multiplicity (`CCS8475`) for every `Neg<'A>` / `Frac<'A>` binding
            // ----------------------------------------------------------------
            for g = 0 to sn - 1 do
                let k = nk.[g]
                if (k = NodeKind.PatNamed || k = NodeKind.Binding) && nodeTy.[g] >= 0 && nodeTy.[g] < ts.Count && isDirectDualType ts nodeTy.[g] then
                    // Skip pattern directly inside a Binding that is itself counted (avoid double-checking)
                    let isDirectBindingPat =
                        k = NodeKind.PatNamed && par.[g] >= 0 && par.[g] < sn && nk.[par.[g]] = NodeKind.Binding &&
                        nodeTy.[par.[g]] >= 0 && nodeTy.[par.[g]] < ts.Count && isDirectDualType ts nodeTy.[par.[g]]
                    if not isDirectBindingPat then
                        // Find enclosing scope expression (body of `let`, lambda, or enclosing function `Binding` parameter)
                        let mutable scopeBodyG = -1
                        let mutable cur = par.[g]
                        let mutable prev = g
                        let mutable hops = 0
                        let mutable isFnParam = false
                        while cur >= 0 && cur < sn && scopeBodyG < 0 && hops < 16 do
                            let ck = nk.[cur]
                            if ck = NodeKind.PatLongIdent then
                                let cf = int nf.[cur]
                                let fl = byte ((arenas.[cf].Nodes.[so.[cur]].Header >>> 8) &&& 0xFF)
                                if fl = 1uy || fl = 2uy then isFnParam <- true
                            if ck = NodeKind.ExprLetOrUse || ck = NodeKind.ExprLetBang then
                                let cf = int nf.[cur]
                                let ca = arenas.[cf]
                                let cn = ca.Nodes.[so.[cur]]
                                if cn.Right >= 1 && ca.Extra.[cn.Left + cn.Right - 1] >= 0 then
                                    scopeBodyG <- rev.FileNodeBases.[cf] + ca.Extra.[cn.Left + cn.Right - 1]
                            elif ck = NodeKind.ExprLambda then
                                let cf = int nf.[cur]
                                let rL = arenas.[cf].Nodes.[so.[cur]].Right
                                if rL >= 0 then scopeBodyG <- rev.FileNodeBases.[cf] + rL
                            elif ck = NodeKind.Binding && cur <> g && isFnParam then
                                // Function parameter: check function body
                                let cf = int nf.[cur]
                                let ca = arenas.[cf]
                                let cn = ca.Nodes.[so.[cur]]
                                if cn.Right >= 2 && ca.Extra.[cn.Left + 1] >= 0 then
                                    scopeBodyG <- rev.FileNodeBases.[cf] + ca.Extra.[cn.Left + 1]
                            prev <- cur
                            cur <- par.[cur]
                            hops <- hops + 1

                        if scopeBodyG >= 0 then
                            let struct (minUses, maxUses) = countLinearUsesInExpr arenas rev scopeBodyG g 0
                            // Also check if references target parent Binding when g is PatNamed
                            let struct (minU, maxU) =
                                if minUses = 0 && maxUses = 0 && k = NodeKind.PatNamed && par.[g] >= 0 && nk.[par.[g]] = NodeKind.Binding then
                                    countLinearUsesInExpr arenas rev scopeBodyG par.[g] 0
                                else struct (minUses, maxUses)
                            if minU <> 1 || maxU <> 1 then
                                reportDiag g CompilerDiagCode.LinearInverseMultiplicityError

            // ----------------------------------------------------------------
            // 3. Baker Snake-Equation Cancellation, Tiered `Frac.discharge` (`CCS8477`),
            //    and `Neg.adjoint` Lossy Rounding Guard (`CCS8478`)
            // ----------------------------------------------------------------
            for g = 0 to sn - 1 do
                if nk.[g] = NodeKind.ExprApp then
                    let struct (ok, headG, args) = tryDecomposeOuterApp arenas rev g
                    if ok then
                        let struct (modId, hf, opTok) = tryGetDualIntrinsic arenas rev headG
                        if modId = PhgIntrinsicModule.Neg && opTok >= 0 then
                            let opSpan = arenas.[hf].TokenSpan(opTok)
                            if spanEq opSpan "eps" && args.Length >= 2 then
                                let negArg = unwrapExpr arenas rev args.[1]
                                let negBindG = if negArg >= 0 && negArg < sn then refT.[negArg] else -1
                                let prodG =
                                    match negProducerNode.TryGetValue(negBindG) with
                                    | true, p -> p
                                    | false, _ -> -1
                                let cancelled = prodG >= 0
                                frac.AddDualWire(PhgDualWire(prodG, g, args.[0], PhgDualWireKind.NegWire, 0uy, cancelled)) |> ignore
                            elif spanEq opSpan "adjoint" && args.Length >= 1 then
                                // Structural vs. numerical reversal check (`spec/rounding.md`, `CCS8478`)
                                let fnArg = unwrapExpr arenas rev args.[0]
                                let targetBodyRoot =
                                    if fnArg >= 0 && fnArg < sn && nk.[fnArg] = NodeKind.ExprLambda then fnArg
                                    elif fnArg >= 0 && fnArg < sn && refT.[fnArg] >= 0 && refT.[fnArg] < sn then refT.[fnArg]
                                    else -1
                                if targetBodyRoot >= 0 then
                                    let hasWitness =
                                        nk.[targetBodyRoot] = NodeKind.Binding && hasDeclAttr arenas rev targetBodyRoot "ExactReversal"B
                                    if not hasWitness then
                                        let mutable hasLossyFloat = false
                                        for x = 0 to sn - 1 do
                                            if not hasLossyFloat && isInsideSubtree par sn x targetBodyRoot then
                                                let xTy = nodeTy.[x]
                                                if xTy >= 0 && xTy < ts.Count then
                                                    let xk = ts.Kinds.[ts.Find(xTy)]
                                                    if xk = PhgTypeKind.Float32 || xk = PhgTypeKind.Float64 then
                                                        hasLossyFloat <- true
                                        if hasLossyFloat then
                                            reportDiag g CompilerDiagCode.NumericalReversalUnwitnessed
                        elif modId = PhgIntrinsicModule.Frac && opTok >= 0 then
                            let opSpan = arenas.[hf].TokenSpan(opTok)
                            if spanEq opSpan "discharge" && args.Length >= 2 then
                                let wExprG = unwrapExpr arenas rev args.[0]
                                let debtArgG = unwrapExpr arenas rev args.[1]
                                let debtBindG = if debtArgG >= 0 && debtArgG < sn then refT.[debtArgG] else -1
                                let prodG =
                                    match fracProducerNode.TryGetValue(debtBindG) with
                                    | true, p -> p
                                    | false, _ -> -1
                                let vExprG =
                                    match fracProducerVal.TryGetValue(debtBindG) with
                                    | true, v -> unwrapExpr arenas rev v
                                    | false, _ -> -1
                                if prodG >= 0 && vExprG >= 0 && wExprG >= 0 then
                                    let sameBinding =
                                        nk.[vExprG] = NodeKind.ExprIdent && nk.[wExprG] = NodeKind.ExprIdent &&
                                        refT.[vExprG] >= 0 && refT.[vExprG] = refT.[wExprG]
                                    let struct (vHas, vLo, vHi) = tryGetIntInterval arenas rev vExprG
                                    let struct (wHas, wLo, wHi) = tryGetIntInterval arenas rev wExprG
                                    if sameBinding || (vHas && wHas && vLo = vHi && wLo = wHi && vLo = wLo) then
                                        // Tier 0: statically cancelled (`v <> w` is unsat!)
                                        let cVal = if vHas then vLo else 0L
                                        obligations.Add(g, PhgObligationKind.FracValueDischarge, PhgObligationStatus.DischargedStatically, cVal, cVal, 1) |> ignore
                                        frac.AddDualWire(PhgDualWire(prodG, g, vExprG, PhgDualWireKind.FracWire, 0uy, true)) |> ignore
                                    elif vHas && wHas && (vHi < wLo || wHi < vLo) then
                                        // Tier 2: provably disjoint intervals -> Option A front-end sat trap (`CCS8477`)!
                                        obligations.Add(g, PhgObligationKind.FracValueDischarge, PhgObligationStatus.Violated, vLo, wLo, 1) |> ignore
                                        frac.AddDualWire(PhgDualWire(prodG, g, vExprG, PhgDualWireKind.FracWire, 2uy, false)) |> ignore
                                        reportDiag g CompilerDiagCode.FractionalValueDischargeUnsat
                                    else
                                        // Tier 1: dynamic value match -> runtime Result equality guard
                                        obligations.Add(g, PhgObligationKind.FracValueDischarge, PhgObligationStatus.PendingSolver, 0L, 0L, 0) |> ignore
                                        frac.AddDualWire(PhgDualWire(prodG, g, vExprG, PhgDualWireKind.FracWire, 1uy, false)) |> ignore

            // ----------------------------------------------------------------
            // 4. Zero-Residual Closed-Boundary Check (`CCS8476`)
            // ----------------------------------------------------------------
            for g = 0 to sn - 1 do
                if nk.[g] = NodeKind.ValDecl then
                    // Foreign externs cannot accept or return uncancelled Neg<'A> / Frac<'A>
                    if nodeTy.[g] >= 0 && nodeTy.[g] < ts.Count && containsDualType ts nodeTy.[g] 0 then
                        reportDiag g CompilerDiagCode.UncancelledNegativeResidual
                elif nk.[g] = NodeKind.Binding && (par.[g] < 0 || nk.[par.[g]] = NodeKind.LetDecl || nk.[par.[g]] = NodeKind.Module || nk.[par.[g]] = NodeKind.File) then
                    let isEntry = hasDeclAttr arenas rev g "EntryPoint"B
                    let f = int nf.[g]
                    let a = arenas.[f]
                    let n = a.Nodes.[so.[g]]
                    let isMainName =
                        if n.Right >= 1 && a.Extra.[n.Left] >= 0 then
                            let hp = a.Extra.[n.Left]
                            let tok =
                                if byte (a.Nodes.[hp].Header &&& 0xFF) = NodeKind.PatLongIdent && a.Nodes.[hp].Right >= 1 then
                                    a.Extra.[a.Nodes.[hp].Left]
                                else a.Nodes.[hp].Token
                            tok >= 0 && tok < a.TokenCount && spanEq (a.TokenSpan(tok)) "main"
                        else false
                    if isEntry || isMainName then
                        // Unwrap function return type of `main`
                        let mutable retTy = nodeTy.[g]
                        let mutable hops = 0
                        while retTy >= 0 && retTy < ts.Count && ts.Kinds.[ts.Find(retTy)] = PhgTypeKind.Fun && hops < 8 do
                            retTy <- ts.Data1.[ts.Find(retTy)]
                            hops <- hops + 1
                        if retTy >= 0 && retTy < ts.Count && containsDualType ts retTy 0 then
                            reportDiag g CompilerDiagCode.UncancelledNegativeResidual
