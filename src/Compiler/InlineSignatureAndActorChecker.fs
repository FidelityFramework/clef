module ClefCompilerService.InlineSignatureAndActorChecker

open System
open System.Collections.Generic
open System.Text
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker

let private fnv1aMix (h: uint64) (s: string) : uint64 =
    let mutable acc = h
    for i = 0 to s.Length - 1 do
        acc <- (acc ^^^ uint64 (byte s.[i])) * 1099511628211UL
    acc

let private extractBindingName (a: ParseArena) (bindLocalId: int) : string =
    if bindLocalId < 0 || bindLocalId >= a.NodeCount then ""
    else
        let n = a.Nodes.[bindLocalId]
        if n.Right < 1 then ""
        else
            let hp = a.Extra.[n.Left]
            if hp < 0 || hp >= a.NodeCount then ""
            else
                let pn = a.Nodes.[hp]
                match byte (pn.Header &&& 0xFF) with
                | NodeKind.PatNamed when pn.Token >= 0 && pn.Token < a.TokenCount -> a.TokenText(pn.Token)
                | NodeKind.PatTyped when pn.Left >= 0 && pn.Left < a.NodeCount ->
                    let inner = a.Nodes.[pn.Left]
                    if byte (inner.Header &&& 0xFF) = NodeKind.PatNamed && inner.Token >= 0 then a.TokenText(inner.Token) else ""
                | NodeKind.PatLongIdent when pn.Right >= 1 ->
                    let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                    let t =
                        if fl = 0uy then a.Extra.[pn.Left + pn.Right - 1]
                        elif fl = 1uy || fl = 2uy then a.Nodes.[a.Extra.[pn.Left]].Token
                        else pn.Token
                    if t >= 0 && t < a.TokenCount then a.TokenText(t) else ""
                | _ -> ""

let private collectAppChain (a: ParseArena) (localId: int) : struct (int * int[]) =
    let args = ResizeArray<int>(4)
    let mutable cur = localId
    let mutable guard = 0
    while cur >= 0 && cur < a.NodeCount && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprApp && guard < 16 do
        args.Add(a.Nodes.[cur].Right)
        cur <- a.Nodes.[cur].Left
        guard <- guard + 1
    args.Reverse()
    struct (cur, args.ToArray())

let private isDescendantOf (rev: PhgRevision) (nodeG: int) (ancestorG: int) : bool =
    let mutable cur = nodeG
    let mutable found = false
    let mutable guard = 0
    while cur >= 0 && cur < rev.SyntaxNodeCount && not found && guard < 64 do
        if cur = ancestorG then found <- true
        else cur <- rev.Parent.[cur]
        guard <- guard + 1
    found

/// Inspect tokens preceding a binding/expression for `[<RpcPriority(n)>]` or `[<SupervisedRpc(timeoutMs = k)>]`.
let private tryReadRpcAttr (a: ParseArena) (tokIdx: int) : struct (bool * int * bool * int) =
    // returns (hasPriority, prioVal, isSupervised, timeoutMs)
    let startT = max 0 (tokIdx - 14)
    let mutable hasPrio = false
    let mutable prioVal = 0
    let mutable isSup = false
    let mutable timeoutMs = 0
    let mutable t = startT
    while t < tokIdx do
        let txt = a.TokenText(t)
        if txt = "RpcPriority" then
            hasPrio <- true
            let mutable j = t + 1
            while j < min tokIdx (t + 5) do
                if a.Tokens.[j].Kind = TokKind.Int then
                    let mutable v = 0
                    if Int32.TryParse(a.TokenText(j), &v) then prioVal <- v
                    j <- tokIdx
                elif a.Tokens.[j].Kind = TokKind.Minus && j + 1 < tokIdx && a.Tokens.[j + 1].Kind = TokKind.Int then
                    let mutable v = 0
                    if Int32.TryParse(a.TokenText(j + 1), &v) then prioVal <- -v
                    j <- tokIdx
                j <- j + 1
        elif txt = "SupervisedRpc" then
            isSup <- true
            let mutable j = t + 1
            while j < min tokIdx (t + 8) do
                if a.Tokens.[j].Kind = TokKind.Int then
                    let mutable v = 0
                    if Int32.TryParse(a.TokenText(j), &v) then timeoutMs <- v
                    j <- tokIdx
                elif a.Tokens.[j].Kind = TokKind.Minus && j + 1 < tokIdx && a.Tokens.[j + 1].Kind = TokKind.Int then
                    let mutable v = 0
                    if Int32.TryParse(a.TokenText(j + 1), &v) then timeoutMs <- -v
                    j <- tokIdx
                j <- j + 1
        t <- t + 1
    struct (hasPrio, prioVal, isSup, timeoutMs)

/// Group A semantic checker covering:
///   1. Inline `signature ... end` conformance, abstract type opacity (`CCS8460`/`CCS8461`) & `CallableInterfaceDigest`
///      (`spec/namespace-and-module-signatures.md`).
///   2. Push-based `Observable<'T>` observer edges & `incremental { let! x = obs }` fusion (`spec/observable-computation.md`).
///   3. Actor synchronous RPC wait-for classification (`CCS8030`–`CCS8033`, `spec/synchronous-rpc-liveness.md`)
///      and Ariel scheduler API prohibition (`CCS8465`, `spec/scheduler-contract.md` §1).
/// Zero allocation when none of these constructs appear in the compilation unit!
let check (ws: CompilerWorkspace) (arenas: ParseArena[]) (rev: PhgRevision) : unit =
    let sn = rev.SyntaxNodeCount
    if sn <= 0 then ()
    else
        let ts = rev.Types
        let subs = rev.Substrates

        // Fast O(N) presence check so ordinary modules pay near-zero overhead!
        let mutable hasSig = false
        let mutable hasObs = false
        let mutable hasActorOrAriel = false
        let mutable i = 0
        while i < sn do
            let nk = rev.NodeKind.[i]
            if nk = NodeKind.SignatureDecl then hasSig <- true
            let modId = PhgIntrinsicTag.moduleOf rev.IntrinsicTag.[i]
            if modId = PhgIntrinsicModule.Observable || modId = PhgIntrinsicModule.Subscription then hasObs <- true
            elif modId = PhgIntrinsicModule.Actor || modId = PhgIntrinsicModule.Ariel then hasActorOrAriel <- true
            else
                let tk = ts.KindOf(rev.NodeType.[i])
                if tk = PhgTypeKind.Observable then hasObs <- true
                elif tk = PhgTypeKind.ActorRef then hasActorOrAriel <- true
            i <- i + 1

        // ====================================================================
        // 1. Inline Module Signatures (`spec/namespace-and-module-signatures.md`)
        // ====================================================================
        if hasSig then
            // Track `(abstractTypeName -> definingModuleNodeG)` and `(moduleName -> (modNodeG, exposedVals))`
            let abstractTypes = Dictionary<string, struct (int * HashSet<string>)>(StringComparer.Ordinal)
            let sigRestrictedModules = Dictionary<string, struct (int * HashSet<string>)>(StringComparer.Ordinal)

            for f = 0 to rev.FileCount - 1 do
                let a = arenas.[f]
                let fBase = rev.FileNodeBases.[f]
                for nid = 0 to a.NodeCount - 1 do
                    let n = a.Nodes.[nid]
                    let nk = byte (n.Header &&& 0xFF)
                    if nk = NodeKind.Module || nk = NodeKind.Namespace || nk = NodeKind.NestedModule then
                        let startIdx = if nk = NodeKind.NestedModule then 1 else 2
                        for ci = startIdx to n.Right - 1 do
                            let childId = a.Extra.[n.Left + ci]
                            if childId >= 0 && childId < a.NodeCount && byte (a.Nodes.[childId].Header &&& 0xFF) = NodeKind.SignatureDecl then
                                let sigNode = a.Nodes.[childId]
                                // Next sibling MUST be the constrained `NestedModule`!
                                if ci + 1 < n.Right then
                                    let modId = a.Extra.[n.Left + ci + 1]
                                    if modId >= 0 && modId < a.NodeCount && byte (a.Nodes.[modId].Header &&& 0xFF) = NodeKind.NestedModule then
                                        let modNode = a.Nodes.[modId]
                                        let modNameTok = modNode.Header >>> 16
                                        let modName = if modNameTok >= 0 && modNameTok < a.TokenCount then a.TokenText(modNameTok) else ""
                                        let modG = fBase + modId

                                        // Collect signature elements (`val` names and `type` names + abstractness)
                                        let sigVals = HashSet<string>(StringComparer.Ordinal)
                                        let sigTypes = Dictionary<string, bool>(StringComparer.Ordinal) // name -> isAbstract
                                        let mutable sigHash = 14695981039346656037UL
                                        sigHash <- fnv1aMix sigHash modName
                                        for si = 1 to sigNode.Right - 1 do
                                            let elId = a.Extra.[sigNode.Left + si]
                                            if elId >= 0 && elId < a.NodeCount then
                                                let el = a.Nodes.[elId]
                                                let ek = byte (el.Header &&& 0xFF)
                                                if ek = NodeKind.ValDecl then
                                                    let vTok = el.Header >>> 16
                                                    if vTok >= 0 && vTok < a.TokenCount then
                                                        let vn = a.TokenText(vTok)
                                                        sigVals.Add(vn) |> ignore
                                                        sigHash <- fnv1aMix sigHash ("val:" + vn)
                                                elif ek = NodeKind.TypesDecl then
                                                    for ti = 0 to el.Right - 1 do
                                                        let tdId = a.Extra.[el.Left + ti]
                                                        if tdId >= 0 && tdId < a.NodeCount then
                                                            let td = a.Nodes.[tdId]
                                                            let tTok = td.Header >>> 16
                                                            let tn = if tTok >= 0 && tTok < a.TokenCount then a.TokenText(tTok) else ""
                                                            let reprId = if td.Right >= 2 then a.Extra.[td.Left + 1] else -1
                                                            let isAbs =
                                                                reprId < 0 || reprId >= a.NodeCount ||
                                                                byte (a.Nodes.[reprId].Header &&& 0xFF) = NodeKind.ReprNone
                                                            if tn.Length > 0 then
                                                                sigTypes.[tn] <- isAbs
                                                                sigHash <- fnv1aMix sigHash ((if isAbs then "abs:" else "rev:") + tn)

                                        // Collect implementation elements from `modNode`
                                        let implVals = HashSet<string>(StringComparer.Ordinal)
                                        let implTypes = Dictionary<string, HashSet<string>>(StringComparer.Ordinal) // typeName -> fieldNames
                                        let mutable abiDigest = 14695981039346656037UL
                                        for mi = 1 to modNode.Right - 1 do
                                            let declId = a.Extra.[modNode.Left + mi]
                                            if declId >= 0 && declId < a.NodeCount then
                                                let decl = a.Nodes.[declId]
                                                let dk = byte (decl.Header &&& 0xFF)
                                                if dk = NodeKind.LetDecl then
                                                    for bi = 0 to decl.Right - 1 do
                                                        let bId = a.Extra.[decl.Left + bi]
                                                        let bn = extractBindingName a bId
                                                        if bn.Length > 0 then
                                                            implVals.Add(bn) |> ignore
                                                            if sigVals.Contains(bn) then
                                                                let bG = fBase + bId
                                                                let bTyStr = rev.Types.FormatType(rev.NodeType.[bG])
                                                                abiDigest <- fnv1aMix abiDigest (bn + ":" + bTyStr)
                                                elif dk = NodeKind.ValDecl then
                                                    let vTok = decl.Header >>> 16
                                                    if vTok >= 0 && vTok < a.TokenCount then
                                                        let vn = a.TokenText(vTok)
                                                        if vn.Length > 0 then
                                                            implVals.Add(vn) |> ignore
                                                            if sigVals.Contains(vn) then
                                                                let vG = fBase + declId
                                                                let vTyStr = rev.Types.FormatType(rev.NodeType.[vG])
                                                                abiDigest <- fnv1aMix abiDigest (vn + ":" + vTyStr)
                                                elif dk = NodeKind.TypesDecl then
                                                    for ti = 0 to decl.Right - 1 do
                                                        let tdId = a.Extra.[decl.Left + ti]
                                                        if tdId >= 0 && tdId < a.NodeCount then
                                                            let td = a.Nodes.[tdId]
                                                            let tTok = td.Header >>> 16
                                                            let tn = if tTok >= 0 && tTok < a.TokenCount then a.TokenText(tTok) else ""
                                                            let flds = HashSet<string>(StringComparer.Ordinal)
                                                            if td.Right >= 2 then
                                                                let reprId = a.Extra.[td.Left + 1]
                                                                if reprId >= 0 && reprId < a.NodeCount then
                                                                    let rn = a.Nodes.[reprId]
                                                                    if byte (rn.Header &&& 0xFF) = NodeKind.ReprRecord then
                                                                        for fi = 0 to rn.Right - 1 do
                                                                            let rfId = a.Extra.[rn.Left + fi]
                                                                            if rfId >= 0 && rfId < a.NodeCount then
                                                                                let rfTok = a.Nodes.[rfId].Token
                                                                                if rfTok >= 0 && rfTok < a.TokenCount then
                                                                                    let fnm = a.TokenText(rfTok)
                                                                                    flds.Add(fnm) |> ignore
                                                                                    abiDigest <- fnv1aMix abiDigest (tn + "." + fnm)
                                                            if tn.Length > 0 then implTypes.[tn] <- flds

                                        // Check signature conformance: every `val` and `type` in signature must exist in module!
                                        for reqVal in sigVals do
                                            if not (implVals.Contains(reqVal)) then
                                                ws.AddDiag(CompilerDiagCode.SignatureConformanceError, CompilerSeverity.Error, f, childId, 0)
                                        let mutable absCount = 0
                                        for kv in sigTypes do
                                            if not (implTypes.ContainsKey(kv.Key)) then
                                                ws.AddDiag(CompilerDiagCode.SignatureConformanceError, CompilerSeverity.Error, f, childId, 0)
                                            elif kv.Value then
                                                absCount <- absCount + 1
                                                abstractTypes.[kv.Key] <- struct (modG, implTypes.[kv.Key])

                                        if modName.Length > 0 then
                                            sigRestrictedModules.[modName] <- struct (modG, sigVals)
                                        subs.AddSignature(PhgSignatureEntry(modName, fBase + childId, sigHash, abiDigest, absCount, sigVals.Count)) |> ignore
                                    else
                                        ws.AddDiag(CompilerDiagCode.SignatureConformanceError, CompilerSeverity.Error, f, childId, 0)
                                else
                                    ws.AddDiag(CompilerDiagCode.SignatureConformanceError, CompilerSeverity.Error, f, childId, 0)

            // Enforce abstract type opacity (`CCS8461`) & hidden member access (`CCS8460`) for clients outside defining module!
            if abstractTypes.Count > 0 || sigRestrictedModules.Count > 0 then
                for f = 0 to rev.FileCount - 1 do
                    let a = arenas.[f]
                    let fBase = rev.FileNodeBases.[f]
                    for nid = 0 to a.NodeCount - 1 do
                        let n = a.Nodes.[nid]
                        let nk = byte (n.Header &&& 0xFF)
                        let g = fBase + nid
                        // A. Client accessing concealed member of signature-constrained module (`Mod.hiddenVal`)
                        if nk = NodeKind.ExprLongIdent && n.Right >= 2 && sigRestrictedModules.Count > 0 then
                            let headNm = a.TokenText(a.Extra.[n.Left])
                            let memNm = a.TokenText(a.Extra.[n.Left + 1])
                            let mutable entry = struct (-1, null)
                            if sigRestrictedModules.TryGetValue(headNm, &entry) then
                                let struct (defModG, exposedVals) = entry
                                if not (isDescendantOf rev g defModG) && not (exposedVals.Contains(memNm)) then
                                    ws.AddDiag(CompilerDiagCode.SignatureConformanceError, CompilerSeverity.Error, f, nid, 0)
                            // Also check `h.fd` parsed as `ExprLongIdent` when `h` has an abstract type!
                            if abstractTypes.Count > 0 then
                                for kv in abstractTypes do
                                    let struct (defModG, concealedFields) = kv.Value
                                    if concealedFields.Contains(memNm) && not (isDescendantOf rev g defModG) then
                                        // Check if receiver identifier has the abstract record type
                                        let rTy = ts.Find(rev.NodeType.[g])
                                        let isOwnerRec =
                                            let tgt = rev.RefTarget.[g]
                                            if tgt >= 0 && tgt < sn then
                                                let tTy = ts.Find(rev.NodeType.[tgt])
                                                ts.Kinds.[tTy] = PhgTypeKind.Record || ts.Kinds.[tTy] = PhgTypeKind.NamedApp
                                            else false
                                        // If receiver is NOT the module name itself, accessing concealed field is CCS8461!
                                        if not (sigRestrictedModules.ContainsKey(headNm)) && (isOwnerRec || rTy >= 0) then
                                            ws.AddDiag(CompilerDiagCode.AbstractTypeOpaqueViolation, CompilerSeverity.Error, f, nid, 0)
                        // B. Client using `ExprDotGet` on a concealed field of an abstract type (`h.fd`)
                        elif nk = NodeKind.ExprDotGet && abstractTypes.Count > 0 then
                            let fieldNm = if n.Token >= 0 && n.Token < a.TokenCount then a.TokenText(n.Token) else ""
                            for kv in abstractTypes do
                                let struct (defModG, concealedFields) = kv.Value
                                if concealedFields.Contains(fieldNm) && not (isDescendantOf rev g defModG) then
                                    ws.AddDiag(CompilerDiagCode.AbstractTypeOpaqueViolation, CompilerSeverity.Error, f, nid, 0)
                        // C. Client constructing concealed record literal `{ fd = ... }` outside defining module
                        elif nk = NodeKind.ExprRecord && abstractTypes.Count > 0 then
                            let hasCopy = byte ((n.Header >>> 8) &&& 0xFF) <> 0uy
                            let startIdx = if hasCopy && n.Right >= 1 then 1 else 0
                            for fi = startIdx to n.Right - 1 do
                                let rfId = a.Extra.[n.Left + fi]
                                if rfId >= 0 && rfId < a.NodeCount then
                                    let rf = a.Nodes.[rfId]
                                    if rf.Left >= 0 && rf.Left < a.NodeCount then
                                        let idn = a.Nodes.[rf.Left]
                                        let fnm =
                                            if idn.Right >= 1 then a.TokenText(a.Extra.[idn.Left + idn.Right - 1])
                                            elif idn.Token >= 0 then a.TokenText(idn.Token)
                                            else ""
                                        for kv in abstractTypes do
                                            let struct (defModG, concealedFields) = kv.Value
                                            if concealedFields.Contains(fnm) && not (isDescendantOf rev g defModG) then
                                                ws.AddDiag(CompilerDiagCode.AbstractTypeOpaqueViolation, CompilerSeverity.Error, f, nid, 0)

        // ====================================================================
        // 2. Observable<'T> Subscription & Incremental Fusion (`observable-computation.md`)
        // ====================================================================
        if hasObs then
            for f = 0 to rev.FileCount - 1 do
                let a = arenas.[f]
                let fBase = rev.FileNodeBases.[f]
                for nid = 0 to a.NodeCount - 1 do
                    let n = a.Nodes.[nid]
                    let nk = byte (n.Header &&& 0xFF)
                    if nk = NodeKind.ExprLetBang && n.Right >= 2 then
                        // `let! r = sensorEvents` inside `incremental { ... }` -> record fusion edge!
                        let bId = a.Extra.[n.Left]
                        if bId >= 0 && bId < a.NodeCount && a.Nodes.[bId].Right >= 2 then
                            let rhsId = a.Extra.[a.Nodes.[bId].Left + 1]
                            if rhsId >= 0 && rhsId < a.NodeCount then
                                let rhsG = fBase + rhsId
                                if ts.KindOf(rev.NodeType.[rhsG]) = PhgTypeKind.Observable then
                                    subs.AddObservableEdge(PhgObservableEdge(rhsG, fBase + nid, true)) |> ignore
                    elif nk = NodeKind.ExprApp then
                        let parentG = rev.Parent.[fBase + nid]
                        let parentIsApp = parentG >= 0 && parentG < sn && rev.NodeKind.[parentG] = NodeKind.ExprApp && fBase + a.Nodes.[parentG - fBase].Left = fBase + nid
                        if not parentIsApp then
                            let struct (headId, args) = collectAppChain a nid
                            if headId >= 0 && headId < a.NodeCount then
                                let headG = fBase + headId
                                if PhgIntrinsicTag.moduleOf rev.IntrinsicTag.[headG] = PhgIntrinsicModule.Observable then
                                    let hn = a.Nodes.[headId]
                                    if byte (hn.Header &&& 0xFF) = NodeKind.ExprLongIdent && hn.Right >= 2 then
                                        let mem = a.TokenText(a.Extra.[hn.Left + hn.Right - 1])
                                        if mem = "subscribe" && args.Length >= 2 then
                                            subs.AddObservableEdge(PhgObservableEdge(fBase + args.[1], fBase + args.[0], false)) |> ignore

        // ====================================================================
        // 3. Actor Synchronous RPC Wait-For Classification & Ariel Scheduler Contract
        //    (`spec/synchronous-rpc-liveness.md`, `spec/scheduler-contract.md`)
        // ====================================================================
        if hasActorOrAriel then
            // Track actor priorities and directed wait-for edges: caller -> (callee, siteF, siteLocal, siteG, hasPrio, prioVal, isSup, timeoutMs)
            let actorPriorities = Dictionary<string, int>(StringComparer.Ordinal)
            let waitEdges = ResizeArray<struct (string * string * int * int * int * bool * int * bool * int)>()

            // First pass: check forbidden `Ariel.*` calls (CCS8465) & collect `[<RpcPriority(n)>]` on actor bindings
            for f = 0 to rev.FileCount - 1 do
                let a = arenas.[f]
                let fBase = rev.FileNodeBases.[f]
                for nid = 0 to a.NodeCount - 1 do
                    let g = fBase + nid
                    if PhgIntrinsicTag.moduleOf rev.IntrinsicTag.[g] = PhgIntrinsicModule.Ariel then
                        ws.AddDiag(CompilerDiagCode.SchedulerApiForbidden, CompilerSeverity.Error, f, nid, 0)
                    let n = a.Nodes.[nid]
                    if byte (n.Header &&& 0xFF) = NodeKind.Binding then
                        let bn = extractBindingName a nid
                        if bn.Length > 0 then
                            let struct (hasPrio, prioVal, _, _) = tryReadRpcAttr a n.Token
                            if hasPrio then actorPriorities.[bn] <- prioVal

            // Second pass: collect all synchronous RPC call sites (`Actor.postAndReply callee msg` / `Actor.ask callee msg`)
            for f = 0 to rev.FileCount - 1 do
                let a = arenas.[f]
                let fBase = rev.FileNodeBases.[f]
                for nid = 0 to a.NodeCount - 1 do
                    let n = a.Nodes.[nid]
                    if byte (n.Header &&& 0xFF) = NodeKind.ExprApp then
                        let g = fBase + nid
                        let parentG = rev.Parent.[g]
                        let parentIsApp = parentG >= 0 && parentG < sn && rev.NodeKind.[parentG] = NodeKind.ExprApp && fBase + a.Nodes.[parentG - fBase].Left = g
                        if not parentIsApp then
                            let struct (headId, args) = collectAppChain a nid
                            if headId >= 0 && headId < a.NodeCount then
                                let headG = fBase + headId
                                if PhgIntrinsicTag.moduleOf rev.IntrinsicTag.[headG] = PhgIntrinsicModule.Actor then
                                    let hn = a.Nodes.[headId]
                                    if byte (hn.Header &&& 0xFF) = NodeKind.ExprLongIdent && hn.Right >= 2 then
                                        let mem = a.TokenText(a.Extra.[hn.Left + hn.Right - 1])
                                        if (mem = "postAndReply" || mem = "ask") && args.Length >= 1 then
                                            // Find enclosing caller actor binding name & attributes
                                            let mutable cur = g
                                            let mutable callerName = "<root>"
                                            let mutable attrTok = n.Token
                                            let mutable guard = 0
                                            while cur >= 0 && cur < sn && guard < 64 do
                                                if rev.NodeKind.[cur] = NodeKind.Binding then
                                                    let bn = extractBindingName a (cur - fBase)
                                                    if bn.Length > 0 then
                                                        callerName <- bn
                                                        attrTok <- a.Nodes.[cur - fBase].Token
                                                        guard <- 64
                                                cur <- rev.Parent.[cur]
                                                guard <- guard + 1
                                            let calleeArg = a.Nodes.[args.[0]]
                                            let calleeName =
                                                let ck = byte (calleeArg.Header &&& 0xFF)
                                                if ck = NodeKind.ExprIdent && calleeArg.Token >= 0 then a.TokenText(calleeArg.Token)
                                                elif ck = NodeKind.ExprConst && calleeArg.Token >= 0 && a.Tokens.[calleeArg.Token].Kind = TokKind.String then
                                                    let raw = a.TokenText(calleeArg.Token)
                                                    if raw.Length >= 2 && raw.[0] = '"' then raw.Substring(1, raw.Length - 2) else raw
                                                else ""
                                            let struct (hasPrio, prioVal, isSup, timeoutMs) = tryReadRpcAttr a attrTok
                                            waitEdges.Add(struct (callerName, calleeName, f, nid, g, hasPrio, prioVal, isSup, timeoutMs))

            // Build adjacency map for unsupervised wait-for graph `W`
            let adj = Dictionary<string, List<string>>(StringComparer.Ordinal)
            for struct (caller, callee, _, _, _, _, _, isSup, _) in waitEdges do
                if not isSup && callee.Length > 0 then
                    let mutable lst = null
                    if not (adj.TryGetValue(caller, &lst)) then
                        lst <- List<string>()
                        adj.[caller] <- lst
                    lst.Add(callee)

            let reaches (startActor: string) (targetActor: string) : bool =
                let visited = HashSet<string>(StringComparer.Ordinal)
                let stack = Stack<string>()
                let mutable firstOut = null
                if adj.TryGetValue(startActor, &firstOut) then
                    for nxt in firstOut do stack.Push(nxt)
                let mutable hit = false
                while stack.Count > 0 && not hit do
                    let u = stack.Pop()
                    if String.Equals(u, targetActor, StringComparison.Ordinal) then
                        hit <- true
                    elif visited.Add(u) then
                        let mutable outs = null
                        if adj.TryGetValue(u, &outs) then
                            for v in outs do stack.Push(v)
                hit

            // Classify every synchronous RPC call site (`Phase5InteractiveAndConcurrency.check_rpc_site`)
            for struct (caller, callee, f, nid, g, hasPrio, prioVal, isSup, timeoutMs) in waitEdges do
                if isSup then
                    if timeoutMs <= 0 then
                        ws.AddDiag(CompilerDiagCode.RpcBadSupervisedTimeout, CompilerSeverity.Error, f, nid, 0)
                    else
                        ws.AddDiag(CompilerDiagCode.RegionUnavailableOnTarget, CompilerSeverity.Warning, f, nid, 0)
                    subs.AddRpcSite(PhgRpcSite(g, caller, callee, PhgWaitClass.RequestedSupervision, 0, timeoutMs)) |> ignore
                elif callee.Length = 0 then
                    ws.AddDiag(CompilerDiagCode.RegionUnavailableOnTarget, CompilerSeverity.Warning, f, nid, 0)
                    subs.AddRpcSite(PhgRpcSite(g, caller, callee, PhgWaitClass.UnresolvedRouting, 0, 0)) |> ignore
                else
                    // Check explicit `[<RpcPriority(n)>]` against callee priority first (`CCS8032`)
                    let mutable calleePrio = 0
                    let calleeHasPrio = actorPriorities.TryGetValue(callee, &calleePrio)
                    let effCallerHasPrio, effCallerPrio =
                        if hasPrio then true, prioVal
                        else
                            let mutable cp = 0
                            if actorPriorities.TryGetValue(caller, &cp) then true, cp
                            else false, 0
                    if effCallerHasPrio && calleeHasPrio then
                        if effCallerPrio < calleePrio then
                            subs.AddRpcSite(PhgRpcSite(g, caller, callee, PhgWaitClass.OrderedCyclic, effCallerPrio, 0)) |> ignore
                        else
                            ws.AddDiag(CompilerDiagCode.RpcPriorityContradicted, CompilerSeverity.Error, f, nid, 0)
                            subs.AddRpcSite(PhgRpcSite(g, caller, callee, PhgWaitClass.UnprovedWaitOrder, effCallerPrio, 0)) |> ignore
                    elif reaches callee caller || String.Equals(caller, callee, StringComparison.Ordinal) then
                        // Directed cycle in `W` without strictly-increasing priority ordering -> CCS8031!
                        ws.AddDiag(CompilerDiagCode.RegionLifetimeEscape, CompilerSeverity.Error, f, nid, 0)
                        subs.AddRpcSite(PhgRpcSite(g, caller, callee, PhgWaitClass.UnprovedWaitOrder, 0, 0)) |> ignore
                    else
                        subs.AddRpcSite(PhgRpcSite(g, caller, callee, PhgWaitClass.AcyclicStatic, 0, 0)) |> ignore
