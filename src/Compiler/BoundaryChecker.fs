module ClefCompilerService.BoundaryChecker

open System
open System.Collections.Generic
open System.Text
open ClefArena.SyntaxKinds
open ClefArena.ArenaBuilder
open Fidelity.PHG.GeneratedBoundaryPlan
open Fidelity.PHG.GeneratedAccessLattice
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgBehavioralStores
open Fidelity.PHG.PhgBoundaryStore
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker

/// Borrowed-view typestate entry driven by Rocq `stepBorrowState`.
[<Struct>]
type private BorrowEntry =
    val State: byte        // 0=Unbound, 1=Live, 2=Invalidated, 3=Error
    val OwnerDefG: int     // Canonical definition global node ID of owning handle
    val SourceExtId: int   // ExternId that produced this borrowed view
    new(state, ownerDefG, sourceExtId) =
        { State = state; OwnerDefG = ownerDefG; SourceExtId = sourceExtId }

/// Owned-handle typestate entry driven by Rocq `stepOwnedState`.
[<Struct>]
type private OwnedEntry =
    val State: byte           // 0=Unacquired, 1=Live, 2=Retired, 3=Error
    val ReleaseExtId: int     // ExternId of required release function
    val ReleaseParamOrd: int  // C ABI param ordinal of handle in release function
    val IsOptionWrapper: bool // true if still wrapped in `option<CHandle<'T>>` before match unwrap
    val DeclFileIdx: int
    val DeclLocalNode: int
    new(state, relExtId, relOrd, isOpt, declFile, declNode) =
        { State = state
          ReleaseExtId = relExtId
          ReleaseParamOrd = relOrd
          IsOptionWrapper = isOpt
          DeclFileIdx = declFile
          DeclLocalNode = declNode }

/// Return result classification of evaluating a Clef expression in the boundary typestate machine.
[<Struct>]
type private ExprOutcome =
    val Kind: byte     // 0=None, 1=OwnedHandle, 2=BorrowedView, 3=VarRef
    val Aux0: int      // Owned: relExtId | Borrowed: ownerDefG | VarRef: defG
    val Aux1: int      // Owned: relParamOrd | Borrowed: sourceExtId
    val IsOpt: bool
    new(kind, aux0, aux1, isOpt) =
        { Kind = kind; Aux0 = aux0; Aux1 = aux1; IsOpt = isOpt }
    static member Empty = ExprOutcome(0uy, -1, -1, false)

/// Mutable per-path typestate environment (cloned on `if` / `match` branch splits).
[<Sealed>]
type private TsEnv() =
    let owned = Dictionary<int, OwnedEntry>()
    let borrowed = Dictionary<int, BorrowEntry>()

    member _.Owned = owned
    member _.Borrowed = borrowed

    member _.Clone() : TsEnv =
        let next = TsEnv()
        for kv in owned do next.Owned.[kv.Key] <- kv.Value
        for kv in borrowed do next.Borrowed.[kv.Key] <- kv.Value
        next

let private unwrapExprParen (a: inref<ParseArena>) (nid: int) : int =
    let mutable cur = nid
    let mutable g = 0
    while cur >= 0 && cur < a.NodeCount && g < 16 &&
          byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprParen && a.Nodes.[cur].Left >= 0 do
        cur <- a.Nodes.[cur].Left
        g <- g + 1
    cur

let private unwrapPatNamed (a: inref<ParseArena>) (patId: int) : int =
    let mutable cur = patId
    let mutable g = 0
    while cur >= 0 && cur < a.NodeCount && g < 16 do
        g <- g + 1
        let p = a.Nodes.[cur]
        match byte (p.Header &&& 0xFF) with
        | NodeKind.PatParen | NodeKind.PatTyped -> cur <- p.Left
        | NodeKind.PatAttrib -> cur <- p.Right
        | NodeKind.PatNamed -> g <- 100
        | _ -> cur <- -1; g <- 100
    cur

let private getIdentName (a: inref<ParseArena>) (nid: int) : string =
    if nid < 0 || nid >= a.NodeCount then ""
    else
        let n = a.Nodes.[nid]
        match byte (n.Header &&& 0xFF) with
        | NodeKind.PatLongIdent | NodeKind.ExprLongIdent when n.Right >= 1 ->
            let tok = a.Extra.[n.Left + n.Right - 1]
            if tok >= 0 && tok < a.TokenCount then Encoding.UTF8.GetString(a.TokenSpan(tok)) else ""
        | _ when n.Token >= 0 && n.Token < a.TokenCount ->
            Encoding.UTF8.GetString(a.TokenSpan(n.Token))
        | _ -> ""

/// Classify a match arm pattern as `Some <patNamedLocal>` (`1uy`), `None` (`2uy`), or other (`0uy`).
let private classifyOptionPattern (a: inref<ParseArena>) (patId: int) : struct (byte * int) =
    let mutable cur = patId
    let mutable g = 0
    while cur >= 0 && cur < a.NodeCount && g < 8 && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.PatParen do
        cur <- a.Nodes.[cur].Left
        g <- g + 1
    if cur < 0 || cur >= a.NodeCount then struct (0uy, -1)
    else
        let p = a.Nodes.[cur]
        let pk = byte (p.Header &&& 0xFF)
        if pk = NodeKind.PatLongIdent then
            if p.Right >= 2 then
                let headName = getIdentName &a a.Extra.[p.Left]
                if headName = "Some" then
                    struct (1uy, unwrapPatNamed &a a.Extra.[p.Left + 1])
                else struct (0uy, -1)
            else
                let nm = getIdentName &a cur
                if nm = "None" then struct (2uy, -1) else struct (0uy, -1)
        elif pk = NodeKind.PatNamed && getIdentName &a cur = "None" then
            struct (2uy, -1)
        else struct (0uy, -1)

/// Exact min/max integer bounds for a C ABI carrier width (`Sint(w)` / `Uint(w)`).
let private tryCarrierIntBounds (carrierTag: byte) (widthTag: int) : struct (bool * int64 * int64 * int) =
    match carrierTag, widthTag with
    | BoundaryCarrierTag.Sint, 0 -> struct (true, -128L, 127L, 8)
    | BoundaryCarrierTag.Sint, 1 -> struct (true, -32768L, 32767L, 16)
    | BoundaryCarrierTag.Sint, 2 -> struct (true, int64 Int32.MinValue, int64 Int32.MaxValue, 32)
    | BoundaryCarrierTag.Sint, 3 -> struct (true, Int64.MinValue, Int64.MaxValue, 64)
    | BoundaryCarrierTag.Uint, 0 -> struct (true, 0L, 255L, 8)
    | BoundaryCarrierTag.Uint, 1 -> struct (true, 0L, 65535L, 16)
    | BoundaryCarrierTag.Uint, 2 -> struct (true, 0L, int64 UInt32.MaxValue, 32)
    | BoundaryCarrierTag.Uint, 3 -> struct (true, 0L, Int64.MaxValue, 64)
    | _ -> struct (false, 0L, 0L, 0)

[<Sealed>]
type private BoundaryCheckCtx
    (ws: CompilerWorkspace,
     arenas: ParseArena[],
     fileCount: int,
     fileNodeBases: int[],
     sn: int,
     regBits: int,
     refineFromEnclosingGuards: int -> int -> int64 -> int64 -> bool -> struct (int64 * int64 * bool * bool)) =
    let revWs = ws.RevWs
    let boundaries = revWs.Boundaries
    let ts = revWs.Types
    let obligations = revWs.Obligations

    member private _.AddDiag(code: int, fIdx: int, localNode: int) =
        ws.AddDiag(code, CompilerSeverity.Error, fIdx, localNode, 0)

    member private _.TryResolveVarDefG(fIdx: int, localNode: int) : int =
        let a = &arenas.[fIdx]
        let cur = unwrapExprParen &a localNode
        if cur < 0 || cur >= a.NodeCount then -1
        else
            let g = fileNodeBases.[fIdx] + cur
            if g >= 0 && g < sn then revWs.RefTarget.[g] else -1

    member private this.CheckArgAccessKind(fIdx: int, argLocal: int, param: PhgBoundaryParam) =
        if param.RoleTag = BoundaryRoleTag.ByRef then
            let argG = fileNodeBases.[fIdx] + argLocal
            if argG >= 0 && argG < sn then
                let tyRoot = ts.Find(revWs.NodeType.[argG])
                if tyRoot >= 0 && tyRoot < ts.Count then
                    let callerMask =
                        match ts.Kinds.[tyRoot] with
                        | PhgTypeKind.ReadOnlyView
                        | PhgTypeKind.String -> AccessMaskBits.ReadOnly
                        | PhgTypeKind.ByRef when ts.Data1.[tyRoot] = 1 -> AccessMaskBits.ReadOnly
                        | PhgTypeKind.Array
                        | PhgTypeKind.ByteArray
                        | PhgTypeKind.ByRef -> AccessMaskBits.ReadWrite
                        | _ -> AccessMaskBits.Neither
                    if callerMask <> AccessMaskBits.Neither then
                        let targetMask = boundaryAccessToMask param.AccessTag
                        if not (canConvertMask callerMask targetMask) then
                            this.AddDiag(CompilerDiagCode.AccessKindWidening, fIdx, argLocal)

    member private this.CheckArgAbiWidth(fIdx: int, siteLocal: int, argLocal: int, param: PhgBoundaryParam) =
        let struct (isInt, minAllowed, maxAllowed, targetBits) = tryCarrierIntBounds param.CarrierTag param.WidthOrAux
        if isInt then
            let fileBase = fileNodeBases.[fIdx]
            let siteG = fileBase + siteLocal
            let argG = fileBase + argLocal
            if argG >= 0 && argG < sn then
                let argTk = ts.KindOf(revWs.NodeType.[argG])
                let srcBits, srcSigned =
                    match argTk with
                    | PhgTypeKind.Int8   -> 8, true
                    | PhgTypeKind.UInt8  -> 8, false
                    | PhgTypeKind.Int16  -> 16, true
                    | PhgTypeKind.UInt16 -> 16, false
                    | PhgTypeKind.Int32  -> 32, true
                    | PhgTypeKind.UInt32 -> 32, false
                    | PhgTypeKind.Int64  -> 64, true
                    | PhgTypeKind.UInt64 -> 64, false
                    | PhgTypeKind.Int | PhgTypeKind.NativeInt -> regBits, true
                    | PhgTypeKind.UInt | PhgTypeKind.UNativeInt -> regBits, false
                    | _ -> 0, true
                let targetSigned = (param.CarrierTag = BoundaryCarrierTag.Sint)
                let needsCheck =
                    srcBits > 0 &&
                    (srcBits > targetBits || (srcSigned <> targetSigned && srcBits >= targetBits))
                if needsCheck then
                    let initHas = Bitset.test revWs.RangeValid argG
                    let initLo = if initHas then revWs.RangeMin.[argG] else 1L
                    let initHi = if initHas then revWs.RangeMax.[argG] else 0L
                    let struct (lo, hi, hasBounds, _) = refineFromEnclosingGuards siteG argG initLo initHi initHas
                    let auxBits = targetBits ||| (if targetSigned then 0x100 else 0)
                    if hasBounds then
                        if lo >= minAllowed && hi <= maxAllowed then
                            obligations.Add(siteG, PhgObligationKind.RangeBounds, PhgObligationStatus.DischargedStatically, lo, hi, auxBits) |> ignore
                        elif hi < minAllowed || lo > maxAllowed || (lo = hi && (lo < minAllowed || hi > maxAllowed)) then
                            obligations.Add(siteG, PhgObligationKind.RangeBounds, PhgObligationStatus.Violated, lo, hi, auxBits) |> ignore
                            this.AddDiag(CompilerDiagCode.RangeOverflow, fIdx, argLocal)
                        else
                            obligations.Add(siteG, PhgObligationKind.RangeBounds, PhgObligationStatus.PendingSolver, lo, hi, auxBits) |> ignore
                    else
                        obligations.Add(siteG, PhgObligationKind.RangeBounds, PhgObligationStatus.PendingSolver, 1L, 0L, auxBits) |> ignore

    member private _.InvalidateBorrowsForOwner(env: TsEnv, ownerDefG: int, invExtId: int, invParamOrd: int, isOwnerRelease: bool) =
        if ownerDefG >= 0 && env.Borrowed.Count > 0 then
            let toUpdate = ResizeArray<struct (int * BorrowEntry)>(4)
            for kv in env.Borrowed do
                let be = kv.Value
                if be.OwnerDefG = ownerDefG then
                    let shouldInv =
                        if isOwnerRelease then true
                        else
                            let srcExt = boundaries.Externs.[be.SourceExtId]
                            let mutable matched = false
                            for k = 0 to srcExt.InvalidatorCount - 1 do
                                let inv = boundaries.Invalidators.[srcExt.InvalidatorStart + k]
                                if inv.ExternId = invExtId && inv.ParamOrd = invParamOrd then
                                    matched <- true
                            matched
                    if shouldInv then
                        let action = if isOwnerRelease then 3uy else 2uy
                        let nextSt = stepBorrowState be.State action
                        toUpdate.Add(struct (kv.Key, BorrowEntry(nextSt, be.OwnerDefG, be.SourceExtId)))
            for struct (k, v) in toUpdate do
                env.Borrowed.[k] <- v

    member private this.CheckScopeLeaks(env: TsEnv, localOwnedDefs: ResizeArray<int>, returnedDefG: int) =
        for defG in localOwnedDefs do
            if defG <> returnedDefG then
                match env.Owned.TryGetValue(defG) with
                | true, oe ->
                    if oe.State = 1uy then
                        this.AddDiag(CompilerDiagCode.OwnedHandleLeakOrDoubleFree, oe.DeclFileIdx, oe.DeclLocalNode)
                | false, _ -> ()

    member private this.EvalExpr(fIdx: int, nid: int, env: TsEnv, depth: int) : ExprOutcome =
        if nid < 0 || depth > 96 then ExprOutcome.Empty
        else
            let a = &arenas.[fIdx]
            if nid >= a.NodeCount then ExprOutcome.Empty
            else
                let fileBase = fileNodeBases.[fIdx]
                let n = a.Nodes.[nid]
                let k = byte (n.Header &&& 0xFF)
                match k with
                | NodeKind.ExprParen | NodeKind.ExprTyped | NodeKind.ExprDo | NodeKind.ExprDoBang
                | NodeKind.ExprAssert | NodeKind.ExprInferredUpcast | NodeKind.ExprInferredDowncast ->
                    this.EvalExpr(fIdx, n.Left, env, depth + 1)

                | NodeKind.ExprIdent | NodeKind.ExprLongIdent ->
                    let defG = revWs.RefTarget.[fileBase + nid]
                    if defG >= 0 then
                        match env.Borrowed.TryGetValue(defG) with
                        | true, be ->
                            let nextSt = stepBorrowState be.State 1uy
                            if nextSt = 3uy then
                                this.AddDiag(CompilerDiagCode.BorrowedViewInvalidated, fIdx, nid)
                            ExprOutcome(3uy, defG, -1, false)
                        | false, _ ->
                            match env.Owned.TryGetValue(defG) with
                            | true, oe ->
                                if oe.State = 2uy && not oe.IsOptionWrapper then
                                    let nextSt = stepOwnedState oe.State 2uy
                                    if nextSt = 3uy then
                                        this.AddDiag(CompilerDiagCode.OwnedHandleLeakOrDoubleFree, fIdx, nid)
                                ExprOutcome(3uy, defG, -1, oe.IsOptionWrapper)
                            | false, _ ->
                                ExprOutcome(3uy, defG, -1, false)
                    else ExprOutcome.Empty

                | NodeKind.ExprSeq ->
                    let mutable cur = nid
                    let mutable last = ExprOutcome.Empty
                    let mutable keepGoing = true
                    while keepGoing do
                        let sn2 = a.Nodes.[cur]
                        this.EvalExpr(fIdx, sn2.Left, env, depth + 1) |> ignore
                        let next = sn2.Right
                        if next >= 0 && next < a.NodeCount && byte (a.Nodes.[next].Header &&& 0xFF) = NodeKind.ExprSeq then
                            cur <- next
                        else
                            last <- this.EvalExpr(fIdx, next, env, depth + 1)
                            keepGoing <- false
                    last

                | NodeKind.ExprLetOrUse | NodeKind.ExprLetBang ->
                    // Iterative flattening over nested `let ... in let ...` chains (O(1) stack depth!)
                    let scopedOwned = ResizeArray<int>(4)
                    let mutable cur = nid
                    let mutable bodyOut = ExprOutcome.Empty
                    let mutable keepGoing = true
                    while keepGoing do
                        let cn = a.Nodes.[cur]
                        let bindCount = cn.Right - 1
                        for j = 0 to bindCount - 1 do
                            let bId = a.Extra.[cn.Left + j]
                            let actualB =
                                if bId >= 0 && bId < a.NodeCount && byte (a.Nodes.[bId].Header &&& 0xFF) = NodeKind.ExprAndBang then
                                    a.Nodes.[bId].Left
                                else bId
                            if actualB >= 0 && actualB < a.NodeCount &&
                               byte (a.Nodes.[actualB].Header &&& 0xFF) = NodeKind.Binding &&
                               a.Nodes.[actualB].Right >= 2 then
                                let bn = a.Nodes.[actualB]
                                let rhsId = a.Extra.[bn.Left + 1]
                                let rhsOut = this.EvalExpr(fIdx, rhsId, env, depth + 1)
                                let bDefG = fileBase + actualB
                                match rhsOut.Kind with
                                | 1uy ->
                                    let st = stepOwnedState 0uy 0uy
                                    env.Owned.[bDefG] <- OwnedEntry(st, rhsOut.Aux0, rhsOut.Aux1, rhsOut.IsOpt, fIdx, actualB)
                                    scopedOwned.Add(bDefG)
                                | 2uy ->
                                    let st = stepBorrowState 0uy 0uy
                                    env.Borrowed.[bDefG] <- BorrowEntry(st, rhsOut.Aux0, rhsOut.Aux1)
                                | 3uy ->
                                    let srcDefG = rhsOut.Aux0
                                    match env.Borrowed.TryGetValue(srcDefG) with
                                    | true, be -> env.Borrowed.[bDefG] <- be
                                    | false, _ -> ()
                                | _ -> ()
                        let nextBody = if cn.Right >= 1 then a.Extra.[cn.Left + cn.Right - 1] else -1
                        if nextBody >= 0 && nextBody < a.NodeCount then
                            let nk = byte (a.Nodes.[nextBody].Header &&& 0xFF)
                            if nk = NodeKind.ExprLetOrUse || nk = NodeKind.ExprLetBang then
                                cur <- nextBody
                            else
                                bodyOut <- this.EvalExpr(fIdx, nextBody, env, depth + 1)
                                keepGoing <- false
                        else
                            keepGoing <- false
                    let retDefG = if bodyOut.Kind = 3uy then bodyOut.Aux0 else -1
                    this.CheckScopeLeaks(env, scopedOwned, retDefG)
                    bodyOut

                | NodeKind.ExprIf ->
                    if n.Right >= 2 then
                        this.EvalExpr(fIdx, a.Extra.[n.Left], env, depth + 1) |> ignore
                        let envThen = env.Clone()
                        let thenOut = this.EvalExpr(fIdx, a.Extra.[n.Left + 1], envThen, depth + 1)
                        let envElse = env.Clone()
                        if n.Right >= 3 && a.Extra.[n.Left + 2] >= 0 then
                            this.EvalExpr(fIdx, a.Extra.[n.Left + 2], envElse, depth + 1) |> ignore
                        for kv in envThen.Borrowed do
                            match envElse.Borrowed.TryGetValue(kv.Key) with
                            | true, e2 ->
                                let merged = if kv.Value.State = 2uy || e2.State = 2uy then 2uy else kv.Value.State
                                env.Borrowed.[kv.Key] <- BorrowEntry(merged, kv.Value.OwnerDefG, kv.Value.SourceExtId)
                            | false, _ -> ()
                        for kv in envThen.Owned do
                            match envElse.Owned.TryGetValue(kv.Key) with
                            | true, e2 ->
                                let merged =
                                    if kv.Value.State = 3uy || e2.State = 3uy then 3uy
                                    elif kv.Value.State = 1uy || e2.State = 1uy then 1uy
                                    else kv.Value.State
                                env.Owned.[kv.Key] <- OwnedEntry(merged, kv.Value.ReleaseExtId, kv.Value.ReleaseParamOrd, kv.Value.IsOptionWrapper, kv.Value.DeclFileIdx, kv.Value.DeclLocalNode)
                            | false, _ -> ()
                        thenOut
                    else ExprOutcome.Empty

                | NodeKind.ExprMatch ->
                    let scrutLocal = n.Left
                    let clausesLocal = n.Right
                    let scrutDefG = this.TryResolveVarDefG(fIdx, scrutLocal)
                    let scrutOwnedOpt =
                        if scrutDefG >= 0 then
                            match env.Owned.TryGetValue(scrutDefG) with
                            | true, oe when oe.IsOptionWrapper -> Some oe
                            | _ -> None
                        else None
                    let scrutBorrowOpt =
                        if scrutDefG >= 0 then
                            match env.Borrowed.TryGetValue(scrutDefG) with
                            | true, be -> Some be
                            | _ -> None
                        else None
                    let directScrutOut =
                        if scrutOwnedOpt.IsNone && scrutBorrowOpt.IsNone then
                            this.EvalExpr(fIdx, scrutLocal, env, depth + 1)
                        else ExprOutcome.Empty

                    if clausesLocal >= 0 && clausesLocal < a.NodeCount then
                        let cn = a.Nodes.[clausesLocal]
                        let armEnvs = ResizeArray<TsEnv>(cn.Right)
                        let mutable lastOut = ExprOutcome.Empty
                        for i = 0 to cn.Right - 1 do
                            let clId = a.Extra.[cn.Left + i]
                            if clId >= 0 && clId < a.NodeCount then
                                let cl = a.Nodes.[clId]
                                let armEnv = env.Clone()
                                let armScopedOwned = ResizeArray<int>(1)
                                let patLocal = if cl.Right >= 1 then a.Extra.[cl.Left] else -1
                                let struct (optPatKind, payloadPatLocal) = classifyOptionPattern &a patLocal
                                match scrutOwnedOpt with
                                | Some oe ->
                                    if optPatKind = 1uy then
                                        armEnv.Owned.[scrutDefG] <- OwnedEntry(2uy, oe.ReleaseExtId, oe.ReleaseParamOrd, true, oe.DeclFileIdx, oe.DeclLocalNode)
                                        if payloadPatLocal >= 0 then
                                            let hDefG = fileBase + payloadPatLocal
                                            let st = stepOwnedState 0uy 0uy
                                            armEnv.Owned.[hDefG] <- OwnedEntry(st, oe.ReleaseExtId, oe.ReleaseParamOrd, false, fIdx, payloadPatLocal)
                                            armScopedOwned.Add(hDefG)
                                    elif optPatKind = 2uy then
                                        let st = stepOwnedState 0uy 1uy
                                        armEnv.Owned.[scrutDefG] <- OwnedEntry(st, oe.ReleaseExtId, oe.ReleaseParamOrd, false, oe.DeclFileIdx, oe.DeclLocalNode)
                                | None ->
                                    if directScrutOut.Kind = 1uy && optPatKind = 1uy && payloadPatLocal >= 0 then
                                        let hDefG = fileBase + payloadPatLocal
                                        let st = stepOwnedState 0uy 0uy
                                        armEnv.Owned.[hDefG] <- OwnedEntry(st, directScrutOut.Aux0, directScrutOut.Aux1, false, fIdx, payloadPatLocal)
                                        armScopedOwned.Add(hDefG)
                                match scrutBorrowOpt with
                                | Some be when optPatKind = 1uy && payloadPatLocal >= 0 ->
                                    armEnv.Borrowed.[fileBase + payloadPatLocal] <- be
                                | _ ->
                                    if directScrutOut.Kind = 2uy && optPatKind = 1uy && payloadPatLocal >= 0 then
                                        let st = stepBorrowState 0uy 0uy
                                        armEnv.Borrowed.[fileBase + payloadPatLocal] <- BorrowEntry(st, directScrutOut.Aux0, directScrutOut.Aux1)
                                if cl.Right >= 2 && a.Extra.[cl.Left + 1] >= 0 then
                                    this.EvalExpr(fIdx, a.Extra.[cl.Left + 1], armEnv, depth + 1) |> ignore
                                if cl.Right >= 3 then
                                    lastOut <- this.EvalExpr(fIdx, a.Extra.[cl.Left + 2], armEnv, depth + 1)
                                let armRetDefG = if lastOut.Kind = 3uy then lastOut.Aux0 else -1
                                this.CheckScopeLeaks(armEnv, armScopedOwned, armRetDefG)
                                armEnvs.Add(armEnv)
                        if armEnvs.Count > 0 then
                            for kv in env.Borrowed |> Seq.toArray do
                                let mutable merged = kv.Value.State
                                for ae in armEnvs do
                                    match ae.Borrowed.TryGetValue(kv.Key) with
                                    | true, b2 when b2.State = 2uy -> merged <- 2uy
                                    | _ -> ()
                                env.Borrowed.[kv.Key] <- BorrowEntry(merged, kv.Value.OwnerDefG, kv.Value.SourceExtId)
                            for kv in env.Owned |> Seq.toArray do
                                let mutable anyLive = false
                                let mutable anyErr = false
                                for ae in armEnvs do
                                    match ae.Owned.TryGetValue(kv.Key) with
                                    | true, o2 ->
                                        if o2.State = 3uy then anyErr <- true
                                        elif o2.State = 1uy then anyLive <- true
                                    | _ -> ()
                                let merged = if anyErr then 3uy elif anyLive then 1uy else 2uy
                                env.Owned.[kv.Key] <- OwnedEntry(merged, kv.Value.ReleaseExtId, kv.Value.ReleaseParamOrd, kv.Value.IsOptionWrapper, kv.Value.DeclFileIdx, kv.Value.DeclLocalNode)
                        lastOut
                    else ExprOutcome.Empty

                | NodeKind.ExprApp ->
                    let argsRev = ResizeArray<int>(6)
                    let mutable head = nid
                    let mutable g = 0
                    while head >= 0 && head < a.NodeCount && g < 32 && byte (a.Nodes.[head].Header &&& 0xFF) = NodeKind.ExprApp do
                        argsRev.Add(a.Nodes.[head].Right)
                        head <- a.Nodes.[head].Left
                        g <- g + 1
                    argsRev.Reverse()
                    let args =
                        if argsRev.Count = 1 then
                            let a0 = unwrapExprParen &a argsRev.[0]
                            if a0 >= 0 && a0 < a.NodeCount && byte (a.Nodes.[a0].Header &&& 0xFF) = NodeKind.ExprTuple then
                                let tn = a.Nodes.[a0]
                                let arr = Array.zeroCreate<int> tn.Right
                                for i = 0 to tn.Right - 1 do arr.[i] <- a.Extra.[tn.Left + i]
                                arr
                            else [| argsRev.[0] |]
                        else argsRev.ToArray()

                    let headG = if head >= 0 && head < a.NodeCount then fileBase + head else -1
                    let fnDefG = if headG >= 0 && headG < sn then revWs.RefTarget.[headG] else -1
                    let extId = if fnDefG >= 0 then boundaries.TryFindByBinding(fnDefG) else -1

                    if extId >= 0 then
                        let ext = boundaries.Externs.[extId]
                        let cSlotArgLocal = Array.create ext.ParamCount -1
                        for ci = 0 to ext.ParamCount - 1 do
                            let p = boundaries.Params.[ext.ParamStart + ci]
                            if p.ClefParamOrd >= 0 && p.ClefParamOrd < args.Length then
                                cSlotArgLocal.[ci] <- args.[p.ClefParamOrd]

                        for ci = 0 to ext.ParamCount - 1 do
                            let p = boundaries.Params.[ext.ParamStart + ci]
                            let argLocal = cSlotArgLocal.[ci]
                            if argLocal >= 0 then
                                this.CheckArgAbiWidth(fIdx, nid, argLocal, p)
                                this.CheckArgAccessKind(fIdx, argLocal, p)
                                let argDefG = this.TryResolveVarDefG(fIdx, argLocal)
                                let mutable handledAsRelease = false
                                if argDefG >= 0 then
                                    match env.Owned.TryGetValue(argDefG) with
                                    | true, oe when oe.ReleaseExtId = extId && oe.ReleaseParamOrd = ci ->
                                        handledAsRelease <- true
                                        let nextSt = stepOwnedState oe.State 3uy
                                        if nextSt = 3uy then
                                            this.AddDiag(CompilerDiagCode.OwnedHandleLeakOrDoubleFree, fIdx, argLocal)
                                        env.Owned.[argDefG] <- OwnedEntry(nextSt, oe.ReleaseExtId, oe.ReleaseParamOrd, oe.IsOptionWrapper, oe.DeclFileIdx, oe.DeclLocalNode)
                                        this.InvalidateBorrowsForOwner(env, argDefG, extId, ci, true)
                                    | _ -> ()
                                if not handledAsRelease then
                                    this.EvalExpr(fIdx, argLocal, env, depth + 1) |> ignore
                                    if argDefG >= 0 then
                                        this.InvalidateBorrowsForOwner(env, argDefG, extId, ci, false)

                        match ext.RetLifetimeTag with
                        | BoundaryLifetimeTag.OwnedReturn ->
                            let isOpt = ts.KindOf(revWs.NodeType.[fileBase + nid]) = PhgTypeKind.Option
                            ExprOutcome(1uy, ext.RetOwnerOrReleaseExt, ext.RetReleaseParamOrd, isOpt)
                        | BoundaryLifetimeTag.BorrowedFrom ->
                            let ownerSlot = ext.RetOwnerOrReleaseExt
                            let ownerDefG =
                                if ownerSlot >= 0 && ownerSlot < cSlotArgLocal.Length && cSlotArgLocal.[ownerSlot] >= 0 then
                                    this.TryResolveVarDefG(fIdx, cSlotArgLocal.[ownerSlot])
                                else -1
                            let isOpt = ts.KindOf(revWs.NodeType.[fileBase + nid]) = PhgTypeKind.Option
                            ExprOutcome(2uy, ownerDefG, extId, isOpt)
                        | _ -> ExprOutcome.Empty
                    else
                        this.EvalExpr(fIdx, head, env, depth + 1) |> ignore
                        let mutable propagatedBorrow : ExprOutcome option = None
                        let headName = getIdentName &a head
                        for i = 0 to args.Length - 1 do
                            let argOut = this.EvalExpr(fIdx, args.[i], env, depth + 1)
                            if i = 0 && argOut.Kind = 3uy &&
                               (headName = "slice" || headName = "Some" || headName = "id") then
                                match env.Borrowed.TryGetValue(argOut.Aux0) with
                                | true, be -> propagatedBorrow <- Some (ExprOutcome(2uy, be.OwnerDefG, be.SourceExtId, false))
                                | false, _ -> ()
                        match propagatedBorrow with
                        | Some b -> b
                        | None -> ExprOutcome.Empty

                | NodeKind.ExprInfix ->
                    this.EvalExpr(fIdx, n.Left, env, depth + 1) |> ignore
                    this.EvalExpr(fIdx, n.Right, env, depth + 1) |> ignore
                    ExprOutcome.Empty

                | NodeKind.ExprTuple | NodeKind.ExprList | NodeKind.ExprArray ->
                    for i = 0 to n.Right - 1 do
                        this.EvalExpr(fIdx, a.Extra.[n.Left + i], env, depth + 1) |> ignore
                    ExprOutcome.Empty

                | NodeKind.ExprWhile | NodeKind.ExprWhileBang ->
                    this.EvalExpr(fIdx, n.Left, env, depth + 1) |> ignore
                    this.EvalExpr(fIdx, n.Right, env, depth + 1) |> ignore
                    this.EvalExpr(fIdx, n.Right, env, depth + 1) |> ignore
                    ExprOutcome.Empty

                | NodeKind.ExprFor ->
                    if n.Right >= 4 then
                        this.EvalExpr(fIdx, a.Extra.[n.Left + 1], env, depth + 1) |> ignore
                        this.EvalExpr(fIdx, a.Extra.[n.Left + 2], env, depth + 1) |> ignore
                        this.EvalExpr(fIdx, a.Extra.[n.Left + 3], env, depth + 1) |> ignore
                        this.EvalExpr(fIdx, a.Extra.[n.Left + 3], env, depth + 1) |> ignore
                    ExprOutcome.Empty

                | NodeKind.ExprForEach ->
                    if n.Right >= 3 then
                        this.EvalExpr(fIdx, a.Extra.[n.Left + 1], env, depth + 1) |> ignore
                        this.EvalExpr(fIdx, a.Extra.[n.Left + 2], env, depth + 1) |> ignore
                        this.EvalExpr(fIdx, a.Extra.[n.Left + 2], env, depth + 1) |> ignore
                    ExprOutcome.Empty

                | NodeKind.ExprDotGet | NodeKind.ExprPrefix ->
                    this.EvalExpr(fIdx, n.Left, env, depth + 1)

                | NodeKind.ExprIndexGet | NodeKind.ExprIndexSet | NodeKind.ExprDotSet | NodeKind.ExprSet | NodeKind.ExprLongIdentSet ->
                    this.EvalExpr(fIdx, n.Left, env, depth + 1) |> ignore
                    this.EvalExpr(fIdx, n.Right, env, depth + 1) |> ignore
                    ExprOutcome.Empty

                | _ -> ExprOutcome.Empty

    member this.Execute() =
        for f = 0 to fileCount - 1 do
            let a = &arenas.[f]
            let fileBase = fileNodeBases.[f]
            for nid = 0 to a.NodeCount - 1 do
                let n = a.Nodes.[nid]
                if byte (n.Header &&& 0xFF) = NodeKind.Binding && n.Right >= 2 then
                    let bG = fileBase + nid
                    let parentG = revWs.Parent.[bG]
                    let isTopLevel = parentG >= 0 && parentG < sn && revWs.NodeKind.[parentG] = NodeKind.LetDecl
                    if isTopLevel && boundaries.TryFindByBinding(bG) < 0 then
                        let rhsLocal = a.Extra.[n.Left + 1]
                        let env = TsEnv()
                        this.EvalExpr(f, rhsLocal, env, 0) |> ignore

/// Proved 4-state lifetime/invalidation typestate checker + Tier-1/2 `RangeBounds` width coverage
/// over `PhgBoundaryStore` (`FarscapeBoundary.borrowed_view_never_used_after_invalidation` &
/// `FarscapeBoundary.owned_handle_released_exactly_once`).
let check
    (ws: CompilerWorkspace)
    (arenas: ParseArena[])
    (platform: PlatformProfile)
    (rev: PhgRevision)
    (refineFromEnclosingGuards: int -> int -> int64 -> int64 -> bool -> struct (int64 * int64 * bool * bool)) : unit =
    if ws.RevWs.Boundaries.ExternCount > 0 then
        let ctx = BoundaryCheckCtx(ws, arenas, rev.FileCount, rev.FileNodeBases, rev.SyntaxNodeCount, platform.RegisterBits, refineFromEnclosingGuards)
        ctx.Execute()
