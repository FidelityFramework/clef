module ClefCompilerService.JsBoundaryAndStorageChecker

open System
open System.Collections.Generic
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker

let private isJsForeignType (ts: PhgTypeStore) (ty: int) : bool =
    let k = ts.KindOf(ty)
    k = PhgTypeKind.JsValue || k = PhgTypeKind.JsRef

/// Returns true iff the selected target platform supports freestanding non-volatile/atomic/sealed durability
/// (`spec/modular-blob-storage.md` §7, `Phase4Substrates.durability_coeffect_admitted`).
let private targetSupportsDurability (substrate: TargetSubstrate) : bool =
    match substrate with
    | TargetSubstrate.Cpu
    | TargetSubstrate.Mcu
    | TargetSubstrate.Library -> true
    | TargetSubstrate.Jsir
    | TargetSubstrate.Gpu
    | TargetSubstrate.Fpga
    | TargetSubstrate.Npu -> false

/// Check JavaScript foreign boundary semantics (`spec/javascript-boundary.md`: non-subsumption, zero direct ops,
/// transitive boundary grade coeffect, `[<BoundaryGradeZero>]` enforcement) AND freestanding storage / credential
/// authority durability coeffects (`modular-blob-storage.md`, `namespace-storage.md`, `credential-authority.md`).
/// Zero allocation when neither JS foreign types nor MBS/NSS/CredAuth intrinsics are present!
let check (ws: CompilerWorkspace) (arenas: ParseArena[]) (platform: PlatformProfile) (rev: PhgRevision) : unit =
    let sn = rev.SyntaxNodeCount
    if sn <= 0 then ()
    else
        let ts = rev.Types
        let mutable hasPhase4Activity = false
        let mutable i = 0
        while i < sn && not hasPhase4Activity do
            let modId = PhgIntrinsicTag.moduleOf rev.IntrinsicTag.[i]
            if modId = PhgIntrinsicModule.Js ||
               modId = PhgIntrinsicModule.Mbs ||
               modId = PhgIntrinsicModule.Nss ||
               modId = PhgIntrinsicModule.CredAuth ||
               isJsForeignType ts rev.NodeType.[i] then
                hasPhase4Activity <- true
            i <- i + 1
        if not hasPhase4Activity then ()
        else
            let subs = rev.Substrates
            subs.PrepareNodes(sn)

            // 1. Seed JS boundary grade (grade = 1) on every foreign-typed or `Js.*` node,
            //    check forbidden direct ops on `JsValue`/`JsRef` (`CCS8441`),
            //    and record MBS/NSS/CredAuth durability coeffects + capability gates (`CCS8450`, `CCS8209`, `CCS8451`).
            for g = 0 to sn - 1 do
                let f = int rev.NodeFile.[g]
                let a = arenas.[f]
                let localId = g - rev.FileNodeBases.[f]
                let n = a.Nodes.[localId]
                let nk = byte (n.Header &&& 0xFF)
                let modId = PhgIntrinsicTag.moduleOf rev.IntrinsicTag.[g]

                if modId = PhgIntrinsicModule.Js || isJsForeignType ts rev.NodeType.[g] then
                    subs.SetBoundaryGrade(g, 1uy)

                // A. Forbidden direct operations on `JsValue` / `JsRef<'T>` (`spec/javascript-boundary.md` §2-§3 -> CCS8441)
                if nk = NodeKind.ExprInfix then
                    let lG = rev.FileNodeBases.[f] + n.Left
                    let rG = rev.FileNodeBases.[f] + n.Right
                    let opTxt = if n.Token >= 0 && n.Token < a.TokenCount then a.TokenText(n.Token) else ""
                    // Piping (`|>`, `<|`) into a `Js.*` boundary function is permitted; arithmetic/comparison/equality is forbidden!
                    if opTxt <> "|>" && opTxt <> "<|" && opTxt <> ">>" && opTxt <> "<<" then
                        if (lG >= 0 && lG < sn && isJsForeignType ts rev.NodeType.[lG]) ||
                           (rG >= 0 && rG < sn && isJsForeignType ts rev.NodeType.[rG]) then
                            ws.AddDiag(CompilerDiagCode.JsForeignOperationForbidden, CompilerSeverity.Error, f, localId, 0)
                elif nk = NodeKind.ExprDotGet then
                    let objG = rev.FileNodeBases.[f] + n.Left
                    if objG >= 0 && objG < sn && isJsForeignType ts rev.NodeType.[objG] then
                        ws.AddDiag(CompilerDiagCode.JsForeignOperationForbidden, CompilerSeverity.Error, f, localId, 0)
                elif nk = NodeKind.ExprApp then
                    let fnG = rev.FileNodeBases.[f] + n.Left
                    if fnG >= 0 && fnG < sn && isJsForeignType ts rev.NodeType.[fnG] then
                        // Direct invocation of a `JsValue` or `JsRef` without boundary marshal -> CCS8441
                        ws.AddDiag(CompilerDiagCode.JsForeignOperationForbidden, CompilerSeverity.Error, f, localId, 0)

                // B. Durability coeffects & target capability checks (MBS / NSS / CredAuth)
                if modId = PhgIntrinsicModule.Mbs then
                    subs.OrDurability(g, PhgDurabilityFlags.SurvivesPowerLoss ||| PhgDurabilityFlags.AtomicWrite ||| PhgDurabilityFlags.Sealed)
                    if not (targetSupportsDurability platform.Substrate) then
                        ws.AddDiag(CompilerDiagCode.DurabilityCapabilityMissing, CompilerSeverity.Error, f, localId, 0)
                elif modId = PhgIntrinsicModule.Nss then
                    subs.OrDurability(g, PhgDurabilityFlags.SurvivesPowerLoss ||| PhgDurabilityFlags.AtomicWrite ||| PhgDurabilityFlags.Sealed ||| PhgDurabilityFlags.Chained ||| PhgDurabilityFlags.Replayable)
                    if not (targetSupportsDurability platform.Substrate) then
                        ws.AddDiag(CompilerDiagCode.DurabilityCapabilityMissing, CompilerSeverity.Error, f, localId, 0)
                elif modId = PhgIntrinsicModule.CredAuth then
                    subs.OrDurability(g, PhgDurabilityFlags.SurvivesPowerLoss ||| PhgDurabilityFlags.Sealed ||| PhgDurabilityFlags.Attenuated)
                    if not (targetSupportsDurability platform.Substrate) then
                        ws.AddDiag(CompilerDiagCode.DurabilityCapabilityMissing, CompilerSeverity.Error, f, localId, 0)
                    // Non-exportable HUK custody (`spec/credential-authority.md`)
                    if nk = NodeKind.ExprLongIdent && n.Right >= 2 then
                        let mem = a.TokenText(a.Extra.[n.Left + n.Right - 1])
                        if mem = "exportHuk" || mem = "readRawHuk" then
                            ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, f, localId, 0)

                // C. Static zero/negative slot capacity on `Mbs.create cap` / `Nss.create cap` -> CCS8451
                if nk = NodeKind.ExprApp && n.Left >= 0 && n.Left < a.NodeCount && n.Right >= 0 && n.Right < a.NodeCount then
                    let fnG = rev.FileNodeBases.[f] + n.Left
                    let fnMod = PhgIntrinsicTag.moduleOf rev.IntrinsicTag.[fnG]
                    if fnMod = PhgIntrinsicModule.Mbs || fnMod = PhgIntrinsicModule.Nss then
                        let fnNode = a.Nodes.[n.Left]
                        if byte (fnNode.Header &&& 0xFF) = NodeKind.ExprLongIdent && fnNode.Right >= 2 then
                            let mem = a.TokenText(a.Extra.[fnNode.Left + fnNode.Right - 1])
                            if mem = "create" then
                                let argG = rev.FileNodeBases.[f] + n.Right
                                if Bitset.test rev.RangeValid argG && rev.RangeMax.[argG] <= 0L then
                                    ws.AddDiag(CompilerDiagCode.StorageEnvelopeExhausted, CompilerSeverity.Error, f, localId, 0)

            // 2. Transitive boundary-grade propagation (fixed-point over parent ownership + RefTarget call graph)
            //    `Phase4Substrates.boundary_grade_zero_transitive`
            let mutable changed = true
            let mutable iter = 0
            while changed && iter < 16 do
                changed <- false
                iter <- iter + 1
                // Propagate upward from expressions into their enclosing `Binding`
                for g = 0 to sn - 1 do
                    let gr = subs.BoundaryGrade.[g]
                    if gr > 0uy then
                        let p = rev.Parent.[g]
                        if p >= 0 && p < sn && subs.BoundaryGrade.[p] < gr then
                            subs.SetBoundaryGrade(p, gr)
                            changed <- true
                // Propagate across references: if expression `g` calls/references binding `tgt` with grade > 0, `g` inherits it!
                for g = 0 to sn - 1 do
                    let tgt = rev.RefTarget.[g]
                    if tgt >= 0 && tgt < sn then
                        let tgtGrade = subs.BoundaryGrade.[tgt]
                        if tgtGrade > subs.BoundaryGrade.[g] then
                            subs.SetBoundaryGrade(g, tgtGrade)
                            changed <- true
                        // Also check parent Binding of `tgt` (when `RefTarget` points to `PatNamed` inside `Binding`)
                        let tgtParent = rev.Parent.[tgt]
                        if tgtParent >= 0 && tgtParent < sn && rev.NodeKind.[tgtParent] = NodeKind.Binding then
                            let bpGrade = subs.BoundaryGrade.[tgtParent]
                            if bpGrade > subs.BoundaryGrade.[g] then
                                subs.SetBoundaryGrade(g, bpGrade)
                                changed <- true

            // 3. Enforce `[<BoundaryGradeZero>]` / `[<PureClef>]` attribute on any Binding (`CCS8440`)
            for f = 0 to rev.FileCount - 1 do
                let a = arenas.[f]
                let fBase = rev.FileNodeBases.[f]
                for nid = 0 to a.NodeCount - 1 do
                    let n = a.Nodes.[nid]
                    if byte (n.Header &&& 0xFF) = NodeKind.Binding then
                        let g = fBase + nid
                        if subs.BoundaryGrade.[g] > 0uy then
                            // Check preceding attribute list tokens near this binding
                            let tokStart = max 0 (n.Token - 8)
                            let mutable hasGradeZeroAttr = false
                            let mutable t = tokStart
                            while t < n.Token && not hasGradeZeroAttr do
                                let txt = a.TokenText(t)
                                if txt = "BoundaryGradeZero" || txt = "PureClef" then
                                    hasGradeZeroAttr <- true
                                t <- t + 1
                            if hasGradeZeroAttr then
                                ws.AddDiag(CompilerDiagCode.JsBoundaryGradeViolation, CompilerSeverity.Error, f, nid, 0)
