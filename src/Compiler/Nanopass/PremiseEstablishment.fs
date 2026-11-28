// SPDX-License-Identifier: MIT
/// Establish source premises once the final demand relation is available.
module Clef.Compiler.Nanopass.PremiseEstablishment

open Clef.Compiler.NativeTypedTree.NativeTypes
open Clef.Compiler.PSGSaturation.SemanticGraph.Types
open Clef.Compiler.PSGSaturation.SemanticGraph.Core
open Clef.Compiler.PSGSaturation.SemanticGraph.Diagnostics
module Borrows = Clef.Compiler.Baker.Recipes.StringBorrowRecipes
module Access = Clef.Compiler.Baker.Recipes.MemoryAccessRecipes
module Scalar = Clef.Compiler.Baker.Recipes.StringByteStorageRecipes
module Demand = Clef.Compiler.PSGSaturation.SemanticGraph.OrdinaryDemand
module StaticStrings = Clef.Compiler.PSGSaturation.SemanticGraph.StaticStringLayout
module NodeProofs = Clef.Compiler.Nanopass.NodeProofs

let private diagnostic (graph: SemanticGraph) (site, participants, message) : Diagnostic =
    { Severity = NativeDiagnosticSeverity.Error; Code = "CCS8403"; Message = message
      Range = graph.Nodes[site].Range; RelatedNodes = Set.toList participants
      Reachability = ReachabilityContext.Reachable }

let private failureDiagnostic (graph: SemanticGraph) (failure: WitnessProjectionFailure) : Diagnostic =
    let range =
        failure.Occurrence
        |> Option.bind graph.Nodes.TryFind
        |> Option.map _.Range
        |> Option.defaultValue dummyRange
    let related =
        (Option.toList failure.Occurrence @ Set.toList failure.Participants)
        |> List.distinct
    { Severity = NativeDiagnosticSeverity.Error; Code = "CCS8403"; Message = failure.Reason
      Range = range; RelatedNodes = related
      Reachability = ReachabilityContext.Reachable }

let private borrows graph =
    let results = Borrows.establish graph
    let rows = results |> List.collect (function Result.Ok rows -> rows | Result.Error _ -> [])
    let failures = results |> List.choose (function Result.Error failure -> Some failure | Result.Ok _ -> None)
    let views = rows |> List.choose (fun edge -> match edge.Role with EdgeRole.StringByteView _ -> Some edge.Target | _ -> None) |> Set.ofList
    let extents = rows |> List.choose (fun edge -> match edge.Role with EdgeRole.StringExtent _ -> Some edge.Target | _ -> None) |> Set.ofList
    let replaced edge =
        match edge.Role with
        | EdgeRole.StringByteView _ | EdgeRole.StringByteStorage _ -> views.Contains edge.Target
        | EdgeRole.StringExtent _ -> extents.Contains edge.Target
        | _ -> false
    { graph with Edges = (graph.Edges |> List.filter (replaced >> not)) @ rows }, List.map (diagnostic graph) failures

let private storage (deferrals: Map<_, Set<OrdinaryOmission>>) (graph: SemanticGraph) =
    let existingHistories =
        graph.Edges
        |> List.choose (fun edge ->
            match edge.Role with
            | EdgeRole.LiteralStorageHistory history -> Some (edge.Target, history)
            | _ -> None)
        |> Set.ofList
    let rows, histories, failures = graph.LiteralStorage |> Map.fold (fun (rows, histories, failures) literal row ->
        let error message = rows, histories, (literal, Set.singleton literal, message) :: failures
        match row, deferrals.TryFind literal with
        | LiteralStorage.NotMaterialized (StoragePremise.Pending early), Some current when not current.IsEmpty ->
            let record = { Literal = literal; Early = early }
            let histories =
                if existingHistories.Contains (literal, record) then histories
                else
                    { Class = EdgeClass.Provenance; Role = EdgeRole.LiteralStorageHistory record
                      Ordinal = 0; Target = literal
                      Sources = early |> List.collect (fun omission -> [omission.Site; omission.Actual]) } :: histories
            Map.add literal (LiteralStorage.NotMaterialized (StoragePremise.Established (Set.toList current))) rows, histories, failures
        | LiteralStorage.NotMaterialized _, None ->
            error "The storage of this string literal was not materialized, and after the final demand rows a demanded position reads it."
        | LiteralStorage.Materialized _, Some _ ->
            error "The storage of this string literal was materialized, and after the final demand rows no demanded position reads it."
        | LiteralStorage.NotMaterialized (StoragePremise.Pending _), Some _ ->
            error "The omission premise of this string literal remains pending after the final demand rows."
        | _ -> rows, histories, failures) (graph.LiteralStorage, [], [])
    let updated =
        if List.isEmpty histories then { graph with LiteralStorage = rows }
        else { graph with LiteralStorage = rows; Edges = graph.Edges @ List.rev histories }
    let storageDiagnostics = failures |> List.rev |> List.map (diagnostic graph)
    // Target-free checks settle no image pool, and upstream StaticStringLayout
    // failures already own the missing-pool CCS8206/declaration diagnostic.
    let missingUnsettledPool =
        updated.StaticStringPool.IsNone &&
        (updated.Nodes.Values |> Seq.exists (fun node ->
            node.IsReachable &&
            (match node.Kind with SemanticKind.Literal (NativeLiteral.String _) -> true | _ -> false) &&
            not (deferrals.ContainsKey node.Id) &&
            not (updated.LiteralStorage.ContainsKey node.Id)))
    if updated.Platform.IsNone || not failures.IsEmpty || missingUnsettledPool then
        updated, storageDiagnostics
    else
        match NodeProofs.settleSentinels updated with
        | Result.Ok settled -> settled, storageDiagnostics
        | Result.Error failure -> updated, storageDiagnostics @ [failureDiagnostic updated failure]

let private hasStringLiteralOrSentinel (graph: SemanticGraph) =
    graph.Nodes.Values |> Seq.exists (fun node ->
        match node.Kind with
        | SemanticKind.Literal (NativeLiteral.String _) when node.IsReachable -> true
        | SemanticKind.Obligation info ->
            match info.Body with
            | ObligationBody.StorageReservation _
            | ObligationBody.ViewContainment _
            | ObligationBody.NulSentinel _
            | ObligationBody.MaterializedNulSentinel _
            | ObligationBody.OmittedNulSentinel -> true
            | ObligationBody.Pending _ -> info.Kind = "terminator-sentinel"
            | _ -> false
        | _ -> false)

let private storageMatches (deferrals: Map<NodeId, Set<OrdinaryOmission>>) (expected: SemanticGraph) (actual: SemanticGraph) =
    expected.StaticStringPool = actual.StaticStringPool
    && expected.LiteralStorage.Count = actual.LiteralStorage.Count
    && (expected.LiteralStorage |> Map.forall (fun id expectedRow ->
        match expectedRow, actual.LiteralStorage.TryFind id with
        | LiteralStorage.Materialized a, Some (LiteralStorage.Materialized b) -> a = b
        | LiteralStorage.NotMaterialized (StoragePremise.Pending _), Some (LiteralStorage.NotMaterialized (StoragePremise.Established current)) ->
            deferrals.TryFind id |> Option.map Set.toList = Some current
        | _ -> false))

/// Re-settle obligation reachability, string literal storage premises, and sentinel claims
/// after a selective rebuild step so warm rebuilds match cold settlement bit-for-bit.
let internal settleRebuildSentinels retiredOwners (refolded: bool) (graph: SemanticGraph) : Result<SemanticGraph, NodeId option * string> =
    match NodeProofs.reconcileSelectiveObligationsWithStatus retiredOwners graph with
    | Result.Error failure -> Result.Error (failure.Occurrence, failure.Reason)
    | Result.Ok (reconciled, claimsChanged) ->
        if not (hasStringLiteralOrSentinel reconciled) || reconciled.Platform.IsNone then
            Result.Ok reconciled
        else
            match Demand.tryDeferrals reconciled with
            | Result.Error failures ->
                let diagnostics = Demand.diagnostics reconciled failures
                let first = diagnostics |> List.tryHead
                let site = first |> Option.bind (fun d -> d.RelatedNodes |> List.tryHead)
                let message = first |> Option.map _.Message |> Option.defaultValue "Demand reading failed during selective sentinel settlement."
                Result.Error (site, message)
            | Result.Ok deferrals ->
                let expectedPool, layoutDiagnostics = StaticStrings.settle reconciled
                match layoutDiagnostics with
                | first :: _ ->
                    Result.Error (first.RelatedNodes |> List.tryHead, first.Message)
                | [] when not refolded && not claimsChanged && storageMatches deferrals expectedPool reconciled ->
                    match NodeProofs.settleSentinels reconciled with
                    | Result.Ok settled -> Result.Ok settled
                    | Result.Error failure -> Result.Error (failure.Occurrence, failure.Reason)
                | [] ->
                    let refreshedPool =
                        { expectedPool with
                            Edges =
                                expectedPool.Edges
                                |> List.filter (fun edge -> match edge.Role with EdgeRole.LiteralStorageHistory _ -> false | _ -> true) }
                    let established, diagnostics = storage deferrals refreshedPool
                    match diagnostics with
                    | [] -> Result.Ok established
                    | first :: _ -> Result.Error (first.RelatedNodes |> List.tryHead, first.Message)

let private byteRanges (graph: SemanticGraph) =
    // The two producers can share a target. Renew each producer's exact row,
    // using its owning recipe and current premises.
    let scalarEdges, scalarRows, scalarDiagnostics = Scalar.establishScalarRanges graph
    let scalarEdges = System.Collections.Generic.HashSet<Hyperedge>(scalarEdges, HashIdentity.Reference)
    let guards =
        graph.Edges |> List.filter (fun edge -> edge.Role = EdgeRole.MemoryAccessGuard)
        |> List.groupBy _.Target |> Map.ofList
    let rows, failures = graph.Edges |> List.filter (scalarEdges.Contains >> not) |> List.fold (fun (rows, failures) edge ->
        match edge.Role, guards.TryFind edge.Target with
        | EdgeRole.StringByteRange _, Some guards ->
            match guards with
            | [guard] ->
                match Access.byteRange graph guard with
                | Some current -> current :: rows, failures
                | None -> rows, edge.Target :: failures
            | _ -> rows, edge.Target :: failures
        | _ -> edge :: rows, failures) ([], [])
    { graph with Edges = List.rev rows @ scalarRows },
    scalarDiagnostics @ (failures |> List.rev |> List.distinct |> List.map (fun site ->
        diagnostic graph (site, Set.singleton site,
                          "A string byte read lost the storage evidence of its borrow after the final demand rows.")))

let normalize graph =
    match Demand.tryDeferrals graph with
    | Result.Error failures ->
        // Scalar allocation/write premises are independent of the demand proof.
        // A broken demand row must not leave a disproved scalar bound resident.
        let removed, current, diagnostics = Scalar.establishScalarRanges graph
        let removed = System.Collections.Generic.HashSet<Hyperedge>(removed, HashIdentity.Reference)
        let graph = { graph with Edges = (graph.Edges |> List.filter (removed.Contains >> not)) @ current }
        SemanticGraph.invalidateWitness graph, Demand.diagnostics graph failures @ diagnostics
    | Result.Ok deferrals ->
        let graph, borrowDiagnostics = borrows graph
        let graph, storageDiagnostics = storage deferrals graph
        let graph, byteDiagnostics = byteRanges graph
        SemanticGraph.invalidateWitness graph, borrowDiagnostics @ storageDiagnostics @ byteDiagnostics
