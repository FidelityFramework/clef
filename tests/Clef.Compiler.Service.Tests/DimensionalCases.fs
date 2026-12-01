// Normative: clef-lang-spec/spec/{units-of-measure,ntu-types,conformance}.md
// Shared by the discoverable xUnit suite and the narrow FSI runner.
module Clef.Compiler.Service.Tests.DimensionalCases

open Clef.Compiler.NativeTypedTree.NativeTypes
open Clef.Compiler.NativeTypedTree.DimensionAlgebra
open Clef.Compiler.NativeService
open Clef.Compiler.NativeTypedTree.Unify
open Clef.Compiler.NativeTypedTree.UnionFind
open Clef.Compiler.NativeTypedTree.Expressions.Intrinsics
open Clef.Compiler.PSGSaturation.SemanticGraph.Types
open Clef.Compiler.PSGSaturation.SemanticGraph.Diagnostics
module RecordInstances = Clef.Compiler.PSGSaturation.SemanticGraph.RecordInstances
module Placement = Clef.Compiler.PSGSaturation.SemanticGraph.Placement

let check body =
    let source = "module Dimensions\n[<Measure>] type m\n[<Measure>] type s\n" + body
    match parseAndCheck source "dimensions.clef" with
    | Success result | CheckFailure result -> result
    | ParseFailure errors -> failwithf "Parse failed: %A" errors

let noErrors result =
    let errors = result.Diagnostics |> List.filter (fun d -> d.Severity = NativeDiagnosticSeverity.Error)
    if not errors.IsEmpty then failwithf "Unexpected errors: %A" errors

[<RequireQualifiedAccess>]
type internal CheckedPhysicalReconciliationFailure =
    | Correspondence of Clef.Compiler.PSGSaturation.SemanticGraph.Segmentation.PhysicalCorrespondenceFailure
    | Reconciliation of Clef.Compiler.Nanopass.SSAAssignment.ReconciliationFailure

/// Test-only helper that always validates physical correspondence through
/// Segmentation.checkPhysicalCorrespondence before calling SSAAssignment.
let internal reconcileCheckedPhysical baseline alignment retained candidate =
    match Clef.Compiler.PSGSaturation.SemanticGraph.Segmentation.checkPhysicalCorrespondence baseline alignment retained candidate with
    | Result.Error failure -> Result.Error (CheckedPhysicalReconciliationFailure.Correspondence failure)
    | Result.Ok checkedPair ->
        Clef.Compiler.Nanopass.SSAAssignment.reconcileCheckedPhysical checkedPair
        |> Result.mapError CheckedPhysicalReconciliationFailure.Reconciliation

let bindingType name result =
    let ty = result.Graph.Nodes |> Map.values |> Seq.pick (fun node ->
        match node.Kind with
        | SemanticKind.Binding(name = bindingName) when bindingName = name -> Some (applySubst node.Type)
        | _ -> None)
    if hasUnboundVars ty || not (List.isEmpty (freeMeasureVars ty)) then
        failwithf "Binding '%s' has unresolved type %s" name (formatType ty)
    ty

let metre = Dimension.ofBase { Name = "m"; Module = ["Dimensions"] }
let second = Dimension.ofBase { Name = "s"; Module = ["Dimensions"] }
let measured measure = NativeType.TNum(CarrierRef.Carrier Types.floatTyCon, measure)
let measuredInt measure = NativeType.TNum(CarrierRef.Carrier Types.intTyCon, measure)
let product (left, right) = Dimension.mul left right
// These algebra cases enumerate only small integral exponents.
let power dimension (exponent: bigint) = Dimension.pow (int exponent) dimension
let recordFamily fields = layoutOf (NativeType.TAnon(fields, true))

let same expected actual =
    match tryUnify expected actual dummyRange with
    | Result.Ok () -> ()
    | Result.Error error -> failwith (formatError error)

let different expected actual =
    match tryUnify expected actual dummyRange with
    | Result.Error (MeasureMismatch _ | NoIntegerSolution _) -> ()
    | other -> failwithf "Expected dimensional mismatch, got %A" other

let tests = [
    "legacy numeric spellings preserve bound value identifiers", fun () ->
        let result = check "let double input = input * 2\n[<EntryPoint>]\nlet main _ = if double 3 = 6 && Dimensions.double 4 = 8 then 0 else 1\n"
        noErrors result
        if result.Diagnostics |> List.exists (fun diagnostic -> diagnostic.Code = "CCS8706") then
            failwith "An ordinary bound function identifier was treated as an obsolete numeric type"

    "legacy numeric spellings remain refused in actual type annotations", fun () ->
        let result = check "let bad (value: double) = value\n"
        if result.Diagnostics |> List.exists (fun diagnostic -> diagnostic.Code = "CCS8706" && diagnostic.Message.Contains "'double' is not a Clef source type") |> not then
            failwithf "An obsolete source type annotation lost its located refusal: %A" result.Diagnostics

    "legacy numeric spellings remain refused as unbound conversions", fun () ->
        let result = check "[<EntryPoint>]\nlet main _ = double 3\n"
        if result.Diagnostics |> List.exists (fun diagnostic -> diagnostic.Code = "CCS8706" && diagnostic.Message.Contains "'double' is not a Clef source type") |> not then
            failwithf "An unbound obsolete numeric conversion lost its located refusal: %A" result.Diagnostics

    "native kind strings preserve structural union spelling for every case and width", fun () ->
        let widths = [
            for bits in [System.Int32.MinValue; -1; 0; 1; 3; 32; System.Int32.MaxValue] do
                yield NTUWidth.Fixed bits
            yield NTUWidth.Resolved WidthDimension.Pointer
            yield NTUWidth.Resolved WidthDimension.Register
        ]
        let cases = Microsoft.FSharp.Reflection.FSharpType.GetUnionCases typeof<NTUKind>
        for case in cases do
            let fields = case.GetFields() |> Array.map (fun field -> field.PropertyType) |> Array.toList
            let arguments =
                match fields with
                | [] -> [ [||] ]
                | [width] when width = typeof<NTUWidth> -> [ for value in widths -> [|box value|] ]
                | [width; exponent] when width = typeof<NTUWidth> && exponent = typeof<int> ->
                    [ for value in widths do
                        for es in [System.Int32.MinValue; -1; 0; 2; System.Int32.MaxValue] do
                            yield [|box value; box es|] ]
                | _ -> failwithf "Uncovered native kind shape: %s" case.Name
            for arguments in arguments do
                let kind =
                    match Microsoft.FSharp.Reflection.FSharpValue.MakeUnion(case, arguments) with
                    | :? NTUKind as kind -> kind
                    | _ -> failwithf "Native kind reflection did not materialize %s" case.Name
                // %A uses the structural union formatter, independently of ToString.
                let expected = sprintf "%A" kind
                if kind.ToString() <> expected || string kind <> expected then
                    failwithf "Native kind spelling changed: expected '%s', got '%s'" expected (kind.ToString())

    "unused executable helper warning targets its source name and clears on reference", fun () ->
        let units = "module App.Units\n[<Measure>] type m\n[<Measure>] type s\nlet speed (distance: float<m>) (elapsed: float<s>) = distance / elapsed\nlet speedIntegers (distance: int<m>) (elapsed: int<s>) = distance / elapsed\n"
        let main call = "module App.Main\nopen App.Units\n[<EntryPoint>]\nlet main _ = if " + call + " then 0 else 1\n"
        let checkedFiles call =
            ["Units.clef", units; "Main.clef", main call] |> List.map (fun (file, source) ->
                match parseStringWithDefaults source file with
                | ParseSuccess input -> input
                | ParseError errors -> failwithf "Parse failed: %A" errors)
            |> fun inputs -> checkParsedInputsWithPlatformAndSources inputs None (Set.ofList ["Units.clef"; "Main.clef"])
        let result = checkedFiles "speed 12.0<m> 3.0<s> > 0.0<m/s>"
        noErrors result
        match result.Diagnostics |> List.filter Diagnostic.isUnnecessary with
        | [warning] ->
            if warning.Code <> "CCS8500" || Diagnostic.effectiveSeverity warning <> NativeDiagnosticSeverity.Warning
               || warning.Range.File <> "Units.clef" || warning.Range.Start.Line <> 5
               || warning.Range.Start.Column <> 4 || warning.Range.End.Column <> 17 then
                failwithf "Unused helper did not receive a warning at its exact name: %A" warning
        | warnings -> failwithf "Expected one own-source helper warning: %A" warnings
        let used = checkedFiles "speed 12.0<m> 3.0<s> > 0.0<m/s> && speedIntegers 12<m> 3<s> > 0<m/s>"
        noErrors used
        if used.Diagnostics |> List.exists Diagnostic.isUnnecessary then failwith "Adding a resolved reference did not clear the unused warning"

    "unused warnings require executable source ownership and preserve dependency APIs", fun () ->
        let files = [
            "Dependency.clef", "module Dependency\nlet publicApi (x: int) = x\n"
            "Application.clef", "module Application\nlet inline identity x = x\n[<EntryPoint>]\nlet main _ = identity 0\n"
        ]
        let inputs = files |> List.map (fun (file, source) ->
            match parseStringWithDefaults source file with
            | ParseSuccess input -> input
            | ParseError errors -> failwithf "Parse failed: %A" errors)
        for result in [
            checkParsedInputsWithPlatformAndSources inputs None (Set.singleton "Application.clef")
            checkParsedInputsWithPlatformAndSources inputs None Set.empty
            checkParsedInputsWithPlatform inputs None
        ] do
            noErrors result
            if result.Diagnostics |> List.exists Diagnostic.isUnnecessary then
                failwith "Dependency/library surface or a substituted inline use was incorrectly reported as unused"

    "unused warnings do not obscure a failed declaration or intentional underscore binding", fun () ->
        let source = "module Application\nlet broken (x: int) = missing\nlet _reserved (x: int) = x\n[<EntryPoint>]\nlet main _ = 0\n"
        let input =
            match parseStringWithDefaults source "Application.clef" with
            | ParseSuccess input -> input
            | ParseError errors -> failwithf "Parse failed: %A" errors
        let result = checkParsedInputsWithPlatformAndSources [input] None (Set.singleton "Application.clef")
        if not (result.Diagnostics |> List.exists (fun diagnostic -> diagnostic.Code = "CCS8009")) then
            failwith "Expected the original unresolved-value diagnostic"
        if result.Diagnostics |> List.exists Diagnostic.isUnnecessary then
            failwith "An unused warning obscured a source error or ignored an underscore declaration"

    "library output preserves public APIs even with a CPU target and main-named binding", fun () ->
        let directory = System.IO.Path.Combine(System.IO.Path.GetTempPath(), "clef-unused-library-" + System.Guid.NewGuid().ToString("N"))
        System.IO.Directory.CreateDirectory directory |> ignore
        try
            let project = System.IO.Path.Combine(directory, "Library.fidproj")
            System.IO.File.WriteAllText(System.IO.Path.Combine(directory, "Library.clef"),
                "module Library\nlet publicApi (x: int) = x\nlet main _ = 0\n")
            for target, output, expectedWarning in ["cpu", "console", true; "cpu", "library", false; "library", "library", false] do
                System.IO.File.WriteAllText(project,
                    $"[package]\nname = \"Library\"\nversion = \"0.1.0\"\n[compilation]\ntarget = \"{target}\"\n[build]\nsources = [\"Library.clef\"]\noutput_kind = \"{output}\"\n")
                match Clef.Compiler.Project.ProjectChecker.checkProject project with
                | Result.Error error -> failwith error
                | Result.Ok result ->
                    try
                        noErrors result.CheckResult
                    with error ->
                        failwithf "Library output matrix %s/%s: %s" target output error.Message
                    let warning = result.CheckResult.Diagnostics |> List.exists Diagnostic.isUnnecessary
                    if warning <> expectedWarning then
                        failwithf "Unused warning ignored project output %s/%s: %A" target output result.CheckResult.Diagnostics
                    let graph = result.CheckResult.Graph
                    let exports = graph.DeclarationRoots |> List.choose (fun (id, purpose) ->
                        if purpose <> DeclRoot.LibraryExport then None else
                        match graph.Nodes[id].Kind with
                        | SemanticKind.Binding(name = name) -> Some name
                        | other -> failwithf "Library export is not the checked binding: %A" other) |> Set.ofList
                    if expectedWarning then
                        if not exports.IsEmpty || not (graph.DeclarationRoots |> List.exists (snd >> (=) DeclRoot.EntryPoint)) then
                            failwithf "Console lost its concrete entry purpose: %A" graph.DeclarationRoots
                    elif exports <> Set.ofList ["publicApi"; "main"]
                         || (graph.DeclarationRoots |> List.exists (snd >> (=) DeclRoot.EntryPoint)) then
                        failwithf "Library main inferred execution or public roots were lost: %A / %A" exports graph.DeclarationRoots
        finally
            System.IO.Directory.Delete(directory, true)

    "explicit library entry conflict preserves checked concrete and retention purposes", fun () ->
        let input =
            match parseStringWithDefaults "module Library\n[<EntryPoint>]\nlet start _ = 0\n" "Library.clef" with
            | ParseSuccess input -> input
            | ParseError errors -> failwithf "Parse failed: %A" errors
        for libraryOutput in [false; true] do
            let librarySources = if libraryOutput then Some(Set.singleton "Library.clef") else None
            let result = checkParsedInputsWithDeclarations [input] None Set.empty librarySources None
            let conflicts = result.Diagnostics |> List.filter (fun diagnostic -> diagnostic.Code = "CCS8417")
            if libraryOutput then
                match conflicts with
                | [diagnostic] ->
                    if diagnostic.Severity <> NativeDiagnosticSeverity.Error
                       || diagnostic.Message <> "An explicit EntryPoint declaration is not permitted in library output."
                       || diagnostic.Range.File <> "Library.clef" || diagnostic.Range.Start.Line <> 3
                       || diagnostic.Range.Start.Column <> 4 || diagnostic.Range.End.Column <> 9 then
                        failwithf "Library mode conflict lost its exact source reason/location: %A" diagnostic
                    let declaration = List.exactlyOne diagnostic.RelatedNodes
                    match result.Graph.Nodes[declaration].Kind with
                    | SemanticKind.Binding("start", _, _, Some DeclRoot.EntryPoint) -> ()
                    | other -> failwithf "Conflict rewrote the explicit entry annotation: %A" other
                    if not (List.contains (declaration, DeclRoot.LibraryExport) result.Graph.DeclarationRoots) then
                        failwith "Explicit concrete annotation suppressed independent public export eligibility"
                | _ -> failwithf "Expected one exact library entry conflict: %A" conflicts
            else
                noErrors result
                if not conflicts.IsEmpty then failwithf "Executable output inherited the library conflict: %A" conflicts
            if not (result.Graph.DeclarationRoots |> List.exists (snd >> (=) DeclRoot.EntryPoint)) then
                failwith "The checked concrete entry purpose was lost"

    "library roots use checked enclosing visibility and retain separate tuple declarations", fun () ->
        let source = """module Library
let publicValue = true
let private hiddenValue = false
let internal assemblyValue = false
let inline expanded x = x
[<Literal>]
let constantValue = 7
let left, right = true, false
module private Hidden =
    let apparentlyPublic = true
module Visible =
    let nestedPublic = true
    let private nestedPrivate = false
let main _ = true
"""
        let input =
            match parseStringWithDefaults source "Library.clef" with
            | ParseSuccess input -> input
            | ParseError errors -> failwithf "Parse failed: %A" errors
        let result = checkParsedInputsWithDeclarations [input] None Set.empty (Some(Set.singleton "Library.clef")) None
        noErrors result
        let exports = result.Graph.DeclarationRoots |> List.map (fun (id, purpose) ->
            if purpose <> DeclRoot.LibraryExport then failwithf "Retention fabricated concrete purpose %A" purpose
            match result.Graph.Nodes[id].Kind with
            | SemanticKind.Binding(name = name) -> name
            | other -> failwithf "Export does not identify a checked binding: %A" other) |> Set.ofList
        if exports <> Set.ofList ["publicValue"; "left"; "right"; "nestedPublic"; "main"] then
            failwithf "Incorrect public library surface: %A" exports

    "library generic source remains retained beside its used specializations", fun () ->
        let input =
            match parseStringWithDefaults "module Library\nlet identity x = x\nlet booleanValue = identity true\nlet unitValue = identity ()\n" "Library.clef" with
            | ParseSuccess input -> input
            | ParseError errors -> failwithf "Parse failed: %A" errors
        let result = checkParsedInputsWithDeclarations [input] None Set.empty (Some(Set.singleton "Library.clef")) None
        noErrors result
        let graph = result.Graph
        let declaration =
            graph.DeclarationRoots
            |> List.choose (fun (id, purpose) ->
                match purpose, graph.Nodes[id].Kind with
                | DeclRoot.LibraryExport, SemanticKind.Binding(name = "identity") -> Some id
                | _ -> None)
            |> List.exactlyOne
        if not (graph.Nodes[declaration].IsReachable) then failwith "The generic library template was retired"
        let derivations =
            graph.Nodes.Values
            |> Seq.choose (fun node ->
                match node.Metadata.TryFind SchemeMetadata.Specialization with
                | Some(MetadataValue.Specialization trace) when trace.SourceDeclaration = declaration -> Some trace
                | _ -> None)
            |> Seq.toList
        let clones = derivations |> List.map _.CloneDeclaration |> Set.ofList
        if clones.Count <> 2 || (derivations |> List.exists _.RetiresSource) then
            failwithf "Internal instances erased or falsely retired the source library template: %A" derivations

    "library dependencies stay retained without becoming export roots", fun () ->
        let files = [
            "Dependency.clef", "module Dependency\nlet data = true\nlet unusedApi (x: bool) = x\n"
            "Library.clef", "module Library\nlet publicApi (x: bool) = if x then Dependency.data else false\n"
        ]
        let inputs = files |> List.map (fun (path, source) ->
            match parseStringWithDefaults source path with
            | ParseSuccess input -> input
            | ParseError errors -> failwithf "Parse failed: %A" errors)
        let result = checkParsedInputsWithDeclarations inputs None Set.empty (Some(Set.singleton "Library.clef")) None
        noErrors result
        match result.Graph.DeclarationRoots with
        | [id, DeclRoot.LibraryExport] ->
            match result.Graph.Nodes[id].Kind with
            | SemanticKind.Binding(name = "publicApi") -> ()
            | other -> failwithf "Wrong owned declaration rooted: %A" other
        | roots -> failwithf "Imported implementation became an export or entry point: %A" roots
        if not (result.Graph.Nodes.Values |> Seq.exists (fun node ->
            match node.Kind with SemanticKind.Binding(name = "data") -> true | _ -> false)) then
            failwith "Retention lost the exported body's dependency"

    "stateless library checks mint distinct declaration epochs without changing source identity lookup", fun () ->
        let input =
            match parseStringWithDefaults "module Library\nlet publicValue = true\n" "Library.clef" with
            | ParseSuccess input -> input
            | ParseError errors -> failwithf "Parse failed: %A" errors
        let check identities = checkParsedInputsWithDeclarations [input] None Set.empty (Some(Set.singleton "Library.clef")) identities
        let declaration result =
            noErrors result
            let id, _ = List.exactlyOne result.Graph.DeclarationRoots
            let node = result.Graph.Nodes[id]
            match Map.tryFind "Source.DeclarationIncarnation" node.Metadata, Map.tryFind "SourceBinding.NameRange" node.Metadata with
            | Some(MetadataValue.String identity), Some(MetadataValue.SourceRange range) -> identity, range
            | values -> failwithf "Checked declaration lost source provenance: %A" values
        let first, range = check None |> declaration
        let second, nextRange = check None |> declaration
        if first = second || range <> nextRange then
            failwith "Cold checking reused declaration authority or changed its exact identifier lookup"
        let supplied, _ = check (Some(Map.ofList [range, first])) |> declaration
        if supplied <> first then failwith "Complete source identity observation was replaced by a fresh identity"

    "retained numeric census refuses deletion of both a claim and its recorded requirement", fun () ->
        let input =
            match parseStringWithDefaults "module Library\nlet publicApi (x: int) = x\n" "Library.clef" with
            | ParseSuccess input -> input
            | ParseError errors -> failwithf "Parse failed: %A" errors
        let result = checkParsedInputsWithDeclarations [input] None Set.empty (Some(Set.singleton "Library.clef")) None
        noErrors result
        let graph = result.Graph
        let validate = Clef.Compiler.Baker.Recipes.NumericCarrierRecipes.completeness
        if not (validate graph).IsEmpty then failwithf "Generated ledger is incomplete: %A" (validate graph)
        let claim, info = graph.Nodes |> Map.toList |> List.pick (fun (id, node) ->
            match node.Kind with
            | SemanticKind.Obligation info when info.Kind = "numeric-carrier-coverage" -> Some(id, info)
            | _ -> None)
        match info.Body with
        | ObligationBody.Pending _ -> ()
        | body -> failwithf "An open exported input acquired a ready width claim: %A" body
        let unsettledReason = "NumericPublication: The required integer carrier has no finite observable range and settled positive width."
        match Clef.Compiler.PSGSaturation.SemanticGraph.NumericPublication.project graph with
        | Result.Error failures ->
            if not (failures |> List.exists (fun failure -> failure.Reason = unsettledReason)) then
                failwithf "The open input lost its currentness-first refusal: %A" failures
            if not (failures |> List.exists (fun failure -> failure.Occurrence = Some claim && failure.Reason.StartsWith("NumericPublication: Pending claim " + info.Id + ": "))) then
                failwithf "The open input lost its exact Pending claim identity: %A" failures
        | Result.Ok _ -> failwith "An open Pending input granted strict numeric publication"
        let incidence = graph.Edges |> List.find (fun edge -> edge.Role = EdgeRole.Constrains && edge.Target = claim)
        let domain = graph.Edges |> List.pick (fun edge ->
            match edge.Role with EdgeRole.NumericDomain domain -> Some domain | _ -> None)
        let site = incidence.Sources |> List.find domain.Required.Contains
        let withoutIncidence =
            { graph with Edges = graph.Edges |> List.filter (fun edge -> edge.Role <> EdgeRole.Constrains || edge.Target <> claim) }
        if not (validate withoutIncidence |> List.exists (fun (_, reason) -> reason.Contains "source incidence" && reason.Contains info.Id)) then
            failwith "Dropping a claim's source incidence escaped the completeness check"
        let withoutBoth =
            { graph with
                Nodes = graph.Nodes.Remove claim
                Edges = graph.Edges |> List.filter (fun edge -> edge.Target <> claim && not (List.contains claim edge.Sources))
                        |> List.map (fun edge ->
                            match edge.Role with
                            | EdgeRole.NumericDomain domain -> { edge with Role = EdgeRole.NumericDomain { domain with Required = domain.Required.Remove site } }
                            | _ -> edge) }
        if not (validate withoutBoth |> List.exists (fun (_, reason) -> reason.Contains "missing or duplicate claim" && reason.Contains info.Id)) then
            failwith "Deleting both the claim and its recorded requirement fabricated a complete ledger"
        match Clef.Compiler.PSGSaturation.SemanticGraph.NumericPublication.project withoutBoth with
        | Result.Error failures ->
            if not (failures |> List.exists (fun failure -> failure.Reason = unsettledReason)) then
                failwithf "Claim deletion hid the earlier unsettled-domain refusal: %A" failures
            if failures |> List.exists (fun failure -> failure.Reason.Contains "completeness") then
                failwithf "Strict publication consulted completeness before currentness: %A" failures
        | Result.Ok _ -> failwith "Claim deletion admitted an unsettled source domain"

    "retained division owes separate Pending capacity and nonzero claims", fun () ->
        let input =
            match parseStringWithDefaults "module Library\nlet quotient (a: int) (b: int) = a / b\n" "Library.clef" with
            | ParseSuccess input -> input
            | ParseError errors -> failwithf "Parse failed: %A" errors
        let result = checkParsedInputsWithDeclarations [input] None Set.empty (Some(Set.singleton "Library.clef")) None
        noErrors result
        let graph = result.Graph
        let operation = graph.Nodes.Values |> Seq.filter (fun node ->
            match Clef.Compiler.Baker.Ingredients.NumericOperations.operation graph node with
            | Some(_, NumericOperationKind.Divide, [_; _], _) -> true
            | _ -> false) |> Seq.exactlyOne
        let claims = graph.Edges |> List.filter (fun edge -> edge.Role = EdgeRole.Constrains && List.contains operation.Id edge.Sources)
                     |> List.choose (fun edge ->
                         match graph.Nodes[edge.Target].Kind with
                         | SemanticKind.Obligation info when info.Kind = "numeric-operation-proof" -> Some info
                         | _ -> None)
        let expected = ["numeric-operation-coverage"; "numeric-operation-divisor-nonzero"]
                       |> List.mapi (Clef.Compiler.Baker.Ingredients.NumericOperations.claimId operation) |> Set.ofList
        if claims.Length <> 2 || (claims |> List.map _.Id |> Set.ofList) <> expected then
            failwithf "Division lost separate capacity/definedness identities: %A" claims
        for claim in claims do
            match claim.Body with
            | ObligationBody.Pending reasons when not reasons.IsEmpty -> ()
            | body -> failwithf "Open division invented ready premises: %A" body
        if not (Clef.Compiler.Baker.Recipes.NumericCarrierRecipes.completeness graph).IsEmpty then
            failwith "Division source census and generated claims disagree"

    "retained generic templates do not lend claim identities to numeric specializations", fun () ->
        let input =
            match parseStringWithDefaults "module Library\nlet scale (x: int) tag = x * 2\nlet firstValue = scale 3 true\nlet secondValue = scale 7 ()\n" "Library.clef" with
            | ParseSuccess input -> input
            | ParseError errors -> failwithf "Parse failed: %A" errors
        let result = checkParsedInputsWithDeclarations [input] None Set.empty (Some(Set.singleton "Library.clef")) None
        noErrors result
        let graph = result.Graph
        let template =
            graph.DeclarationRoots |> List.choose (fun (id, purpose) ->
                match purpose, graph.Nodes[id].Kind with
                | DeclRoot.LibraryExport, SemanticKind.Binding(name = "scale") -> Some id
                | _ -> None) |> List.exactlyOne
        let subtree root =
            let rec visit seen id =
                if Set.contains id seen then seen
                else graph.Nodes[id].Children |> List.fold visit (Set.add id seen)
            visit Set.empty root |> Set.toList |> List.map (fun id -> graph.Nodes[id])
        let instances =
            graph.Nodes.Values
            |> Seq.choose (fun node ->
                match node.Metadata.TryFind SchemeMetadata.Specialization with
                | Some(MetadataValue.Specialization trace) when trace.SourceDeclaration = template -> Some trace.CloneDeclaration
                | _ -> None)
            |> Set.ofSeq
        if instances.Count <> 2 then failwithf "Expected two independently typed specializations: %A" instances
        let sites declaration =
            let nodes = subtree declaration
            let parameter = nodes |> List.pick (fun node ->
                match node.Kind with
                | SemanticKind.Lambda(parameters, _, _, _, _) ->
                    parameters |> List.tryPick (fun (name, _, id) -> if name = "x" then Some graph.Nodes[id] else None)
                | _ -> None)
            let operation = nodes |> List.filter (fun node ->
                match Clef.Compiler.Baker.Ingredients.NumericOperations.operation graph node with
                | Some(_, NumericOperationKind.Multiply, [_; _], _) -> true
                | _ -> false) |> List.exactlyOne
            parameter, operation
        let claim key kind (site: SemanticNode) =
            let id, info = graph.Nodes |> Map.toList |> List.choose (fun (id, node) ->
                match node.Kind with
                | SemanticKind.Obligation info when info.Id = key && info.Kind = kind -> Some(id, info)
                | _ -> None) |> List.exactlyOne
            let incidence = graph.Edges |> List.filter (fun edge -> edge.Role = EdgeRole.Constrains && edge.Target = id) |> List.exactlyOne
            if not (List.contains site.Id incidence.Sources) then failwithf "Claim %s lost its exact subject" key
            info.Id
        let sourceKey role site =
            let key = Clef.Compiler.Baker.Ingredients.Obligations.sourceClaimId role site |> Option.get
            if not (key.StartsWith("claim_", System.StringComparison.Ordinal)) then failwith "Template lost canonical claim identity"
            key
        let parameter, operation = sites template
        let templateKeys =
            [ claim (sourceKey "numeric-carrier-coverage" parameter) "numeric-carrier-coverage" parameter
              claim (sourceKey "numeric-operation-coverage" operation) "numeric-operation-proof" operation ]
        let role = "numeric-carrier-coverage"
        let issue = Clef.Compiler.Baker.Ingredients.Obligations.sourceClaimId
        let read = Clef.Compiler.Baker.Ingredients.Obligations.commonSourceClaimId
        let site epoch =
            Clef.Compiler.Baker.Ingredients.Obligations.declarationIdentity epoch 7L "Library.clef" ["Library"; "scale"] + "/0"
        let at (node: SemanticNode) text =
            { node with Metadata = node.Metadata.Add("Source.ObligationSite", MetadataValue.String text) }
        let ordinary text = at parameter text
        let epoch = System.Guid.Parse("12345678-9abc-def0-1234-56789abcdef0")
        let generated = ordinary (site epoch)
        let zero = ordinary (site System.Guid.Empty)
        let raw = issue role generated |> Option.get
        let canonical = issue role zero |> Option.get
        if raw = canonical || read role raw generated <> Some canonical || read role canonical zero <> Some canonical then
            failwith "Reading a source claim must equal issuing the same declaration and occurrence at the zero epoch"
        if (read role templateKeys.Head parameter).IsNone then
            failwith "The checked template's issued carrier claim lost its source reading"
        let malformed text =
            let subject = ordinary text
            subject, (issue role subject |> Option.get)
        let alphabet = epoch.ToString("N")
        let specialized = graph.Nodes[Set.minElement instances]
        match specialized.Metadata.TryFind SchemeMetadata.Specialization with
        | Some(MetadataValue.Specialization _) -> ()
        | _ -> failwith "The specialization control requires a checker-issued specialization"
        let refusals =
            [ "wrong role", "numeric-operation-coverage", (generated, raw)
              "other checked occurrence", role, (operation, templateKeys.Head)
              "specialized occurrence carrying the template site", role, (at specialized (site epoch), raw)
              "upper-case epoch", role, malformed ("decl_" + alphabet.ToUpperInvariant() + "_7_41/0")
              "nonhex epoch", role, malformed ("decl_g" + alphabet[1..] + "_7_41/0")
              "short epoch", role, malformed ("decl_" + alphabet[..15] + "_7_41/0")
              "missing epoch separator", role, malformed ("decl_" + alphabet + "!7_41/0") ]
        for label, candidateRole, (subject, name) in refusals do
            if (read candidateRole name subject).IsSome then failwithf "Unexpected common source claim for %s" label
        let pendingCarrierProof (current: SemanticGraph) subject =
            current.Edges |> List.choose (fun edge ->
                match edge.Class, edge.Role, edge.Ordinal, edge.Sources, current.Nodes.TryFind edge.Target with
                | EdgeClass.Obligation, EdgeRole.Constrains, 0, [site; _], Some { Kind = SemanticKind.Obligation info }
                    when site = subject && info.Kind = "numeric-carrier-coverage" ->
                    match info.Body with
                    | ObligationBody.Pending _ -> Some (info, edge)
                    | _ -> None
                | _ -> None)
            |> List.exactlyOne
        let generated =
            instances |> Set.toList |> List.map (fun declaration ->
                for node in subtree declaration do
                    if node.Metadata.ContainsKey "Source.ObligationSite" || node.Metadata.ContainsKey "Source.DeclarationIncarnation" then
                        failwithf "Generated node %A retained source declaration or occurrence identity" node.Id
                    for role in ["numeric-carrier-coverage"; "numeric-operation-coverage"] do
                        if (Clef.Compiler.Baker.Ingredients.Obligations.sourceClaimId role node).IsSome then
                            failwith "A generated specialization subtree borrowed its template's claim identity"
                sites declaration)
        let generatedKeys =
            generated |> List.collect (fun (parameter, operation) ->
                let info, _ = pendingCarrierProof graph parameter.Id
                [ info.Id; claim (sprintf "numeric_operation_%d_0" (NodeId.value operation.Id)) "numeric-operation-proof" operation ])
        let selectedKeys = templateKeys @ generatedKeys
        if (List.distinct selectedKeys).Length <> 6 then
            failwithf "Template or clone carrier/operation identities collide: %A" selectedKeys
        let claims =
            graph.Nodes.Values
            |> Seq.choose (fun node ->
                match node.Kind with
                | SemanticKind.Obligation info when info.Kind = "numeric-carrier-coverage" || info.Kind = "numeric-operation-proof" -> Some info.Id
                | _ -> None)
            |> Seq.toList
        if claims.IsEmpty || (List.distinct claims).Length <> claims.Length then
            failwithf "Numeric specialization claims are absent or collide: %A" claims
        if not (Clef.Compiler.Baker.Recipes.NumericCarrierRecipes.completeness graph).IsEmpty then
            failwith "Source template and generated specialization census disagree"

        let moved, peer =
            match generated |> List.map fst |> List.sortBy _.Id with
            | [moved; peer] when moved.IsReachable && peer.IsReachable -> moved, peer
            | _ -> failwith "Expected two reached specialized parameters"
        let allIds = graph.Nodes.Keys |> Set.ofSeq
        let alignment = allIds |> Seq.map (fun id -> id, id) |> Map.ofSeq
        let remapped, plan =
            match reconcileCheckedPhysical graph alignment (Set.remove moved.Id allIds) graph with
            | Result.Ok pair -> pair
            | Result.Error reason -> failwithf "Checked specialized carrier remap refused: %A" reason
        let transport id = plan.NodeRemap[id]
        if not (moved.Id < peer.Id && transport peer.Id = peer.Id && transport moved.Id > peer.Id) then
            failwithf "Specialized carrier remap did not reverse the selected parameter order: %A -> %A" moved.Id (transport moved.Id)
        if generated |> List.exists (fun (_, operation) -> transport operation.Id <> operation.Id) then
            failwith "A numeric operation moved during the carrier-only remap control"
        let failures = Clef.Compiler.Baker.Recipes.NumericCarrierRecipes.completeness remapped
        if not failures.IsEmpty then failwithf "Remapped numeric carrier census refused: %A" failures

        let checkClaim (site: SemanticNode) =
            let oldInfo, oldEdge = pendingCarrierProof graph site.Id
            let currentInfo, currentEdge = pendingCarrierProof remapped (transport site.Id)
            let expected =
                { oldEdge with Target = transport oldEdge.Target
                               Sources = List.map transport oldEdge.Sources }
            let edgeRow = Clef.Compiler.PSGSaturation.SemanticGraph.Reachability.shadowEdgeRow
            if oldInfo <> currentInfo || edgeRow currentEdge <> edgeRow expected then
                failwithf "Remap changed the carrier claim body, identity or ordered binding at %A" site.Id
            currentInfo, currentEdge.Target
        let movedInfo, movedClaim = checkClaim moved
        let peerInfo, _ = checkClaim peer
        if movedInfo.Id = peerInfo.Id then failwith "Distinct specialized parameters share a carrier claim"

        let tampered = { remapped.Nodes[movedClaim] with Kind = SemanticKind.Obligation { movedInfo with Id = peerInfo.Id } }
        let duplicated = { remapped with Nodes = remapped.Nodes.Add(movedClaim, tampered) }
        let failures = Clef.Compiler.Baker.Recipes.NumericCarrierRecipes.completeness duplicated
        let refusal site key = site, "Numeric obligation completeness: missing or duplicate claim " + key
        if not (List.contains (refusal (transport moved.Id) movedInfo.Id) failures &&
                List.contains (refusal (transport peer.Id) peerInfo.Id) failures) then
            failwithf "Duplicate carrier identity did not refuse both exact subjects: %A" failures

    "measured real literals retain exact source points beside their numeric carrier", fun () ->
        let result = check "let distance = 12.0<m>\nlet elapsed = 3.0<s>\n"
        noErrors result
        for source, expected, dimension in ["12.0", bigint 12, metre; "3.0", bigint 3, second] do
            let node, value = result.Graph.Nodes.Values |> Seq.pick (fun node ->
                match node.Metadata |> Map.tryFind "Numeric.RealLiteral" with
                | Some (MetadataValue.RealLiteral(text, value)) when text = source -> Some (node, value)
                | _ -> None)
            if value.Numerator <> expected || value.Denominator <> bigint.One then
                failwithf "Measured literal %s lost its exact value: %A" source value
            if node.ValueRange.IsSome then failwith "A real source point was fabricated as an integer ValueRange"
            same (measured dimension) node.Type
        same (measured metre) (bindingType "distance" result)
        same (measured second) (bindingType "elapsed" result)

    "real literal metadata preserves decimal fractions signs separators and exponents", fun () ->
        for source, numerator, denominator in [
            "0.1", bigint.One, bigint 10
            "-1.25e+2", bigint -125, bigint.One
            "1_2.5e-1", bigint 5, bigint 4
            "-0.000", bigint.Zero, bigint.One
        ] do
            let result = check $"let value = {source}<m>\n"
            noErrors result
            let node, text, value = result.Graph.Nodes.Values |> Seq.pick (fun node ->
                match node.Metadata |> Map.tryFind "Numeric.RealLiteral" with
                | Some (MetadataValue.RealLiteral(text, value)) -> Some (node, text, value)
                | _ -> None)
            if text <> source || value.Numerator <> numerator || value.Denominator <> denominator then
                failwithf "Real literal %s lost its source identity or exact decimal value: %s, %A" source text value
            if node.ValueRange.IsSome then failwith "A fractional source point was coerced into an integer range"
            match node.Kind with
            | SemanticKind.Literal (NativeLiteral.Float _) -> ()
            | other -> failwithf "Real metadata replaced the existing runtime literal carrier: %A" other

    "real literal underflow cannot erase a nonzero exact source point", fun () ->
        let result = check "let tiny = 1e-400<m>\n"
        noErrors result
        let node, value = result.Graph.Nodes.Values |> Seq.pick (fun node ->
            match node.Metadata |> Map.tryFind "Numeric.RealLiteral" with
            | Some (MetadataValue.RealLiteral("1e-400", value)) -> Some (node, value)
            | _ -> None)
        if value.Numerator <> bigint.One || value.Denominator <> System.Numerics.BigInteger.Pow(bigint 10, 400) then
            failwithf "Hosted underflow replaced the source value: %A" value
        match node.Kind with
        | SemanticKind.Literal (NativeLiteral.Float (approximation, _)) when approximation = 0.0 -> ()
        | other -> failwithf "Expected the underflowing approximation beside exact source evidence: %A" other
        if node.ValueRange.IsSome then failwith "Real underflow manufactured an integer singleton zero"

    "real literals beyond exact-source limits have an explicit diagnostic", fun () ->
        for source in ["1e4097"; "1e-4097"; "0." + String.replicate 4096 "1"] do
            let result = check $"let value = {source}<m>\n"
            if not (result.Diagnostics |> List.exists (fun diagnostic ->
                diagnostic.Code = "CCS8401"
                && diagnostic.Severity = NativeDiagnosticSeverity.Error
                && diagnostic.Range.File = "dimensions.clef")) then
                failwithf "Unsupported exact real literal was not diagnosed: %A" result.Diagnostics
            if result.Graph.Nodes.Values |> Seq.exists (fun node -> Map.containsKey "Numeric.RealLiteral" node.Metadata) then
                failwith "A rejected exact real literal still acquired source evidence"

    "dimensional obligations retain actual operands, results and graph premises", fun () ->
        let result = check """let speed (distance: float<m>) (elapsed: float<s>) = distance / elapsed
[<EntryPoint>]
let main _ = if speed 12.0<m> 3.0<s> > 0.0<m/s> then 0 else 1
"""
        noErrors result
        let obligations = Clef.Compiler.Nanopass.ObligationDischarge.ofGraph result.Graph
        let division = obligations |> List.tryFind (fun ob -> ob.Kind = "dimension-quotient")
        match division with
        | Some { Body = ObligationBody.DimensionalRelation(DimensionalRule.Quotient, left, right, Some actual) } ->
            if left <> metre || right <> second || actual <> product(metre, Dimension.inv second) then
                failwithf "Incorrect dimensional evidence: %A" division
        | _ -> failwithf "Missing structured division obligation: %A" obligations
        if not (obligations |> List.exists (fun ob -> ob.Kind = "dimension-comparison")) then
            failwith "Measured comparison lost its compatibility obligation"

    "dimensional recipes check a corrupt graph result instead of recomputing it", fun () ->
        let result = check """let speed (distance: float<m>) (elapsed: float<s>) = distance / elapsed
[<EntryPoint>]
let main _ = if speed 12.0<m> 3.0<s> > 0.0<m/s> then 0 else 1
"""
        noErrors result
        let nodes = result.Graph.Nodes |> Map.map (fun _ node ->
            match node.Kind, node.Type with
            | SemanticKind.Application _, NativeType.TNum(_, dimension)
                when dimension = product(metre, Dimension.inv second) -> { node with Type = measured metre }
            | _ -> node)
        let corrupted = { result.Graph with Nodes = nodes }
        let enrichment = Clef.Compiler.Nanopass.ObligationElaboration.elaborate corrupted
        let evidence = enrichment.NewNodes |> List.choose (fun node ->
            match node.Kind with SemanticKind.Obligation ob -> Some ob | _ -> None)
        if not (evidence |> List.exists (fun ob ->
            match ob.Body with
            | ObligationBody.DimensionalRelation(DimensionalRule.Quotient, _, _, Some actual) -> actual = metre
            | _ -> false)) then
            failwith "Recipe replaced the graph's incorrect result with a manufactured correct dimension"

    "dimensional re-elaboration retains snapshot facts after another inference session", fun () ->
        let result = check """let divide (left: float<'u>) (right: float<'v>) = left / right
[<EntryPoint>]
let main _ = if divide 12.0<m> 3.0<s> > 0.0<m/s> then 0 else 1
"""
        noErrors result
        let bodies () =
            (Clef.Compiler.Nanopass.ObligationElaboration.elaborate result.Graph).NewNodes
            |> List.choose (fun node ->
                match node.Kind with
                | SemanticKind.Obligation { Body = ObligationBody.DimensionalRelation _ as body } -> Some body
                | _ -> None)
        let before = bodies ()
        let variables =
            before
            |> List.collect (function
                | ObligationBody.DimensionalRelation (_, left, right, output) ->
                    left :: right :: Option.toList output
                    |> List.collect (fun dim -> dim.Vars |> Map.toList |> List.map fst)
                | _ -> [])
            |> List.distinct
        if variables.IsEmpty then failwith "Expected formal dimension variables in the retained generic operation"
        try
            resetTypeParamCounter ()
            check "let ratio = 1.0<m> / 2.0<s>\n" |> noErrors
            // A later session may reuse the retained graph's variable IDs.
            // Bind any IDs not already reused, making store contamination
            // observable even if fresh-variable allocation order changes.
            for variable in variables do
                if lookupMeasure variable |> Option.isNone then
                    bindMeasures [ variable, Dimension.one ]
            if bodies () <> before then
                failwith "Dimensional obligations read another inference session instead of retained graph facts"
        finally
            resetTypeParamCounter ()

    "record layout remains a deferred family with unresolved fields in any position", fun () ->
        let unknowns = [
            TypeLayout.Opaque
            TypeLayout.Inline(-1, -1)
            TypeLayout.Inline(4, -1)
        ]
        for layout in unknowns do
            let unknown = NativeType.TApp({ Types.boolTyCon with Layout = layout }, [])
            for fields in [ [unknown; Types.boolType]; [Types.boolType; unknown]; [Types.boolType; unknown; Types.charType] ] do
                let actual = recordFamily (fields |> List.mapi (fun i ty -> string i, ty))
                if actual <> TypeLayout.Record then
                    failwithf "A later field fabricated a layout after %A: %A" layout actual

    "record layout remains a deferred family with target-dependent fields", fun () ->
        let fields = [
            Types.intType
            Types.stringType
            NativeType.TApp(Types.arrayTyCon, [Types.boolType])
            NativeType.TNativePtr Types.boolType
            NativeType.TApp(Types.fnPtrTyCon, [])
            NativeType.TByref(Types.boolType, ByrefKind.InOut)
            NativeType.TTuple([Types.boolType], false)
            NativeType.TFun(Types.boolType, Types.boolType)
            NativeType.TApp({ Types.boolTyCon with Layout = TypeLayout.NTUCompound 3 }, [])
        ]
        for field in fields do
            let actual = recordFamily ["value", field; "marker", Types.boolType]
            if actual <> TypeLayout.Record then
                failwithf "Target-independent checking selected a machine layout for %s: %A" (formatType field) actual

    "layout defers target-dependent option and result payloads", fun () ->
        let resultTyCon = mkTypeConRef "result" 2 TypeLayout.Union
        for payload in [Types.intType; Types.stringType; NativeType.TNativePtr Types.boolType] do
            let types = [
                NativeType.TApp(Types.optionTyCon, [payload])
                NativeType.TApp(resultTyCon, [payload; Types.boolType])
                NativeType.TApp(resultTyCon, [Types.boolType; payload])
                NativeType.TApp(resultTyCon, [payload; freshTypeVar dummyRange])
            ]
            for ty in types do
                match layoutOf ty with
                | TypeLayout.Inline(size, align) when size >= 0 && align > 0 ->
                    failwithf "A payload with unresolved layout acquired concrete storage: %s -> %d/%d" (formatType ty) size align
                | _ -> ()

    "layout defers union carrier policy even for known payloads", fun () ->
        // option-operations-representation.md §2: tag width is platform policy;
        // §2.1: JSIR may erase a carrier after proving its payload excludes undefined.
        let resultTyCon = mkTypeConRef "result" 2 TypeLayout.Union
        for payload in [Types.boolType; Types.charType; measured metre] do
            for ty in [ NativeType.TApp(Types.optionTyCon, [payload]); NativeType.TApp(resultTyCon, [payload; Types.boolType]) ] do
                match layoutOf ty with
                | TypeLayout.Inline(size, align) when size >= 0 && align > 0 ->
                    failwithf "Source type selected a union carrier before its target policy: %s -> %d/%d" (formatType ty) size align
                | _ -> ()

    "known record fields still defer byte layout until saturation", fun () ->
        let cases = [
            [], TypeLayout.Record
            ["flag", Types.boolType], TypeLayout.Record
            ["first", Types.boolType; "character", Types.charType; "last", Types.boolType], TypeLayout.Record
            ["dimension", NativeType.TMeasure metre; "flag", Types.boolType], TypeLayout.Record
        ]
        for fields, expected in cases do
            let actual = recordFamily fields
            if actual <> expected then failwithf "Expected %A, got %A" expected actual

    "record family does not sum large field extents during type checking", fun () ->
        let large = NativeType.TApp({ Types.boolTyCon with Layout = TypeLayout.Inline(System.Int32.MaxValue, 1) }, [])
        let actual = recordFamily ["first", large; "second", large; "third", large]
        if actual <> TypeLayout.Record then failwithf "Aggregate layout overflow produced fabricated storage: %A" actual

    "layout deferral keeps generic measured code usable", fun () ->
        let result = check "type Reading<[<Measure>] 'u, 'a> = { Context: 'a; Quantity: float<'u>; Valid: bool }\nlet reading = { Context = true; Quantity = 1.0<m>; Valid = true }\nlet length = reading.Quantity\n"
        noErrors result
        same (measured metre) (bindingType "length" result)
        let declarationLayout = result.Graph.Nodes.Values |> Seq.pick (fun node ->
            match node.Kind, node.Type with
            | SemanticKind.TypeDef(name = "Reading"), NativeType.TApp(tc, _) -> Some tc.Layout
            | _ -> None)
        if declarationLayout <> TypeLayout.Record then
            failwithf "Generic declaration fixed storage before its context type was known: %A" declarationLayout

    "power survives elaboration", fun () ->
        let result = check "let keep (x: float<m^2>) = x\n"
        noErrors result
        match bindingType "keep" result with
        | NativeType.TFun(NativeType.TNum(_, measure), _) ->
            same (measured (product(metre, metre))) (measured measure)
            different (measured metre) (measured measure)
        | ty -> failwithf "Measure lost during elaboration: %s" (formatType ty)

    "measures participate in identity", fun () ->
        different (measured metre) (measured second)
        different (measured metre) (measured (Dimension.ofBase { Name = "m"; Module = ["Other"] }))
        different (measured metre) Types.floatType

    "Abelian group equality", fun () ->
        let equivalent = [
            product(metre, second), product(second, metre)
            product(product(metre, second), metre), product(metre, product(second, metre))
            product(Dimension.one, metre), metre
            product(metre, Dimension.inv metre), Dimension.one
            Dimension.inv(product(metre, second)), product(Dimension.inv metre, Dimension.inv second)
        ]
        for left, right in equivalent do same (measured left) (measured right)
        same Types.floatType (measured Dimension.one)

    "literal and abbreviation survive elaboration", fun () ->
        let result = check "[<Measure>] type acceleration = m/s^2\nlet value: float<acceleration> = 1.0<m/s^2>\n"
        noErrors result
        same (measured (product(metre, Dimension.inv(product(second, second))))) (bindingType "value" result)

    "integer measures survive elaboration", fun () ->
        let result = check "let value: int<m^2> = 1<m*m>\n"
        noErrors result
        same (measuredInt (product(metre, metre))) (bindingType "value" result)

    "incompatible annotation is diagnosed", fun () ->
        let result = check "let value: float<m> = 1.0<s>\n"
        if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8040" && d.Severity = NativeDiagnosticSeverity.Error && d.Range.File = "dimensions.clef")) then
            failwith "Expected a located diagnostic for incompatible measures"

    "unknown measure is diagnosed", fun () ->
        let result = check "let value = 1.0<missing>\n"
        if not (result.Diagnostics |> List.exists (fun d -> d.Severity = NativeDiagnosticSeverity.Error && d.Message.Contains "missing")) then
            failwith "Unknown measure silently accepted"

    "measure syntax equivalences", fun () ->
        for annotation, literal in [
            "m * s", "s m"
            "m s", "s*m"
            "m/s/s", "m/s^2"
            "/s", "s^-1"
            "m^0", "1"
            "m/m", "1"
        ] do
            let result = check $"let value: float<{annotation}> = 1.0<{literal}>\n"
            noErrors result

    "measure variable bindings survive substitution", fun () ->
        let variable = freshMeasureVar None
        let ty = measured (Dimension.ofVar variable)
        same ty (measured metre)
        same (applySubst ty) (measured metre)
        different ty (measured second)
        let root = freshMeasureVar None
        same (measured (product(Dimension.ofVar root, Dimension.ofVar root))) (measured (product(metre, metre)))
        same (measured (Dimension.ofVar root)) (measured metre)

    "measure generalization and instantiation", fun () ->
        let variable = freshMeasureVar None
        let body = NativeType.TFun(measured (Dimension.ofVar variable), measured (Dimension.ofVar variable))
        match generalizeType Set.empty body with
        | NativeType.TForall([parameter], generalized) ->
            same (instantiate [parameter] [NativeType.TMeasure metre] generalized)
                (NativeType.TFun(measured metre, measured metre))
            same (instantiate [parameter] [NativeType.TMeasure second] generalized)
                (NativeType.TFun(measured second, measured second))
        | _ -> failwith "Measure parameter was not generalized"

    "arena intrinsic lifetime instantiates independently", fun () ->
        match resolveModuleIntrinsic IntrinsicModule.Arena "fromPointer" dummyRange with
        | Resolved(_, NativeType.TForall([lifetime], body)) ->
            let arena measure = NativeType.TApp(Types.arenaTyCon, [NativeType.TMeasure measure])
            let result measure = NativeType.TFun(Types.nintType, NativeType.TFun(Types.intType, arena measure))
            same (instantiate [lifetime] [NativeType.TMeasure metre] body) (result metre)
            same (instantiate [lifetime] [NativeType.TMeasure second] body) (result second)
            different (arena metre) (arena second)
        | _ -> failwith "Arena lifetime is not a quantified measure"

    "invalid dimensional syntax is diagnosed", fun () ->
        for body in [
            "let value: float<missing> = 1.0\n"
            "let value: float<int> = 1.0\n"
            "let value: float<m^(1/2)> = 1.0\n"
            "[<Measure>] type recursiveMeasure = recursiveMeasure^2\n"
        ] do
            let result = check body
            if not (result.Diagnostics |> List.exists (fun d -> d.Severity = NativeDiagnosticSeverity.Error)) then
                failwithf "Invalid dimensional syntax silently accepted: %s" body

    "core literals and functions", fun () ->
        let result = check "let answer = 42\nlet greeting = \"hello\"\nlet keep (x: int) = x\nlet number = keep answer\n"
        noErrors result
        same Types.intType (bindingType "number" result)
        same Types.stringType (bindingType "greeting" result)

    "core record and tuple annotations", fun () ->
        let result = check "type Point = { x: int; y: int }\nlet point: Point = { x = 1; y = 2 }\nlet pair: int * string = (1, \"hello\")\n"
        noErrors result
        same (NativeType.TTuple([Types.intType; Types.stringType], false)) (bindingType "pair" result)

    "scoped measure parameters generalize at each use", fun () ->
        let result = check "let keep (x: float<'u>) : float<'u> = x\nlet distance = keep 1.0<m>\nlet duration = keep 1.0<s>\n"
        noErrors result
        same (measured metre) (bindingType "distance" result)
        same (measured second) (bindingType "duration" result)

    "repeated measure parameters share identity", fun () ->
        let result = check "let first (x: float<'u>) (y: float<'u>) = x\nlet bad = first 1.0<m> 1.0<s>\n"
        if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8040")) then
            failwith "Repeated named measure parameter admitted different dimensions"

    "product and quotient infer their dimensions", fun () ->
        let result = check "let area = 2.0<m> * 3.0<m>\nlet speed = 6.0<m> / 2.0<s>\nlet scalar = 6.0<m> / 2.0<m>\n"
        noErrors result
        same (measured (product(metre, metre))) (bindingType "area" result)
        same (measured (product(metre, Dimension.inv second))) (bindingType "speed" result)
        same Types.floatType (bindingType "scalar" result)

    "inferred dimensional functions instantiate independently", fun () ->
        let result = check "let square x = x * x\nlet area = square 2.0<m>\nlet timeSquared = square 3.0<s>\nlet integerArea = square 4<m>\n"
        noErrors result
        same (measured (product(metre, metre))) (bindingType "area" result)
        same (measured (product(second, second))) (bindingType "timeSquared" result)
        same (measuredInt (product(metre, metre))) (bindingType "integerArea" result)

    "dimensional square root and atan2", fun () ->
        let result = check "let length = Math.sqrt 4.0<m^2>\nlet angle = Math.atan2 1.0<m> 2.0<m>\n"
        noErrors result
        same (measured metre) (bindingType "length" result)
        same Types.floatType (bindingType "angle" result)

    "measure equation uses integer group solving", fun () ->
        let u, v = freshMeasureVar None, freshMeasureVar None
        let left = product(power (Dimension.ofVar u) 2I, power (Dimension.ofVar v) 3I)
        same (measured left) (measured metre)
        if resolveDim (product(left, Dimension.inv metre)) <> Dimension.one then
            failwith "Solver did not establish the measure equation"

    "integer group equations admit exactly integral solutions", fun () ->
        for a in [-5I .. 5I] do
            for b in [-5I .. 5I] do
                for c in [-3I .. 3I] do
                    let u, v = freshMeasureVar None, freshMeasureVar None
                    let left = product(power (Dimension.ofVar u) a, power (Dimension.ofVar v) b)
                    let right = power metre c
                    let divisor = System.Numerics.BigInteger.GreatestCommonDivisor(a, b)
                    let solvable = if divisor = 0I then c = 0I else c % divisor = 0I
                    match tryUnify (measured left) (measured right) dummyRange with
                    | Result.Ok () when solvable ->
                        if resolveDim (product(left, Dimension.inv right)) <> Dimension.one then
                            failwithf "Solution does not establish %A*u + %A*v = %A*m" a b c
                    | Result.Error(MeasureMismatch _ | NoIntegerSolution _) when not solvable -> ()
                    | result -> failwithf "Wrong feasibility for %A*u + %A*v = %A*m: %A" a b c result

    "incompatible dimensional arithmetic is diagnosed", fun () ->
        for expression, expectedCode in [
            "1.0<m> + 2.0<s>", "CCS8040"
            "Math.sqrt 2.0<m>", "CCS8041"
            "Math.atan2 1.0<m> 2.0<s>", "CCS8040"
            "Math.sin 1.0<m>", "CCS8040"
        ] do
            let result = check $"let bad = {expression}\n"
            if not (result.Diagnostics |> List.exists (fun d -> d.Code = expectedCode && d.Severity = NativeDiagnosticSeverity.Error)) then
                failwithf "Expected %s for incompatible arithmetic: %s; got %A" expectedCode expression result.Diagnostics
        for expression in ["1<m> * 2.0<s>"; "\"length\" * 2.0<m>"] do
            let result = check $"let bad = {expression}\n"
            if not (result.Diagnostics |> List.exists (fun d -> d.Severity = NativeDiagnosticSeverity.Error)) then
                failwithf "Invalid numeric kind silently accepted: %s" expression

    "nested generalization retains captured dimensions", fun () ->
        let result = check "let scaled (x: float<'u>) =\n    let multiply y = x * y\n    (multiply 2.0<m>, multiply 3.0<s>)\nlet pair = scaled 4.0<m>\n"
        noErrors result
        same (NativeType.TTuple([measured (product(metre, metre)); measured (product(metre, second))], false)) (bindingType "pair" result)
        let invalid = check "let outer (x: float<'u>) =\n    let same (y: float<'u>) = x + y\n    same 1.0<s>\nlet bad = outer 1.0<m>\n"
        if not (invalid.Diagnostics |> List.exists (fun d -> d.Code = "CCS8040")) then
            failwith "Captured measure was generalized independently"

    "mutable measured values remain monomorphic", fun () ->
        let result = check "let mutable value = 0.0<_>\nvalue <- 1.0<m>\nlet bad: float<s> = value\n"
        if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8040")) then
            failwith "Mutable value was generalized"

    "explicit measure applications use declared parameter order", fun () ->
        let result = check "let pair<[<Measure>] 'v, [<Measure>] 'u> (x: float<'u>) (y: float<'v>) = (x, y)\nlet value = pair<s, m> 1.0<m> 2.0<s>\n"
        noErrors result
        same (NativeType.TTuple([measured metre; measured second], false)) (bindingType "value" result)
        let invalid = check "let pair<[<Measure>] 'v, [<Measure>] 'u> (x: float<'u>) (y: float<'v>) = (x, y)\nlet bad = pair<s, m> 1.0<s> 2.0<m>\n"
        if not (invalid.Diagnostics |> List.exists (fun d -> d.Code = "CCS8040")) then
            failwith "Explicit measure arguments were ignored"

    "generic measured aliases expand by kind", fun () ->
        let result = check "type Scalar<[<Measure>] 'u> = float<'u>\ntype Ratio<[<Measure>] 'v, [<Measure>] 'u> = float<'u/'v>\nlet distance: Scalar<m> = 1.0<m>\nlet duration: Scalar<s> = 2.0<s>\nlet speed: Ratio<s, m> = 3.0<m/s>\n"
        noErrors result
        same (measured metre) (bindingType "distance" result)
        same (measured second) (bindingType "duration" result)
        same (measured (product(metre, Dimension.inv second))) (bindingType "speed" result)

    "generic record fields instantiate dimensions", fun () ->
        let result = check "type Quantity<[<Measure>] 'u> = { Value: float<'u> }\nlet distance: Quantity<m> = { Value = 1.0<m> }\nlet duration: Quantity<s> = { Value = 2.0<s> }\nlet value = distance.Value\n"
        noErrors result
        same (measured metre) (bindingType "value" result)

    "record instance facts follow declaration order without binding shared parameters", fun () ->
        let result = check """type Pending<'unused, 'a, 'b> = { Second: 'b; Desired: 'a; Committed: 'a option; Dirty: bool }
let first: Pending<string, int, bool> = { Second = false; Desired = 1000; Committed = Some 1000; Dirty = true }
let second: Pending<int, bool, int> = { Second = 7; Desired = false; Committed = None; Dirty = false }
"""
        noErrors result
        let first = bindingType "first" result
        let second = bindingType "second" result
        let fields ty = RecordInstances.tryFields ty result.Graph |> Option.get |> Map.ofList
        for ty, desired, other in [first, Types.intType, Types.boolType; second, Types.boolType, Types.intType; first, Types.intType, Types.boolType] do
            let instance = fields ty
            same desired instance["Desired"]
            same other instance["Second"]
            match instance["Committed"] with
            | NativeType.TApp (_, [payload]) -> same desired payload
            | ty -> failwithf "Lost optional record field type: %A" ty
        let declaration = result.Graph.Nodes |> Map.values |> Seq.find (fun node ->
            match node.Kind with SemanticKind.TypeDef ("Pending", _, _) -> true | _ -> false)
        match declaration.Type with
        | NativeType.TApp (_, parameters) ->
            for parameter in parameters do
                match parameter with
                | NativeType.TVar { Parent = TypeParamState.Unbound } -> ()
                | other -> failwithf "Instance lookup bound a shared declaration parameter: %A" other
        | _ -> failwith "Record declaration lost its parameter list"
        if RecordInstances.layoutKey first = RecordInstances.layoutKey second then
            failwith "Different record instances share a layout key"

    "record instance facts preserve measure and module identity", fun () ->
        let result = check "type Quantity<[<Measure>] 'u> = { Value: int<'u> }\nlet distance: Quantity<m> = { Value = 1000<m> }\nlet duration: Quantity<s> = { Value = 2<s> }\n"
        noErrors result
        let distance = bindingType "distance" result
        let duration = bindingType "duration" result
        let field ty = RecordInstances.tryFields ty result.Graph |> Option.get |> List.head |> snd
        same (measuredInt metre) (field distance)
        same (measuredInt second) (field duration)
        same (measuredInt metre) (field distance)
        if RecordInstances.layoutKey distance = RecordInstances.layoutKey duration then
            failwith "Different dimensional instances share a semantic layout identity"
        match distance with
        | NativeType.TApp (constructor, arguments) ->
            let otherModule = NativeType.TApp ({ constructor with Module = ["Other"] }, arguments)
            if RecordInstances.layoutKey distance = RecordInstances.layoutKey otherModule then
                failwith "Record layout identity lost the constructor's module"
            if RecordInstances.tryFields otherModule result.Graph |> Option.isSome then
                failwith "Record field lookup confused declarations from different modules"
        | _ -> failwith "Expected a record application"

    "generic record placement reads concrete fields and conservative numeric ranges", fun () ->
        let result = check "type Holder<'a> = { Value: 'a; Tail: bool }\nlet number: Holder<int> = { Value = 1000; Tail = true }\nlet flag: Holder<bool> = { Value = false; Tail = true }\n[<EntryPoint>]\nlet main _ = if number.Value = 1000 && number.Tail && not flag.Value && flag.Tail then 0 else 1\n"
        noErrors result
        let representation bits maximum : NumericRepresentation = {
            Name = "unsigned" + string bits; Capability = "native"; Family = "uint"; Bits = bits
            MinMagnitude = "0"; MaxMagnitude = maximum; Boundary = "wrap" }
        let offered = [representation 8 "255"; representation 16 "65535"; representation 64 "18446744073709551615"]
        let context: PlatformContext = {
            PlatformLoading = None
            PlatformId = "record-instance-test"; Dimensions = Map.ofList ["Pointer", 64; "Register", 64]
            Representations = offered |> List.map (fun r -> r.Name, r) |> Map.ofList
            EndpointReturns = Map.empty; PlatformLibraryPath = None; PlatformDescription = None
            PlatformArchitecture = None; PlatformOS = None; PlatformSourcePaths = Set.empty
            Predicates = Map.empty; FreestandingStartup = None; SubstrateKind = None; RuntimeModel = None
            AvailableMemorySpaces = []; DefaultMemorySpace = None; ClockFrequencyMhz = None; NsPerWeightUnit = None; ProjectMemoryPolicy = None }
        let graph = { result.Graph with Platform = Some context }
        let graph, _ = Clef.Compiler.PSGSaturation.SemanticGraph.RangeAnalysis.run (Some context) graph
        let graph = Placement.settle (Some context) graph
        let layout name = graph.Layouts.Value[RecordInstances.layoutKey (bindingType name result)]
        match layout "number", layout "flag" with
        | SettledLayout.Record ([number; numberTail], Some numberSize, _), SettledLayout.Record ([flag; flagTail], Some flagSize, _) ->
            match number.Slot with
            | SettledSlot.Integer (16, _) -> ()
            | other -> failwithf "Generic integer field lost its 1000 range: %A" other
            if flag.Slot <> SettledSlot.Bool || numberTail.Offset <> Some 2 || flagTail.Offset <> Some 1 || numberSize <> 4 || flagSize <> 2 then
                failwithf "Record instances did not retain their own settled fields: %A / %A" (layout "number") (layout "flag")
        | other -> failwithf "Generic record instance remained unplaced: %A" other

    "shared record labels preserve measure parameter kinds", fun () ->
        let declarations = "type Earlier<[<Measure>] 'u> = { Value: float<'u> }\ntype Later<[<Measure>] 'u> = { Value: float<'u> }\n"
        // The source selects the nominal owner; the measure arguments remain
        // inferred. Identical complete owners cannot be selected by order.
        let result = check (declarations + "let distance = { Earlier.Value = 1.0<m> }\nlet duration = { Later.Value = 2.0<s> }\nlet length = distance.Value\nlet time = duration.Value\n")
        noErrors result
        same (measured metre) (bindingType "length" result)
        same (measured second) (bindingType "time" result)
        for name, expected in ["distance", "Earlier"; "duration", "Later"] do
            match bindingType name result with
            | NativeType.TApp(owner, [NativeType.TMeasure _]) when owner.Name = expected -> ()
            | other -> failwithf "Lost nominal owner or measure-kind argument: %A" other
        let ambiguous = check (declarations + "let value = { Value = 1.0<m> }\n")
        if not (ambiguous.Diagnostics |> List.exists (fun diagnostic -> diagnostic.Code = "CCS8704" && diagnostic.Severity = NativeDiagnosticSeverity.Error)) then
            failwith "Ambiguous complete record owners were selected by declaration order"

    "record updates preserve dimensions", fun () ->
        let valid = check "type Quantity<[<Measure>] 'u> = { mutable Value: float<'u> }\nlet distance: Quantity<m> = { Value = 1.0<m> }\ndistance.Value <- 2.0<m>\nlet copy = { distance with Value = 3.0<m> }\nlet value = copy.Value\n"
        noErrors valid
        same (measured metre) (bindingType "value" valid)
        for update in ["{ distance with Value = 2.0<s> }"; "distance.Value <- 2.0<s>"] do
            let result = check $"type Quantity<[<Measure>] 'u> = {{ mutable Value: float<'u> }}\nlet distance: Quantity<m> = {{ Value = 1.0<m> }}\nlet bad = {update}\n"
            if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8040")) then
                failwith "Record update discarded the field dimension"

    "dimensional compatibility probes preserve inference state", fun () ->
        if not (canUnify (measured (product(metre, second))) (measured (product(second, metre)))) then
            failwith "Compatibility probe ignored measure equality"
        if not (canUnify Types.floatType (measured Dimension.one)) then failwith "Dimensionless aliases differ"
        let parameter = freshMeasureVar None
        let quantity = measured (Dimension.ofVar parameter)
        if not (canUnify quantity (measured metre)) then failwith "Compatible variable rejected"
        if lookupMeasure parameter <> None then failwith "Compatibility probe bound the original parameter"
        let repeated = NativeType.TFun(quantity, quantity)
        if canUnify repeated (NativeType.TFun(measured metre, measured second)) then
            failwith "Compatibility probe ignored repeated variable identity"
        if lookupMeasure parameter <> None then failwith "Failed probe changed the original parameter"

    // Parser compatibility exercises an explicit recursive group; canonical Clef
    // discovers dependency groups from ordinary declarations (tracked separately).
    "legacy recursive-group AST generalizes dimensions after its group", fun () ->
        for definition in [
            "let rec keep n x = if n = 0 then x else keep (n - 1) x\n"
            "let rec keep n x = if n = 0 then x else again (n - 1) x\nand again n x = keep n x\n"
        ] do
            let result = check (definition + "let distance = keep 1 1.0<m>\nlet duration = keep 2 2.0<s>\n")
            noErrors result
            same (measured metre) (bindingType "distance" result)
            same (measured second) (bindingType "duration" result)
        let local = check "let outer () =\n    let rec keep n x = if n = 0 then x else keep (n - 1) x\n    (keep 1 1.0<m>, keep 2 2.0<s>)\nlet pair = outer ()\n"
        noErrors local
        same (NativeType.TTuple([measured metre; measured second], false)) (bindingType "pair" local)

    "union case patterns instantiate dimensions", fun () ->
        let result = check "type Quantity<[<Measure>] 'u> = Quantity of float<'u>\nlet distance = Quantity 1.0<m>\nlet duration = Quantity 2.0<s>\nlet unwrap quantity = match quantity with Quantity value -> value\nlet length = unwrap distance\nlet time = unwrap duration\n"
        noErrors result
        same (measured metre) (bindingType "length" result)
        same (measured second) (bindingType "time" result)

    "mutable option assignments retain payload types", fun () ->
        // BAREWire's layout validator clears an optional endpoint on failure.
        // None still needs the cell's payload type before union layout settles.
        for value, expected in [ "1", Types.intType; "1.0<m>", measured metre ] do
            let result = check (sprintf "let mutable endpoint = Some %s\nendpoint <- None\n" value)
            noErrors result
            let mutable options = 0
            for node in result.Graph.Nodes.Values do
                match node.Type with
                | NativeType.TApp(tycon, [payload]) when tycon.Name = "option" ->
                    options <- options + 1
                    if hasUnboundVars payload || not (List.isEmpty (freeMeasureVars payload)) then
                        failwithf "Unresolved option payload reached the graph: %A" node.Kind
                    same expected payload
                | _ -> ()
            if options = 0 then failwith "The option assignment was not checked"

    "lambda metadata carries resolved dimensions", fun () ->
        let result = check "let advance x = x + 1.0<m>\n"
        noErrors result
        let parameterType = result.Graph.Nodes.Values |> Seq.pick (fun node ->
            match node.Kind with
            | SemanticKind.Lambda([("x", ty, _)], _, _, _, _) -> Some ty
            | _ -> None)
        match parameterType with
        | NativeType.TNum(_, measure) ->
            if measure <> metre then failwith "Lambda metadata retained an unresolved or incorrect dimension"
        | ty -> failwithf "Unresolved lambda metadata crossed the checker boundary: %s" (formatType ty)

    "selected match payload and source binding carry resolved dimensions", fun () ->
        let result = check "type Quantity<[<Measure>] 'u> = Quantity of float<'u>\nlet length = match Quantity 1.0<m> with Quantity value -> value\n[<EntryPoint>]\nlet main _ =\n    ignore length\n    0\n"
        noErrors result
        let binding, payloadType = result.Graph.Nodes.Values |> Seq.pick (fun node ->
            match node.Kind, node.Children with
            | SemanticKind.Binding("value", false, _, _), [payload] ->
                match result.Graph.Nodes[payload].Kind with
                | SemanticKind.DUEliminate(_, _, "Quantity", ty) -> Some(node, ty)
                | _ -> None
            | _ -> None)
        same binding.Type payloadType
        if not (result.Graph.Nodes.Values |> Seq.exists (fun node ->
            match node.Kind with SemanticKind.VarRef("value", Some definition) -> definition = binding.Id | _ -> false)) then
            failwith "Selected match lost the original pattern variable definition"
        match payloadType with
        | NativeType.TNum(_, measure) ->
            if measure <> metre then failwith "Pattern metadata retained an unresolved measure variable"
        | _ -> failwith "Pattern payload type lost its dimension"

    "invalid generic dimensions produce diagnostics without crashing", fun () ->
        for body in [
            "type Scalar<[<Measure>] 'u> = float<'u>\nlet keep (x: Scalar<missing>) = x\n"
            "type Quantity<[<Measure>] 'u> = { Value: float<'u> }\nlet keep (x: Quantity<m, s>) = x.Value\n"
            "let keep (x: float<m, s>) = x\n"
            "let keep (x: missing<m>) = x\n"
            "let keep (x: m) = x\n"
        ] do
            let result = check body
            if not (result.Diagnostics |> List.exists (fun d -> d.Severity = NativeDiagnosticSeverity.Error && d.Range.File = "dimensions.clef")) then
                failwithf "Invalid type accepted without a located diagnostic: %s" body

    "numeric type equality constraints enforce dimensions", fun () ->
        match solveConstraint (Constraint.Equals(measured metre, measured second, dummyRange)) with
        | Failed [MeasureMismatch _] -> ()
        | _ -> failwith "Measure constraint silently ignored"
        match solveConstraint (Constraint.Equals(Types.stringType, measured metre, dummyRange)) with
        | Failed [TypeMismatch _] -> ()
        | _ -> failwith "Measure constraint accepted a nonnumeric type"

    "source numeric names do not select representations", fun () ->
        for name in ["int8"; "int16"; "int32"; "int64"; "uint8"; "uint16"; "uint32"; "uint64"; "byte"; "sbyte"; "uint"; "nativeint"; "unativeint"; "float32"; "single"; "double"; "float64"; "Posit8"; "Posit16"; "Posit32"; "Posit64"] do
            let result = check $"let keep (x: {name}) = x\n"
            if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8706" && d.Severity = NativeDiagnosticSeverity.Error && d.Range.File = "dimensions.clef")) then
                failwithf "Width-named source type was not diagnosed: %s" name
            let measured = check $"let keep (x: {name}<m>) = x\n"
            if not (measured.Diagnostics |> List.exists (fun d -> d.Code = "CCS8706" && d.Severity = NativeDiagnosticSeverity.Error)) then
                failwithf "Measured width-named source type was not diagnosed: %s" name

    "removed integer width conversions retain their located refusal", fun () ->
        for name in ["int8"; "int16"; "int32"; "int64"; "uint8"; "uint16"; "uint32"; "uint64"; "byte"; "sbyte"] do
            if Types.tryNumericTyConOfName name |> Option.isSome then
                failwithf "Physical carrier %s leaked into source type spelling admission" name
            if Types.tryConversionOfName name |> Option.isSome then
                failwithf "Physical carrier %s leaked into source conversion admission" name
            let result = check $"let value = {name} 1\n"
            let refusals = result.Diagnostics |> List.filter (fun diagnostic ->
                diagnostic.Code = "CCS8706" && diagnostic.Severity = NativeDiagnosticSeverity.Error)
            match refusals with
            | [refusal] when refusal.Range.File = "dimensions.clef" &&
                             refusal.Range.Start.Line = refusal.Range.End.Line &&
                             refusal.Range.End.Column > refusal.Range.Start.Column -> ()
            | _ -> failwithf "Removed conversion %s lost its unique located refusal: %A" name result.Diagnostics

    "width-bearing literal suffixes are diagnosed", fun () ->
        for literal in ["1L"; "1u"; "1uy"; "1s"; "1n"; "1.0f"; "1L<m>"; "1.0f<m>"] do
            let result = check $"let value = {literal}\n"
            let reason = "Numeric literal suffixes cannot select a width or representation in Clef; use an unsuffixed int or float literal."
            if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8018" && d.Severity = NativeDiagnosticSeverity.Error && d.Range.File = "dimensions.clef" && d.Message = reason)) then
                failwithf "Width-bearing suffix lost its exact refusal: %s %A" literal result.Diagnostics

    "numeric kind mismatch has its specified diagnostic", fun () ->
        let result = check "let value: float<m> = 1<m>\n"
        if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8003")) then
            failwith "Numeric kind mismatch did not produce CCS8003"

    "rounding and integer to real arithmetic preserve dimensions", fun () ->
        for operation in ["floor"; "ceiling"; "round"; "truncate"] do
            let result = check $"let value = Math.{operation} 2.5<m>\n"
            noErrors result
            same (measuredInt metre) (bindingType "value" result)
        let result = check "let value = float 2<m>\nlet minimum = Math.min 1.0<m> 2.0<m>\n"
        noErrors result
        same (measured metre) (bindingType "value" result)
        same (measured metre) (bindingType "minimum" result)

    "conversion names cannot discard dimensional identity", fun () ->
        for expression in ["int 1.5<m>"; "int64 1<m>"; "float32 1.0<m>"; "byte 1<m>"; "float true"] do
            let result = check $"let value = {expression}\n"
            if not (result.Diagnostics |> List.exists (fun d -> d.Severity = NativeDiagnosticSeverity.Error)) then
                failwithf "Conversion discarded dimensions: %s" expression

    "explicit type application requires established parameters", fun () ->
        let result = check "let apply f = f<float<m>> 1.0<m>\n"
        if not (result.Diagnostics |> List.exists (fun d -> d.Severity = NativeDiagnosticSeverity.Error)) then
            failwith "Explicit application silently fabricated a generic signature"

    "constant patterns enforce dimensions", fun () ->
        let result = check "let bad = match 1.0<m> with 2.0<s> -> true | _ -> false\n"
        if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8040")) then
            failwith "Constant pattern ignored its measure"

    "qualified measured types retain their argument kinds", fun () ->
        let result = check "module Quantities =\n    type Scalar<[<Measure>] 'u> = float<'u>\n    type Quantity<[<Measure>] 'u> = { Value: float<'u> }\nlet distance: Quantities.Scalar<m> = 1.0<m>\nlet duration: Quantities.Quantity<s> = { Value = 2.0<s> }\nlet time = duration.Value\n"
        noErrors result
        same (measured metre) (bindingType "distance" result)
        same (measured second) (bindingType "time" result)

    "sharing immutable records permits independent dimensions", fun () ->
        let result = check "type Holder<'a> = { Value: 'a option }\nlet empty = { Value = None }\nlet distance: Holder<float<m>> = empty\nlet duration: Holder<float<s>> = empty\nlet length = distance.Value\nlet time = duration.Value\n"
        noErrors result
        same (NativeType.TApp(Types.optionTyCon, [measured metre])) (bindingType "length" result)
        same (NativeType.TApp(Types.optionTyCon, [measured second])) (bindingType "time" result)

    "sharing phantom record measures permits independent dimensions", fun () ->
        let result = check "type Phantom<[<Measure>] 'u> = { Value: int }\nlet phantom = { Value = 1 }\nlet distance: Phantom<m> = phantom\nlet duration: Phantom<s> = phantom\n"
        noErrors result
        for name, expected in ["distance", metre; "duration", second] do
            match bindingType name result with
            | NativeType.TApp(_, [NativeType.TMeasure measure]) -> same (measured expected) (measured measure)
            | ty -> failwithf "Phantom measure lost from %s: %s" name (formatType ty)

    "sharing lazy immutable results permits independent dimensions", fun () ->
        let result = check "let delayed = lazy None\nlet distance: float<m> option = Lazy.force delayed\nlet duration: float<s> option = Lazy.force delayed\n"
        noErrors result
        same (NativeType.TApp(Types.optionTyCon, [measured metre])) (bindingType "distance" result)
        same (NativeType.TApp(Types.optionTyCon, [measured second])) (bindingType "duration" result)

    "sharing lazy immutable functions permits independent dimensions", fun () ->
        let result = check "let delayed = lazy (fun x -> x)\nlet distance = (Lazy.force delayed) 1.0<m>\nlet duration = (Lazy.force delayed) 2.0<s>\n"
        noErrors result
        same (measured metre) (bindingType "distance" result)
        same (measured second) (bindingType "duration" result)

    "sharing immutable union and list constructions permits independent dimensions", fun () ->
        for expression, annotation in ["Some None", "option option"; "[None]", "option list"; "lazy (Some None)", "option option Lazy"] do
            let result = check $"let empty = {expression}\nlet distance: float<m> {annotation} = empty\nlet duration: float<s> {annotation} = empty\n"
            noErrors result

    "sharing mutable record contents retains one dimensional identity", fun () ->
        let sources = [
            "type Cell<'a> = { mutable Value: 'a option }\nlet shared = { Value = None }\nshared.Value <- Some 1.0<m>\nshared.Value <- Some 2.0<s>\n"
            "type Cell<'a> = { mutable Value: 'a option }\ntype Holder<'a> = { Inner: Cell<'a> }\nlet shared = { Inner = { Value = None } }\nshared.Inner.Value <- Some 1.0<m>\nshared.Inner.Value <- Some 2.0<s>\n"
            "type Cell<'a> = { mutable Value: 'a option }\nlet shared = { Value = None }\nlet alias = shared\nalias.Value <- Some 1.0<m>\nshared.Value <- Some 2.0<s>\n"
            "type Cell<'a> = { mutable Value: 'a option }\nlet shared = { Value = None }\nlet set x = shared.Value <- Some x\nset 1.0<m>\nset 2.0<s>\n"
            "let mutable shared = None\nlet alias = shared\nlet distance: float<m> option = alias\nlet duration: float<s> option = shared\n"
            "type Cell<'a> = { mutable Value: 'a option }\ntype Holder<'a> = { Inner: Cell<'a>; Flag: bool }\nlet original = { Inner = { Value = None }; Flag = false }\nlet copied = { original with Flag = true }\ncopied.Inner.Value <- Some 1.0<m>\noriginal.Inner.Value <- Some 2.0<s>\n"
            "type Cell<'a> = { mutable Value: 'a option }\nlet wrapped = Some { Value = None }\nlet distance: Cell<float<m>> option = wrapped\nlet duration: Cell<float<s>> option = wrapped\n"
        ]
        for source in sources do
            let result = check source
            if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8040" && d.Range.File = "dimensions.clef")) then
                failwithf "Shared mutable storage acquired independent dimensions: %A" result.Diagnostics

    "sharing memoized mutable results retains one dimensional identity", fun () ->
        let sources = [
            "type Cell<'a> = { mutable Value: 'a option }\nlet delayed = lazy { Value = None }\nlet shared = Lazy.force delayed\nshared.Value <- Some 1.0<m>\nshared.Value <- Some 2.0<s>\n"
            "let delayed = lazy (let mutable state = None in fun x -> state <- Some x)\nlet set = Lazy.force delayed\nset 1.0<m>\nset 2.0<s>\n"
            "let mutable state = None\nlet delayed = lazy (fun x -> state <- Some x)\nlet set = Lazy.force delayed\nset 1.0<m>\nset 2.0<s>\n"
            "let make () =\n    let mutable state = None\n    fun x -> state <- Some x\nlet set = make ()\nset 1.0<m>\nset 2.0<s>\n"
        ]
        for source in sources do
            let result = check source
            if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8040" && d.Range.File = "dimensions.clef")) then
                failwithf "Memoization or closure construction changed shared storage identity: %A" result.Diagnostics

    "sharing inline results retains allocated mutable identity", fun () ->
        let sources = [
            "type Cell<'a> = { mutable Value: 'a option }\nlet inline identity x = x\nlet shared = identity { Value = None }\nlet distance: Cell<float<m>> = shared\nlet duration: Cell<float<s>> = shared\n"
            "type Cell<'a> = { mutable Value: 'a option }\ntype Holder<'a> = { Inner: Cell<'a> }\nlet inline identity x = x\nlet shared = { Inner = identity { Value = None } }\nlet distance: Holder<float<m>> = shared\nlet duration: Holder<float<s>> = shared\n"
            "let inline make () =\n    let mutable state = None\n    fun x -> state <- Some x\nlet shared = make ()\nlet distance: float<m> -> unit = shared\nlet duration: float<s> -> unit = shared\n"
        ]
        for source in sources do
            let result = check source
            if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8040" && d.Range.File = "dimensions.clef")) then
                failwithf "Inline expansion hid fresh shared storage: %A" result.Diagnostics

    "sharing intrinsic aliases permits independent dimensions", fun () ->
        let result = check "let convert = float\nlet distance = convert 1<m>\nlet duration = convert 2<s>\n"
        noErrors result
        same (measured metre) (bindingType "distance" result)
        same (measured second) (bindingType "duration" result)

    "collection literals retain element dimensions and collection kind", fun () ->
        for expression, expected, isArray, count in [
            "[1.0<m>; 2.0<m>]", NativeType.TList(measured metre), false, 2
            "[|1.0<m>; 2.0<m>|]", NativeType.TApp(Types.arrayTyCon, [measured metre]), true, 2
            "[(1.0<m>; 2.0<m>)]", NativeType.TList(measured metre), false, 1
        ] do
            let result = check $"let values = {expression}\n"
            noErrors result
            same expected (bindingType "values" result)
            let children = result.Graph.Nodes.Values |> Seq.pick (fun node ->
                match node.Kind with
                | SemanticKind.ListExpr items when not isArray -> Some items
                | SemanticKind.ArrayExpr items when isArray -> Some items
                | _ -> None)
            if children.Length <> count then failwithf "Collection element boundaries changed: %A" children

    "collection literals diagnose mixed dimensions", fun () ->
        for expression in ["[1.0<m>; 2.0<s>]"; "[|1.0<m>; 2.0<s>|]"] do
            let result = check $"let invalid = {expression}\n"
            if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8040" && d.Range.File = "dimensions.clef")) then
                failwithf "Collection silently discarded its element dimensions: %A" result.Diagnostics

    "computed collections diagnose unsupported elaboration", fun () ->
        for expression in ["[for n in [1; 2] -> 1.0<m>]"; "[|for n in [1; 2] -> 1.0<m>|]"; "[if true then yield 1.0<m>]"] do
            let result = check $"let values = {expression}\n"
            if not (result.Diagnostics |> List.exists (fun d -> d.Code = "CCS8401" && d.Severity = NativeDiagnosticSeverity.Error && d.Range.File = "dimensions.clef")) then
                failwithf "Unsupported comprehension fabricated an element type: %A" result.Diagnostics

    "wide unsuffixed integer literals preserve exact values in the general integer kind", fun () ->
        for source, expected in ["2147483648", 2147483648I; "-2147483649", -2147483649I;
                                 "0x80000000", 2147483648I; "140737488351232", 140737488351232I;
                                 "-9223372036854775808", bigint System.Int64.MinValue;
                                 "9223372036854775807", bigint System.Int64.MaxValue;
                                 "9223372036854775808", 9223372036854775808I;
                                 "18446744073709551615", bigint System.UInt64.MaxValue;
                                 "0xFFFFFFFFFFFFFFFC", 18446744073709551612I] do
            let result = check $"let value = {source}\n"
            noErrors result
            same Types.intType (bindingType "value" result)
            let literals = result.Graph.Nodes.Values |> Seq.choose (fun node ->
                match node.Kind with
                | SemanticKind.Literal(NativeLiteral.Int(value, kind)) -> Some (applySubst node.Type, kind, false, bigint value)
                | SemanticKind.Literal(NativeLiteral.UInt(value, kind)) -> Some (applySubst node.Type, kind, true, bigint value)
                | _ -> None) |> Seq.toList
            let expectedLiteral = Types.intType, NTUKind.NTUint (NTUWidth.Resolved WidthDimension.Register), expected > bigint System.Int64.MaxValue, expected
            if literals <> [expectedLiteral] then failwithf "Integer %s lost its source type, storage kind or exact value: %A" source literals

    "integers beyond hosted literal storage are explicitly rejected", fun () ->
        for source in ["18446744073709551616"; "-9223372036854775809"] do
            let result = check $"let value = {source}\n"
            if not (result.Diagnostics |> List.exists (fun diagnostic ->
                diagnostic.Code = "CCS8401" && diagnostic.Severity = NativeDiagnosticSeverity.Error
                && diagnostic.Range.File = "dimensions.clef"
                && diagnostic.Message = "This integer literal exceeds the current hosted graph's exact literal storage; larger integer literals require compiler support.")) then
                failwithf "Oversized hosted literal %s was not rejected for exact storage: %A" source result.Diagnostics

    "large unsuffixed range endpoints parse without integer overflow", fun () ->
        match parseStringWithDefaults "module Ranges\nlet values = [140737488351232..140737488351234]\n" "ranges.clef" with
        | ParseSuccess _ -> ()
        | ParseError errors -> failwithf "Large range endpoints failed parsing: %A" errors
]
