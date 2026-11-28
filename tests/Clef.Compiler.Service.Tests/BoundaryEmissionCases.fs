namespace Clef.Compiler.Service.Tests

open Xunit
open Clef.Compiler.NativeService
open Clef.Compiler.NativeTypedTree.NativeTypes
open Clef.Compiler.PSGSaturation.SemanticGraph.Types
module BoundarySource = Clef.Compiler.PSGSaturation.SemanticGraph.BoundaryEmission
module BoundaryDeclarations = Clef.Compiler.PSGSaturation.SemanticGraph.PlatformResolution
module BoundaryWitness = Clef.Compiler.PSGSaturation.SemanticGraph.WitnessEmission

module private BoundaryEmissionFixture =
    let vocabulary = """module BoundaryFixture
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
"""

    let descriptor = """
let combineDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "combine"
    Parameters = [| { Name = "left"; Type = Integer (Signed, 32); PassBy = Value }; { Name = "right"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
"""

    let declaration = """
[<FidelityExtern("c", "combine")>]
let combine (left: int) (right: int) : int = NativeDefault.zeroed ()
"""

    let entry = """
[<EntryPoint>]
let main _ = combine 11 7
"""

    let booleanDeclaration = """
[<FidelityExtern("c", "toggle")>]
let toggle (value: bool) : bool = NativeDefault.zeroed ()
let toggleDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "toggle"; Parameters = [| { Name = "value"; Type = Bool; PassBy = Value } |]
    ReturnType = Bool; CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
"""

    let booleanEntry = """
[<EntryPoint>]
let main _ = if toggle true then 0 else 1
"""

    let platform : PlatformContext =
        let signed: NumericRepresentation =
            { Name = "int32"; Capability = "native"; Family = "int"; Bits = 32
              MinMagnitude = "-2147483648"; MaxMagnitude = "2147483647"; Boundary = "wrap" }
        let unsigned: NumericRepresentation =
            { Name = "uint32"; Capability = "native"; Family = "uint"; Bits = 32
              MinMagnitude = "0"; MaxMagnitude = "4294967295"; Boundary = "wrap" }
        { PlatformLoading = None; PlatformId = "boundary-emission-test"
          Dimensions = Map.ofList ["Pointer", 64; "Register", 32]
          Representations = Map.ofList [signed.Name, signed; unsigned.Name, unsigned]
          EndpointReturns = Map.empty; PlatformLibraryPath = None; PlatformDescription = None
          PlatformArchitecture = None; PlatformOS = None; PlatformSourcePaths = Set.empty
          Predicates = Map.empty; FreestandingStartup = None; SubstrateKind = None
          RuntimeModel = Some RuntimeModel.Libc; AvailableMemorySpaces = []; DefaultMemorySpace = None
          ClockFrequencyMhz = None; NsPerWeightUnit = None; ProjectMemoryPolicy = None }

    let authority (context: PlatformContext) =
        let widths = context.Dimensions |> Map.toList |> List.map (fun (name, bits) ->
            sprintf "{ Name = %A; Bits = %d }" name bits) |> String.concat "; "
        let representations = context.Representations.Values |> Seq.map (fun representation ->
            sprintf "{ Name = %A; Capability = %A; Family = %A; Bits = %d; MinMagnitude = %A; MaxMagnitude = %A; Boundary = %A }"
                representation.Name representation.Capability representation.Family representation.Bits
                representation.MinMagnitude representation.MaxMagnitude representation.Boundary) |> String.concat "; "
        let declarations = """module BoundaryAuthority
type WidthDeclaration = { Name: string; Bits: int }
type Representation = { Name: string; Capability: string; Family: string; Bits: int; MinMagnitude: string; MaxMagnitude: string; Boundary: string }
type TargetCore = { Runtime: string; Widths: WidthDeclaration array; Representations: Representation array }
type PlatformDescription = { Id: string; Core: TargetCore option }
"""
        declarations + sprintf "let description = { Id = %A; Core = Some { Runtime = \"libc\"; Widths = [| %s |]; Representations = [| %s |] } }\n"
                           context.PlatformId widths representations

    let checkWithAuthority transform context body =
        let parse source path =
            match parseStringWithDefaults source path with
            | ParseSuccess input -> input
            | ParseError errors -> failwithf "Expected parsed boundary source: %A" errors
        let input = parse (vocabulary + body) "boundary-emission.clef"
        match context with
        | None -> checkParsedInputsWithPlatform [input] None
        | Some context ->
            let authority = parse (transform (authority context)) "boundary-authority.clef"
            let selected =
                { context with PlatformDescription = Some "BoundaryAuthority.description"
                               PlatformSourcePaths = Set.singleton (System.IO.Path.GetFullPath "boundary-authority.clef") }
            checkParsedInputsWithPlatform [authority; input] (Some selected)

    let check context body = checkWithAuthority id context body

    let checkedGraph body =
        let result = check (Some platform) body
        DimensionalCases.noErrors result
        result.Graph

    let scalar () = checkedGraph (declaration + descriptor + entry)

    let project graph =
        match BoundarySource.project graph with
        | Ok projection -> projection
        | Error failures -> failwithf "Source boundary publication failed: %A" failures

    let rejected (graph: SemanticGraph) =
        match BoundarySource.project graph with
        | Ok projection -> failwithf "Invalid boundary was admitted: %A" projection
        | Error failures ->
            Assert.NotEmpty failures
            Assert.Contains(failures, fun failure -> failure.Occurrence.IsSome && not failure.Participants.IsEmpty)
            failures

    let binding name (graph: SemanticGraph) =
        graph.Nodes.Values
        |> Seq.filter (fun node ->
            match node.Kind with SemanticKind.Binding(actual, _, _, _) -> actual = name | _ -> false)
        |> Assert.Single

    // Two owned-nullable resource pairs with an fclose-shaped unary release. Each
    // pair has its own C symbols. releaseResult is the release binding's source
    // result type; releaseReturn is the ReturnType its FunctionDescriptor declares.
    let resourceSource (releaseResult: string) (releaseReturn: string) =
        let pair (suffix: string) =
            """
[<FidelityExtern("c", "stream_open_@SYMBOL@")>]
let openStream@SUFFIX@ (mode: int) : option<CHandle<unit>> = NativeDefault.zeroed ()
let openStream@SUFFIX@Descriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stream_open_@SYMBOL@"; Parameters = [| { Name = "mode"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let openStream@SUFFIX@ResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.closeStream@SUFFIX@"; Parameter = 0 })
    Hypothesis = { Identity = "fixture-stream-@SUFFIX@"; Version = "1"; Source = "explicit status release test premise" } } @>
[<FidelityExtern("c", "stream_close_@SYMBOL@")>]
let closeStream@SUFFIX@ (handle: CHandle<unit>) : @RESULT@ = NativeDefault.zeroed ()
let closeStream@SUFFIX@Descriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stream_close_@SYMBOL@"; Parameters = [| { Name = "handle"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = @RETURN@; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
"""
                .Replace("@SYMBOL@", suffix.ToLowerInvariant()).Replace("@SUFFIX@", suffix)
                .Replace("@RESULT@", releaseResult).Replace("@RETURN@", releaseReturn)
        vocabulary + """
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ResourceRelease = { Binding: string; Parameter: int }
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = { Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }
"""
        + pair "First" + pair "Second"

    /// One complete project check of the resource declarations and a main module.
    /// The scratch project directory is deleted after the check returns.
    let resourceApplication (source: string) (main: string) =
        let root =
            System.IO.Path.GetFullPath(System.IO.Path.Combine(__SOURCE_DIRECTORY__, "../../artifacts/scratch/boundary-emission-resource-tests", System.Guid.NewGuid().ToString("N")))
        System.IO.Directory.CreateDirectory root |> ignore
        let write (name: string) (text: string) = System.IO.File.WriteAllText(System.IO.Path.Combine(root, name), text)
        write "authority.clef" (SourcePlatformFixture.authority.Replace("Runtime = \"freestanding\"", "Runtime = \"libc\""))
        write "resource.clef" source
        write "main.clef" ("module StatusReleaseMain\n" + main)
        write "resource.fidproj" """
[package]
name="StatusReleaseBoundary"
version="0.1.0"
[compilation]
target="cpu"
memory_model="stack_only"
[build]
output_kind="console"
sources=["authority.clef","resource.clef","main.clef"]
[platform]
description="WriteAuthority.description"
runtime_model="libc"
os="linux"
arch="x86_64"
[link]
libraries=["c"]
"""
        try
            Clef.Compiler.Project.ProjectChecker.checkProject (System.IO.Path.Combine(root, "resource.fidproj"))
            |> Result.defaultWith (fun error -> failwithf "%A" error)
        finally
            System.IO.Directory.Delete(root, true)

    /// An entry point whose body is one acquisition match with the given Some arm.
    let statusMain (someArm: string) =
        "[<EntryPoint>]\nlet main _ =\n    match BoundaryFixture.openStreamFirst 8 with\n" + someArm + "    | None -> 1\n"

    /// The Void release, and four uses of a signed 32-bit status release: the status
    /// as the activation result, discarded, bound to a name, and compared by a caller.
    let releaseApplication (shape: string) =
        let status = shape <> "void"
        let source =
            if status then resourceSource "int" "Integer (Signed, 32)"
            else resourceSource "unit" "Void"
        let main =
            match shape with
            | "void" -> statusMain "    | Some handle -> BoundaryFixture.closeStreamFirst handle; 0\n"
            | "status-result" -> statusMain "    | Some handle -> BoundaryFixture.closeStreamFirst handle\n"
            | "status-discarded" -> statusMain "    | Some handle -> BoundaryFixture.closeStreamFirst handle; 0\n"
            | "status-bound" ->
                statusMain "    | Some handle ->\n        let status = BoundaryFixture.closeStreamFirst handle\n        status\n"
            | "status-caller" ->
                // The status is the resource activation's result. The caller's
                // comparison is outside the cleanup evaluation census.
                "let closeStatus () : int =\n    match BoundaryFixture.openStreamFirst 8 with\n"
                + "    | Some handle -> BoundaryFixture.closeStreamFirst handle\n    | None -> 1\n"
                + "[<EntryPoint>]\nlet main _ = if closeStatus () = 0 then 0 else 2\n"
            | _ -> failwithf "Unknown release shape: %s" shape
        status, resourceApplication source main

    let cleanupClaims (graph: SemanticGraph) =
        graph.Nodes.Values
        |> Seq.choose (fun node ->
            match node.Kind with
            | SemanticKind.Obligation info ->
                match info.Body with
                | ObligationBody.ResourceCleanup model -> Some(node.Id, info, model)
                | _ -> None
            | _ -> None)
        |> Seq.toList

    /// Each release event of a cleanup model: the released actual and the release binding.
    let releaseEvents (cleanup: ResourceCleanupModel) =
        cleanup.Points
        |> List.choose (fun point ->
            match point.Port, point.Event with
            | EvaluationPort.Exit, Some(ResourceFlowEvent.Release(actual, binding)) -> Some(actual, binding)
            | _ -> None)
        |> List.distinct

    let diagnosticText (diagnostics: Clef.Compiler.PSGSaturation.SemanticGraph.Diagnostics.Diagnostic list) =
        diagnostics |> List.map (fun diagnostic -> diagnostic.Code + ": " + diagnostic.Message) |> String.concat "\n"

[<Trait("Category", "Compiler.Service"); Trait("Subcategory", "BoundaryEmission")>]
type BoundaryEmissionCases() =
    [<Fact>]
    member _.``Declared integer reads retain exact unary values before signed64 admission``() =
        // Owner-level reader controls: reuse checked unary nodes without claiming
        // these edited graphs are admitted source/publication fixtures.
        let checkedResult = DimensionalCases.check "let negate (value: int) = -(-value)\n"
        DimensionalCases.noErrors checkedResult
        let graph = checkedResult.Graph
        let unary (node: SemanticNode) =
            match node.Kind with
            | SemanticKind.Application(funcId, [arg]) ->
                match BoundaryDeclarations.valueOf graph funcId with
                | Some { Kind = SemanticKind.Intrinsic { Operation = "op_UnaryNegation" } } -> Some arg
                | _ -> None
            | _ -> None
        let outer, inner, operand =
            graph.Nodes.Values
            |> Seq.choose (fun node ->
                unary node |> Option.bind (fun innerId ->
                    graph.Nodes.TryFind innerId |> Option.bind (fun inner ->
                        unary inner |> Option.map (fun operand -> node, inner, graph.Nodes[operand]))))
            |> Assert.Single
        let kind = NTUKind.NTUint (NTUWidth.Resolved WidthDimension.Register)
        let cases =
            [ NativeLiteral.Int(System.Int64.MinValue, kind), 0, Some System.Int64.MinValue
              NativeLiteral.Int(System.Int64.MaxValue, kind), 0, Some System.Int64.MaxValue
              NativeLiteral.UInt(0UL, kind), 0, Some 0L
              NativeLiteral.UInt(uint64 System.Int64.MaxValue, kind), 0, Some System.Int64.MaxValue
              NativeLiteral.UInt(9223372036854775808UL, kind), 0, None
              NativeLiteral.UInt(System.UInt64.MaxValue, kind), 0, None
              NativeLiteral.UInt(9223372036854775808UL, kind), 1, Some System.Int64.MinValue
              NativeLiteral.Int(System.Int64.MinValue, kind), 1, None
              NativeLiteral.UInt(System.UInt64.MaxValue, kind), 1, None
              NativeLiteral.Int(5L, kind), 2, Some 5L
              NativeLiteral.Int(System.Int64.MinValue, kind), 2, Some System.Int64.MinValue ]
        for literal, depth, expected in cases do
            let leaf = { operand with Kind = SemanticKind.Literal literal; Type = Types.intType; Children = [] }
            let changed = { graph with Nodes = graph.Nodes.Add(leaf.Id, leaf) }
            let id = if depth = 0 then leaf.Id elif depth = 1 then inner.Id else outer.Id
            let actual = BoundaryDeclarations.int64Of changed id
            Assert.True((actual = expected), sprintf "Exact unary reader literal=%A depth=%d expected=%A actual=%A" literal depth expected actual)

    [<Theory>]
    [<InlineData("absent")>]
    [<InlineData("equal")>]
    [<InlineData("mismatch")>]
    [<InlineData("unreadable")>]
    member _.``WordSize presence preserves exact declarations and refuses unreadable fields`` shape =
        let transform (source: string) =
            if shape = "absent" then source
            else source.Replace("type TargetCore = {", "type TargetCore = { WordSizeBits: int;").Replace("Core = Some {", "Core = Some { WordSizeBits = 32;")
        let checkedResult = BoundaryEmissionFixture.checkWithAuthority transform (Some BoundaryEmissionFixture.platform) "[<EntryPoint>]\nlet main _ = 0\n"
        DimensionalCases.noErrors checkedResult
        let original = checkedResult.Graph
        let graph, field =
            if shape = "absent" then original, None
            else
                let core = original.Nodes.Values |> Seq.find (fun node -> BoundaryDeclarations.typeName node = Some "TargetCore" && match node.Kind with SemanticKind.RecordExpr _ -> true | _ -> false)
                let _, fields = BoundaryDeclarations.recordOf original core.Id |> Option.get
                let fieldId = fields |> List.find (fst >> (=) "WordSizeBits") |> snd
                let value = BoundaryDeclarations.valueOf original fieldId |> Option.get
                let changed =
                    match value.Kind with
                    | SemanticKind.Literal(NativeLiteral.Int(_, kind)) ->
                        let literal = if shape = "unreadable" then NativeLiteral.UInt(System.UInt64.MaxValue, kind) elif shape = "mismatch" then NativeLiteral.Int(64L, kind) else NativeLiteral.Int(32L, kind)
                        { value with Kind = SemanticKind.Literal literal }
                    | _ -> failwith "Expected the declared WordSize literal."
                { original with Nodes = original.Nodes.Add(value.Id, changed) }, Some value.Id
        let findings = (BoundaryDeclarations.read graph).Findings
        match shape with
        | "unreadable" -> Assert.Contains(findings, fun finding -> finding.Node = field.Value && finding.Defect = BoundaryDeclarations.DeclarationDefect.Malformed && finding.Message = "a TargetCore's WordSizeBits must be an exact signed 64-bit integer declaration")
        | "mismatch" -> Assert.Contains(findings, fun finding -> finding.Defect = BoundaryDeclarations.DeclarationDefect.Invalid && finding.Message = "the declared Register width 32 disagrees with WordSizeBits 64")
        | _ -> Assert.Empty findings

    [<Theory>]
    [<InlineData("PointerBits", "uint-overflow")>]
    [<InlineData("ScalarAggregateRegisterBytes", "uint-overflow")>]
    [<InlineData("PointerBits", "int32-overflow")>]
    [<InlineData("ScalarAggregateRegisterBytes", "int32-overflow")>]
    [<InlineData("PointerBits", "missing")>]
    [<InlineData("Name", "missing")>]
    member _.``Malformed selected C ABI refuses before valid descriptor cardinality``(field: string, defect: string) =
        let declarations = "\ntype CAbiDescriptor = { Name: string; PointerBits: int; ScalarAggregateRegisterBytes: int }\nlet firstAbi = { Name = \"first\"; PointerBits = 32; ScalarAggregateRegisterBytes = 16 }\nlet secondAbi = { Name = \"second\"; PointerBits = 64; ScalarAggregateRegisterBytes = 16 }\n"
        let checkedResult = BoundaryEmissionFixture.checkWithAuthority (fun source -> source + declarations) (Some BoundaryEmissionFixture.platform) "[<EntryPoint>]\nlet main _ = 0\n"
        DimensionalCases.noErrors checkedResult
        let graph = checkedResult.Graph
        Assert.Equal(Ok [("first", 32, 16); ("second", 64, 16)], BoundaryDeclarations.cAbiOfGraph graph)
        let binding = BoundaryEmissionFixture.binding "firstAbi" graph
        let record, fields = BoundaryDeclarations.recordOf graph (binding.Children |> List.last) |> Option.get
        let fieldId = fields |> List.find (fst >> (=) field) |> snd
        let value = BoundaryDeclarations.valueOf graph fieldId |> Option.get
        let changed =
            if defect = "missing" then
                match record.Kind with
                | SemanticKind.RecordExpr(_, info) ->
                    let revised = { record with Kind = SemanticKind.RecordExpr(fields |> List.filter (fst >> (<>) field), info) }
                    { graph with Nodes = graph.Nodes.Add(record.Id, revised) }
                | _ -> failwith "Expected a C ABI record."
            else
                match value.Kind with
                | SemanticKind.Literal(NativeLiteral.Int(_, kind)) ->
                    let literal = if defect = "uint-overflow" then NativeLiteral.UInt(System.UInt64.MaxValue, kind) else NativeLiteral.Int(4294967328L, kind)
                    { graph with Nodes = graph.Nodes.Add(value.Id, { value with Kind = SemanticKind.Literal literal }) }
                | _ -> failwith "Expected a C ABI numeric field."
        let reason = if field = "Name" then "CAbiDescriptor 'firstAbi' Name must be a string declaration." else sprintf "CAbiDescriptor 'firstAbi' %s must be an exact signed 32-bit integer declaration." field
        Assert.Equal(Error reason, BoundaryDeclarations.cAbiOfGraph changed)
        let layout : Clef.Compiler.PSGSaturation.SemanticGraph.BorrowedViews.Layout =
            { Schema = "byte"; ElementBits = 8; Range = ValueRange.unsignedOf 8; Alignment = 1; Access = "ReadOnly" }
        Assert.Equal(Error reason, Clef.Compiler.PSGSaturation.SemanticGraph.MappedSpans.forLayout changed layout)
        Assert.Equal(Error "Mapped span requires one supported declared C pointer representation.", Clef.Compiler.PSGSaturation.SemanticGraph.MappedSpans.forLayout graph layout)
        let onlySecond = { graph with Nodes = graph.Nodes.Remove(binding.Id) }
        Assert.Equal(Ok [("second", 64, 16)], BoundaryDeclarations.cAbiOfGraph onlySecond)
        Assert.True(Clef.Compiler.PSGSaturation.SemanticGraph.MappedSpans.forLayout onlySecond layout |> Result.isOk)

    [<Theory>]
    [<InlineData("integer")>]
    [<InlineData("boolean")>]
    member _.``Undeclared ownership preserves scalar value boundary admission`` scalarKind =
        let body =
            match scalarKind with
            | "integer" -> BoundaryEmissionFixture.declaration + BoundaryEmissionFixture.descriptor + BoundaryEmissionFixture.entry
            | "boolean" -> BoundaryEmissionFixture.booleanDeclaration + BoundaryEmissionFixture.booleanEntry
            | _ -> failwithf "Unknown scalar boundary kind: %s" scalarKind
        let graph = BoundaryEmissionFixture.checkedGraph (body.Replace("OwnershipTransfer = Borrowed", "OwnershipTransfer = Undeclared"))
        let projection = BoundaryEmissionFixture.project graph
        let imported = Assert.Single projection.Imports.Values
        let call = Assert.Single projection.Calls.Values
        let expected = if scalarKind = "integer" then BoundaryScalar.Integer(32, true) else BoundaryScalar.Boolean
        Assert.Equal(Some expected, imported.Result)
        Assert.Equal(Some expected, call.Result)
        Assert.All(call.Arguments, fun argument -> Assert.Equal(expected, argument.Abi))
        Assert.Contains(imported.DeclarationFacts.Values, fun fact -> fact.Text = ["Undeclared"])
        Assert.True(BoundaryWitness.tryBoundary graph |> Result.isOk)

    [<Theory>]
    [<InlineData("pointer-parameter")>]
    [<InlineData("pointer-result")>]
    [<InlineData("reference-parameter")>]
    member _.``Undeclared ownership cannot grant a pointer or reference adapter`` shape =
        let body = BoundaryEmissionFixture.declaration + BoundaryEmissionFixture.descriptor + BoundaryEmissionFixture.entry
        let revised, reason =
            match shape with
            | "pointer-parameter" ->
                body.Replace("Type = Integer (Signed, 32)", "Type = Pointer 64"),
                "pointer and aggregate values require a source-settled adapter"
            | "pointer-result" ->
                body.Replace("ReturnType = Integer (Signed, 32)", "ReturnType = Pointer 64"),
                "source-settled adapter beyond the scalar C contract"
            | "reference-parameter" ->
                body.Replace("PassBy = Value", "PassBy = Reference"),
                "the reference parameter 'left' of 'combine' requires a bounded scalar array"
            | _ -> failwithf "Unknown unsupported boundary shape: %s" shape
        let result = BoundaryEmissionFixture.check (Some BoundaryEmissionFixture.platform)
                         (revised.Replace("OwnershipTransfer = Borrowed", "OwnershipTransfer = Undeclared"))
        let failures = BoundaryEmissionFixture.rejected result.Graph
        Assert.Contains(failures, fun failure -> failure.Reason.Contains reason)
        Assert.True(BoundaryWitness.admit result.Graph |> Result.isError)

    [<Fact>]
    member _.``Changing ownership declaration invalidates evidence without replacing the scalar import``() =
        let graph = BoundaryEmissionFixture.scalar ()
        let imported = Assert.Single (BoundaryEmissionFixture.project graph).Imports.Values
        let _, fields = BoundaryDeclarations.recordOf graph imported.Identity |> Option.get
        let ownershipId = fields |> List.find (fst >> (=) "OwnershipTransfer") |> snd
        let declared = BoundaryDeclarations.valueOf graph ownershipId |> Option.get
        let revised =
            match declared.Kind with
            | SemanticKind.UnionCase("Borrowed", _, payload) ->
                { declared with Kind = SemanticKind.UnionCase("Undeclared", 1, payload) }
            | SemanticKind.DUConstruct("Borrowed", _, payload, allocated) ->
                { declared with Kind = SemanticKind.DUConstruct("Undeclared", 1, payload, allocated) }
            | other -> failwithf "Expected declared ownership case, got %A" other
        Assert.True(imported.DeclarationFacts.ContainsKey declared.Id)
        let changed = { graph with Nodes = graph.Nodes.Add(declared.Id, revised) }
        BoundaryEmissionFixture.rejected changed |> ignore
        Assert.True(BoundaryWitness.admit changed |> Result.isError)
        // Since 0a97c8d boundary projection composes numeric publication for an
        // integer-result call, and the ownership declaration is a numeric
        // range-context premise. Boundary-only settlement leaves that context
        // stale; the source pipeline settles numeric before boundary.
        let boundaryOnly = BoundaryEmissionFixture.rejected (Clef.Compiler.Nanopass.BoundarySettlement.normalize changed)
        Assert.Contains(boundaryOnly, fun failure -> failure.Reason = "NumericPublication: Invocation-context range premises changed or the producer receipt is absent; source range settlement is required.")
        let settled = changed |> Clef.Compiler.Nanopass.NumericSettlement.normalize |> Clef.Compiler.Nanopass.BoundarySettlement.normalize
        let current = Assert.Single (BoundaryEmissionFixture.project settled).Imports.Values
        Assert.Equal(imported.Identity, current.Identity)
        Assert.Equal(imported.Binding, current.Binding)
        Assert.Equal(imported.DeclarationFacts.Count, current.DeclarationFacts.Count)
        Assert.NotEqual<BoundaryDeclarationFact>(imported.DeclarationFacts[declared.Id], current.DeclarationFacts[declared.Id])
        Assert.Equal<string list>(["Undeclared"], current.DeclarationFacts[declared.Id].Text)

    [<Theory>]
    [<InlineData("CHandle<unit>")>]
    [<InlineData("option<CHandle<unit>>")>]
    member _.``Pointer returns require an admitted nullability ownership and lifetime adapter`` returnType =
        let body = """
[<FidelityExtern("c", "acquire")>]
let acquire () : ReturnedHandle = NativeDefault.zeroed ()
let acquireDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "acquire"; Parameters = [||]; ReturnType = Pointer 64
    CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
[<EntryPoint>]
let main _ = let value = acquire () in if value = value then 0 else 1
"""
        let result = BoundaryEmissionFixture.check (Some BoundaryEmissionFixture.platform) (body.Replace("ReturnedHandle", returnType))
        Assert.DoesNotContain(result.Diagnostics, fun diagnostic -> diagnostic.Code = "CCS8010")
        let failures = BoundaryEmissionFixture.rejected result.Graph
        Assert.Contains(failures, fun failure -> failure.Reason.Contains("source-settled adapter beyond the scalar C contract"))
        Assert.True(BoundaryWitness.admit result.Graph |> Result.isError)

    [<Fact>]
    member _.``A release declaration cannot acquire an implicit ownership premise``() =
        let body = """
[<FidelityExtern("c", "release")>]
let release (value: CHandle<unit>) : unit = NativeDefault.zeroed ()
let releaseDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "release"; Parameters = [| { Name = "value"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let callback (value: CHandle<unit>) : unit = release value
[<EntryPoint>]
let main _ = let pointer = FnPtr.ofFunction callback in 0
"""
        let result = BoundaryEmissionFixture.check (Some BoundaryEmissionFixture.platform) body
        let failures = BoundaryEmissionFixture.rejected result.Graph
        Assert.Contains(failures, fun failure -> failure.Reason.Contains("pointer and aggregate values require a source-settled adapter"))
        Assert.True(BoundaryWitness.admit result.Graph |> Result.isError)

    [<Fact>]
    member _.``Quoted boundary descriptor retains declaration evidence without runtime allocation residence``() =
        let graph = BoundaryEmissionFixture.scalar ()
        let projection = BoundaryEmissionFixture.project graph
        let imported = Assert.Single projection.Imports.Values
        let descriptor =
            graph.Nodes.Values
            |> Seq.choose (fun node ->
                match node.Kind with
                | SemanticKind.RecordExpr(fields, _) when imported.DeclarationFacts.ContainsKey node.Id &&
                                                           (fields |> List.exists (fst >> (=) "CName")) -> Some node
                | _ -> None)
            |> Assert.Single
        Assert.False descriptor.IsReachable
        Assert.True(graph.Codata.Value.Escapes.ContainsKey descriptor.Id)
        let selected = graph.Codata.Value.WitnessLiveRows |> Option.defaultWith (fun () -> failwith "The source-selected fact account is absent.")
        Assert.Contains(descriptor.Id, selected.FactIdentities)
        Assert.False(selected.Codata.Escapes.ContainsKey descriptor.Id)
        Assert.False(selected.Emission.Callable.ValueShapes.ContainsKey descriptor.Id)
        Assert.False(selected.Emission.Callable.AliasTargets.ContainsKey descriptor.Id)
        Assert.DoesNotContain(descriptor.Id, selected.Emission.Callable.ClosedData)
        Assert.False(selected.Emission.Callable.Supports.ContainsKey descriptor.Id)
        Assert.False(selected.Emission.Numeric.SourceTypes.ContainsKey descriptor.Id)
        Assert.False(selected.Emission.Numeric.OccurrenceRepresentations.ContainsKey descriptor.Id)
        Assert.False(selected.Demand.Operands.ContainsKey descriptor.Id)
        Assert.False(selected.Demand.Relations.ContainsKey descriptor.Id)
        let revision = Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish graph |> Result.defaultWith (sprintf "%A" >> failwith)
        let publicId = Clef.Compiler.Baker.Ingredients.PublishedFactRows.nodeId
        Assert.False(revision.Nodes.ContainsKey(publicId descriptor.Id))
        Assert.False(revision.Codata.Escapes.ContainsKey(publicId descriptor.Id))
        Assert.False(revision.Emission.Callable.ValueShapes.ContainsKey(publicId descriptor.Id))
        Assert.False(revision.Emission.Numeric.SourceTypes.ContainsKey(publicId descriptor.Id))
        Assert.Equal(Clef.Compiler.Baker.Ingredients.PublishedFactRows.mapBoundaryImport imported,
                     revision.Emission.Boundary.Imports[publicId imported.Identity])
        Assert.True(graph.Codata.Value.Escapes.ContainsKey descriptor.Id)

    [<Fact>]
    member _.``Scalar publication preserves descriptor identity module scope and argument order``() =
        let graph = BoundaryEmissionFixture.scalar ()
        let projection = BoundaryEmissionFixture.project graph
        let imported = Assert.Single projection.Imports.Values
        let call = Assert.Single projection.Calls.Values
        let binding = BoundaryEmissionFixture.binding "combine" graph
        let descriptor = Assert.Single (BoundaryDeclarations.readDescriptors graph).Functions
        let parameters, body = BoundaryDeclarations.lambdaOfBinding graph binding.Id |> Option.get
        let scope = binding.Parent |> Option.get
        let site = graph.Nodes[call.Site]
        let callee, actuals =
            match site.Kind with
            | SemanticKind.Application(callee, actuals) -> callee, actuals
            | other -> failwithf "Boundary call lost its source application: %A" other
        Assert.Equal(descriptor.Node, imported.Identity)
        Assert.Equal(binding.Id, imported.Binding)
        Assert.Equal(scope, imported.Scope)
        Assert.Equal<Set<NodeId>>(Set.singleton binding.Id, projection.DeclarationLeaves)
        for participant in List.tail imported.DeclarationPath @ (parameters |> List.map (fun (_, _, formal) -> formal)) @ [body] do
            Assert.Contains(participant, projection.DeclarationOnly)
        Assert.DoesNotContain(binding.Id, projection.DeclarationOnly)
        Assert.Empty(Set.intersect projection.DeclarationOnly (Set.ofList (call.Site :: callee :: actuals)))
        Assert.Equal("c", imported.Library)
        Assert.Equal("combine", imported.Symbol)
        Assert.Equal("CDecl", imported.CallingConvention)
        Assert.Equal<NodeId list>([imported.Identity], projection.ByScope[scope])
        Assert.Equal<(NodeId * BoundaryScalar) list>(
            parameters |> List.map (fun (_, _, formal) -> formal, BoundaryScalar.Integer(32, true)), imported.Parameters)
        Assert.Equal(Some(BoundaryScalar.Integer(32, true)), imported.Result)
        Assert.Equal(imported.Identity, call.Import)
        Assert.Equal(callee, call.Callee)
        Assert.Equal<NodeId list>(actuals, call.Arguments |> List.map _.Actual)
        Assert.Equal<NodeId list>(parameters |> List.map (fun (_, _, formal) -> formal), call.Arguments |> List.map _.Formal)
        Assert.All(call.Arguments, fun argument -> Assert.Equal(BoundaryScalar.Integer(32, true), argument.Abi))
        let omitted =
            graph.Codata.Value.OrdinaryDemand.Parameters.TryFind (List.last imported.DeclarationPath)
            |> Option.defaultValue Set.empty
        for argument in call.Arguments do
            Assert.DoesNotContain(argument.Actual, graph.Codata.Value.OrdinaryDemand.DeferredOnly)
            Assert.DoesNotContain(argument.Formal, omitted)
        Assert.Empty call.ErasedUnitArguments
        Assert.Equal(imported.Result, call.Result)
        let domainRow = graph.Edges |> List.filter (fun edge -> match edge.Role with EdgeRole.BoundaryDomain _ -> true | _ -> false) |> Assert.Single
        Assert.Equal<Set<NodeId>>(
            Set.add domainRow.Target (Set.union (imported.DeclarationFacts |> Map.keys |> Set.ofSeq)
                (Set.ofList (scope :: body :: (BoundaryEmissionFixture.binding "combineDescriptor" graph).Id ::
                             (parameters |> List.map (fun (_, _, formal) -> formal)) @ imported.DeclarationPath))),
            imported.Participants)
        Assert.Equal(binding.Id, List.head imported.DeclarationPath)
        match graph.Nodes[List.last imported.DeclarationPath].Kind with
        | SemanticKind.Lambda(formals, declaredBody, _, _, _) ->
            Assert.Equal<(string * NativeType * NodeId) list>(parameters, formals)
            Assert.Equal(body, declaredBody)
        | other -> failwithf "The admitted declaration path lost its source lambda: %A" other
        Assert.Equal<Set<NodeId>>(
            Set.union imported.Participants (Set.ofList (call.Site :: callee :: actuals)), call.Participants)
        let sourceMeets = graph.Codata.Value.Meets.TryFind call.Site |> Option.defaultValue []
        for argument in call.Arguments do
            Assert.Equal<Meet option>(sourceMeets |> List.tryFind (fun meet -> meet.Operand = argument.Actual), argument.Adaptation)
        Assert.Equal<Meet option>(sourceMeets |> List.tryFind (fun meet -> meet.Operand = call.Site), call.ResultAdaptation)
        for participant in [imported.Identity; binding.Id; scope] do
            Assert.Contains(participant, imported.Participants)
            Assert.Contains(participant, call.Participants)
        for participant in call.Site :: callee :: actuals @ (parameters |> List.map (fun (_, _, formal) -> formal)) do
            Assert.Contains(participant, call.Participants)
        let published =
            match BoundaryWitness.tryBoundary graph with
            | Ok published -> published
            | Error reason -> failwith reason
        Assert.Equal<BoundaryEmissionProjection>(projection, published)

    [<Fact>]
    member _.``Unit domain is erased explicitly and void result has no scalar ABI``() =
        let graph = BoundaryEmissionFixture.checkedGraph """
[<FidelityExtern("c", "tick")>]
let tick () : unit = NativeDefault.zeroed ()
let tickDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "tick"; Parameters = [||]; ReturnType = Void
    CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
[<EntryPoint>]
let main _ =
    tick ()
    0
"""
        let projection = BoundaryEmissionFixture.project graph
        let imported = Assert.Single projection.Imports.Values
        let call = Assert.Single projection.Calls.Values
        let actuals =
            match graph.Nodes[call.Site].Kind with
            | SemanticKind.Application(_, actuals) -> actuals
            | other -> failwithf "Expected unit application, got %A" other
        Assert.Empty imported.Parameters
        Assert.Empty call.Arguments
        Assert.Equal<NodeId list>(actuals, call.ErasedUnitArguments)
        Assert.Single call.ErasedUnitArguments |> ignore
        Assert.True imported.Result.IsNone
        Assert.True call.Result.IsNone

    [<Fact>]
    member _.``Boolean descriptor retains the boolean boundary universe``() =
        let graph = BoundaryEmissionFixture.checkedGraph (BoundaryEmissionFixture.booleanDeclaration + BoundaryEmissionFixture.booleanEntry)
        let projection = BoundaryEmissionFixture.project graph
        let imported = Assert.Single projection.Imports.Values
        let call = Assert.Single projection.Calls.Values
        Assert.Equal(BoundaryScalar.Boolean, snd (Assert.Single imported.Parameters))
        Assert.Equal(Some BoundaryScalar.Boolean, imported.Result)
        Assert.Equal(BoundaryScalar.Boolean, (Assert.Single call.Arguments).Abi)
        Assert.True (Assert.Single call.Arguments).Adaptation.IsNone

    [<Theory>]
    [<InlineData("repeated-integer")>]
    [<InlineData("boolean")>]
    member _.``Plain scalar public arguments retain their exact current meets`` shape =
        let body, expected =
            match shape with
            | "repeated-integer" ->
                BoundaryEmissionFixture.declaration +
                BoundaryEmissionFixture.descriptor.Replace(
                    "Name = \"right\"; Type = Integer (Signed, 32)",
                    "Name = \"right\"; Type = Integer (Signed, 64)") +
                BoundaryEmissionFixture.entry.Replace("combine 11 7", "let x = 11 in combine x x"),
                [BoundaryScalar.Integer(32, true); BoundaryScalar.Integer(64, true)]
            | "boolean" ->
                BoundaryEmissionFixture.booleanDeclaration + BoundaryEmissionFixture.booleanEntry,
                [BoundaryScalar.Boolean]
            | _ -> failwithf "Unknown plain scalar shape: %s" shape
        let context =
            if shape = "repeated-integer" then
                let signed64: NumericRepresentation =
                    { Name = "int64"; Capability = "native"; Family = "int"; Bits = 64
                      MinMagnitude = "-9223372036854775808"; MaxMagnitude = "9223372036854775807"; Boundary = "wrap" }
                { BoundaryEmissionFixture.platform with
                    Representations = BoundaryEmissionFixture.platform.Representations.Add(signed64.Name, signed64) }
            else BoundaryEmissionFixture.platform
        let result = BoundaryEmissionFixture.check (Some context) body
        let graph = result.Graph
        let projected = BoundarySource.project graph
        match projected with
        | Ok projection ->
            for call in projection.Calls.Values do
                printfn "G1 shape=%s site=%A actuals=%A currentMeets=%A" shape call.Site
                    (call.Arguments |> List.map (fun argument -> argument.Actual, graph.Nodes[argument.Actual].Kind, argument.Abi, argument.Adaptation))
                    (graph.Codata.Value.Meets.TryFind call.Site |> Option.defaultValue [])
        | Error failures -> printfn "G1 shape=%s failures=%A currentMeets=%A" shape failures graph.Codata.Value.Meets
        DimensionalCases.noErrors result
        let projection = projected |> Result.defaultWith (sprintf "%A" >> failwith)
        let call = Assert.Single projection.Calls.Values
        let imported = Assert.Single projection.Imports.Values
        Assert.Equal<BoundaryScalar list>(expected, call.Arguments |> List.map _.Abi)
        Assert.Equal<(NodeId * BoundaryScalar) list>(imported.Parameters, call.Arguments |> List.map (fun argument -> argument.Formal, argument.Abi))
        if shape = "repeated-integer" then
            let left, right = call.Arguments[0], call.Arguments[1]
            Assert.NotEqual(left.Actual, right.Actual)
            match graph.Nodes[left.Actual].Kind, graph.Nodes[right.Actual].Kind with
            | SemanticKind.VarRef("x", Some leftBinding), SemanticKind.VarRef("x", Some rightBinding) ->
                Assert.Equal(leftBinding, rightBinding)
            | actuals -> failwithf "The repeated variable lost its distinct source references: %A" actuals
            Assert.True left.Adaptation.IsNone
            let meet = right.Adaptation |> Option.defaultWith (fun () -> failwith "The i64 argument lost its own current meet.")
            Assert.Equal(right.Actual, meet.Operand)
            Assert.Equal(32, meet.From)
            Assert.Equal(64, meet.To)
            Assert.Equal(MeetKind.ExtendUnsigned, meet.Adapt)
        let sourceMeets = graph.Codata.Value.Meets.TryFind call.Site |> Option.defaultValue []
        for argument in call.Arguments do
            let exact = sourceMeets |> List.filter (fun meet -> meet.Operand = argument.Actual) |> List.distinct
            Assert.True(exact.Length <= 1, sprintf "The source argument has ambiguous current meets: %A" exact)
            Assert.Equal<Meet option>(List.tryHead exact, argument.Adaptation)
        let revision =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish graph
            |> Result.defaultWith (sprintf "%A" >> failwith)
        Assert.Empty(Fidelity.PSG.Integrity.check revision)
        let publicId = Clef.Compiler.Baker.Ingredients.PublishedFactRows.nodeId
        let published = revision.Emission.Boundary.Calls[publicId call.Site]
        Assert.Equal<Fidelity.PSG.NodeId list>(call.Arguments |> List.map (fun argument -> publicId argument.Actual), published.Arguments |> List.map _.Actual)
        Assert.Equal<Fidelity.PSG.NodeId list>(call.Arguments |> List.map (fun argument -> publicId argument.Formal), published.Arguments |> List.map _.Formal)
        let current = revision.Codata.Meets.TryFind published.Site |> Option.defaultValue []
        for argument in published.Arguments do
            let exact = current |> List.filter (fun meet -> meet.Operand = argument.Actual) |> List.distinct
            Assert.True(exact.Length <= 1, sprintf "The public argument has ambiguous current meets: %A" exact)
            Assert.Equal<Fidelity.PSG.Meet option>(List.tryHead exact, argument.Adaptation)
            if shape = "boolean" then
                Assert.Empty exact
                Assert.True argument.Adaptation.IsNone

    [<Fact>]
    member _.``Direct foreign alias retains its exact import without a wrapper activation``() =
        let graph = BoundaryEmissionFixture.checkedGraph
                        (BoundaryEmissionFixture.booleanDeclaration + "\nlet alias = toggle\n" +
                         BoundaryEmissionFixture.booleanEntry.Replace("toggle true", "alias true"))
        let projection = BoundaryEmissionFixture.project graph
        let imported = Assert.Single projection.Imports.Values
        let call = Assert.Single projection.Calls.Values
        let declaration = BoundaryEmissionFixture.binding "toggle" graph
        let alias = BoundaryEmissionFixture.binding "alias" graph
        Assert.Equal(declaration.Id, imported.Binding)
        Assert.Equal(imported.Identity, call.Import)
        Assert.Contains(call.Callee, call.Participants)
        Assert.Contains(declaration.Id, call.Participants)
        match graph.Nodes[call.Callee].Kind with
        | SemanticKind.VarRef("toggle", Some binding) -> Assert.Equal(declaration.Id, binding)
        | other -> failwithf "The rewritten foreign call lost its exact declaration reference: %A" other
        let aliasValue = Assert.Single alias.Children
        match graph.Nodes[aliasValue].Kind with
        | SemanticKind.VarRef("toggle", Some binding) -> Assert.Equal(declaration.Id, binding)
        | _ -> failwith "A direct native re-export introduced another activation."
        Assert.NotEqual(aliasValue, call.Site)

    [<Theory>]
    [<InlineData("missing")>]
    [<InlineData("duplicate")>]
    [<InlineData("symbol-mismatch")>]
    [<InlineData("pointer")>]
    member _.``Incomplete ambiguous mismatched and unsupported declarations fail at source`` defect =
        let descriptor = BoundaryEmissionFixture.descriptor
        let revised =
            match defect with
            | "missing" -> ""
            | "duplicate" -> descriptor + descriptor
            | "symbol-mismatch" -> descriptor.Replace("CName = \"combine\"", "CName = \"other\"")
            | "pointer" -> descriptor.Replace("Type = Integer (Signed, 32)", "Type = Pointer 64")
            | _ -> failwithf "Unknown boundary defect: %s" defect
        let result = BoundaryEmissionFixture.check (Some BoundaryEmissionFixture.platform)
                         (BoundaryEmissionFixture.declaration + revised + BoundaryEmissionFixture.entry)
        let binding = BoundaryEmissionFixture.binding "combine" result.Graph
        let failures = BoundaryEmissionFixture.rejected result.Graph
        Assert.Contains(failures, fun failure -> failure.Participants.Contains binding.Id)

    [<Fact>]
    member _.``Explicit libc runtime remains authoritative when startup metadata exists``() =
        let graph = BoundaryEmissionFixture.scalar ()
        let context = { graph.Platform.Value with FreestandingStartup = Some FreestandingStartup.defaultLinux_x86_64 }
        let settled = Clef.Compiler.Nanopass.BoundarySettlement.normalize { graph with Platform = Some context }
        let projection = BoundaryEmissionFixture.project settled
        Assert.Single projection.Imports |> ignore
        Assert.Single projection.Calls |> ignore

    [<Theory>]
    [<InlineData("bare")>]
    [<InlineData("freestanding")>]
    [<InlineData("undeclared")>]
    [<InlineData("no-target")>]
    member _.``Reachable C calls require explicit libc runtime authority`` runtime =
        let graph = BoundaryEmissionFixture.scalar ()
        let selected =
            match runtime with
            | "bare" -> Some { graph.Platform.Value with RuntimeModel = Some RuntimeModel.Bare }
            | "freestanding" -> Some { graph.Platform.Value with RuntimeModel = Some RuntimeModel.Freestanding }
            | "undeclared" -> Some { graph.Platform.Value with RuntimeModel = None }
            | "no-target" -> None
            | _ -> failwithf "Unknown runtime: %s" runtime
        let changed =
            if runtime = "undeclared" then
                let core = (BoundaryDeclarations.resolve graph |> Option.get).Core.Value
                let _, fields = BoundaryDeclarations.recordOf graph core.Node |> Option.get
                let runtimeId = fields |> List.find (fst >> (=) "Runtime") |> snd
                let declared = BoundaryDeclarations.valueOf graph runtimeId |> Option.get
                { graph with Platform = selected
                             Nodes = graph.Nodes.Add(declared.Id, { declared with Kind = SemanticKind.Literal (NativeLiteral.String "") }) }
            else { graph with Platform = selected }
        BoundaryEmissionFixture.rejected changed |> ignore
        let settled = Clef.Compiler.Nanopass.BoundarySettlement.normalize changed
        let failures = BoundaryEmissionFixture.rejected settled
        if runtime = "bare" || runtime = "freestanding" then
            Assert.Contains(failures, fun failure -> failure.Reason.Contains "project consistency")

    [<Fact>]
    member _.``Target free unreachable declarations project an empty boundary without witness authority``() =
        let result = BoundaryEmissionFixture.check None
                         (BoundaryEmissionFixture.declaration + BoundaryEmissionFixture.descriptor + "\n[<EntryPoint>]\nlet main _ = 0\n")
        DimensionalCases.noErrors result
        let projection = BoundaryEmissionFixture.project result.Graph
        Assert.Empty projection.Imports
        Assert.Empty projection.ByScope
        Assert.Empty projection.Calls
        Assert.Empty projection.DeclarationLeaves
        Assert.Empty projection.DeclarationOnly
        // Target-free checking has not committed every witness domain. Its
        // empty boundary projection does not grant complete witness authority.
        Assert.True(BoundaryWitness.tryBoundary result.Graph |> Result.isError)

    [<Fact>]
    member _.``Changed actual order retracts the published call contract``() =
        let graph = BoundaryEmissionFixture.scalar ()
        let projection = BoundaryEmissionFixture.project graph
        let call = Assert.Single projection.Calls.Values
        let site = graph.Nodes[call.Site]
        let revised =
            match site.Kind with
            | SemanticKind.Application(callee, actuals) ->
                { site with Kind = SemanticKind.Application(callee, List.rev actuals) }
            | other -> failwithf "Expected boundary application, got %A" other
        let changed = { graph with Nodes = graph.Nodes.Add(site.Id, revised) }
        Assert.True(BoundaryWitness.admit changed |> Result.isError)
        BoundaryEmissionFixture.rejected changed |> ignore

    [<Fact>]
    member _.``Boundary recipe records ordered relations actual range obligations and rewrite evidence``() =
        let graph = BoundaryEmissionFixture.scalar ()
        let call = Assert.Single (BoundaryEmissionFixture.project graph).Calls.Values
        let declarationRows = graph.Edges |> List.choose (fun edge -> match edge.Role with EdgeRole.BoundaryDeclaration value -> Some value | _ -> None)
        Assert.Single declarationRows |> ignore
        let operands = graph.Edges |> List.choose (fun edge -> match edge.Role with EdgeRole.BoundaryOperand value -> Some (edge.Ordinal, value) | _ -> None) |> List.sortBy fst
        Assert.Equal<BoundaryOperand list>(call.Arguments, operands |> List.map snd)
        let coverages = graph.Edges |> List.choose (fun edge -> match edge.Role with EdgeRole.BoundaryCoverage value -> Some value | _ -> None)
        // Since 0a97c8d the integer foreign result is owned by numeric
        // publication (ForeignResultUses), not by the boundary coverage census:
        // each scalar operand carries boundary coverage and the result does not.
        Assert.Equal(Some(BoundaryScalar.Integer(32, true)), call.Result)
        Assert.Equal<int list>([0 .. call.Arguments.Length - 1], coverages |> List.map _.Ordinal |> List.sort)
        let numeric =
            match Clef.Compiler.PSGSaturation.SemanticGraph.NumericPublication.project graph with
            | Ok numeric -> numeric
            | Error failures -> failwithf "Missing numeric projection: %A" failures
        let account = numeric.ForeignResultUses |> List.filter (fun account -> account.Application.Call = call.Site) |> Assert.Single
        Assert.Equal<ForeignResultProofRole list>([ForeignResultProofRole.AbiNarrowing], account.Claims |> List.map fst)
        for coverage in coverages do
            Assert.Contains(graph.Edges, fun edge -> edge.Target = coverage.Obligation && edge.Role = EdgeRole.Constrains)
            Assert.Contains(graph.Edges, fun edge -> edge.Target = coverage.Obligation && edge.Role = EdgeRole.EnrichedWith)
            Assert.Contains(graph.Edges, fun edge -> edge.Target = call.Site && edge.Ordinal = coverage.Ordinal && edge.Role = EdgeRole.BoundaryProof BoundaryProofOutcome.Proven)
            match graph.Nodes[coverage.Obligation].Kind with
            | SemanticKind.Obligation info -> Assert.Equal("boundary-range-coverage", info.Kind)
            | other -> failwithf "Expected a real range obligation, got %A" other

    [<Theory>]
    [<InlineData("missing-proof")>]
    [<InlineData("refuted-proof")>]
    [<InlineData("missing-call")>]
    [<InlineData("duplicate-operand")>]
    [<InlineData("missing-rewrite")>]
    member _.``Publication validates complete source rows and cannot create or repair evidence`` defect =
        let graph = BoundaryEmissionFixture.scalar ()
        let edges =
            match defect with
            | "missing-proof" -> graph.Edges |> List.filter (fun edge -> match edge.Role with EdgeRole.BoundaryProof _ -> false | _ -> true)
            | "refuted-proof" -> graph.Edges |> List.map (fun edge -> match edge.Role with EdgeRole.BoundaryProof _ -> { edge with Role = EdgeRole.BoundaryProof BoundaryProofOutcome.Refuted } | _ -> edge)
            | "missing-call" -> graph.Edges |> List.filter (fun edge -> match edge.Role with EdgeRole.BoundaryCall _ -> false | _ -> true)
            | "duplicate-operand" ->
                (graph.Edges |> List.find (fun edge -> match edge.Role with EdgeRole.BoundaryOperand _ -> true | _ -> false)) :: graph.Edges
            | "missing-rewrite" -> graph.Edges |> List.filter (fun edge -> edge.Role <> EdgeRole.EnrichedWith)
            | _ -> failwith "Unknown relation defect"
        BoundaryEmissionFixture.rejected { graph with Edges = edges } |> ignore

    [<Fact>]
    member _.``Synthetic actual rewriting requires current invocation context before boundary publication``() =
        let graph = BoundaryEmissionFixture.scalar ()
        let call = Assert.Single (BoundaryEmissionFixture.project graph).Calls.Values
        let site = graph.Nodes[call.Site]
        let repeated = [call.Arguments.Head.Actual; call.Arguments.Head.Actual]
        let changedSite = { site with Kind = SemanticKind.Application(call.Callee, repeated); Children = call.Callee :: repeated }
        let changed = { graph with Nodes = graph.Nodes.Add(site.Id, changedSite) }
        BoundaryEmissionFixture.rejected changed |> ignore
        let settled = Clef.Compiler.Nanopass.BoundarySettlement.normalize changed
        let failures = BoundaryEmissionFixture.rejected settled
        Assert.Contains(failures, fun failure ->
            failure.Reason = "NumericPublication: Invocation-context range premises changed or the producer receipt is absent; source range settlement is required.")
        Assert.True(BoundaryWitness.tryBoundary settled |> Result.isError)

    [<Fact>]
    member _.``Refuted range coverage remains an obligation and prevents publication``() =
        let graph = BoundaryEmissionFixture.scalar ()
        let call = Assert.Single (BoundaryEmissionFixture.project graph).Calls.Values
        let actual = graph.Nodes[call.Arguments.Head.Actual]
        let changed = { graph with Nodes = graph.Nodes.Add(actual.Id, { actual with ValueRange = Some (ValueRange.Bounded(0I, 2147483648I)) }) }
        let settled = Clef.Compiler.Nanopass.BoundarySettlement.normalize changed
        BoundaryEmissionFixture.rejected settled |> ignore
        Assert.Contains(settled.Edges, fun edge -> edge.Role = EdgeRole.BoundaryProof BoundaryProofOutcome.Refuted)
        Assert.Contains(settled.Nodes.Values, fun node ->
            match node.Kind with
            | SemanticKind.Obligation info -> info.Body = ObligationBody.IntegerRepresentationCoverage(0I, 2147483648I, -2147483648I, 2147483647I)
            | _ -> false)

    [<Fact>]
    member _.``Resolved source runtime remains authoritative without a project runtime claim``() =
        let graph = BoundaryEmissionFixture.scalar ()
        let context = { graph.Platform.Value with RuntimeModel = None }
        let changed = { graph with Platform = Some context }
        // Since 0a97c8d boundary projection composes numeric publication for an
        // integer-result call, whose invocation context retains the full
        // platform premise. Boundary-only settlement leaves that context stale;
        // the source pipeline settles numeric before boundary.
        let boundaryOnly = BoundaryEmissionFixture.rejected (Clef.Compiler.Nanopass.BoundarySettlement.normalize changed)
        Assert.Contains(boundaryOnly, fun failure -> failure.Reason = "NumericPublication: Invocation-context range premises changed or the producer receipt is absent; source range settlement is required.")
        let settled = changed |> Clef.Compiler.Nanopass.NumericSettlement.normalize |> Clef.Compiler.Nanopass.BoundarySettlement.normalize
        let projection = BoundaryEmissionFixture.project settled
        Assert.Single projection.Imports |> ignore
        Assert.Equal<Set<string>>(Set.singleton "c", projection.Links)

    [<Theory>]
    [<InlineData("non-tuple-payload")>]
    [<InlineData("unrepresentable-width")>]
    member _.``One typed TypeRef reader rejects malformed shape and unrepresentable width`` defect =
        let graph = BoundaryEmissionFixture.scalar ()
        let imported = Assert.Single (BoundaryEmissionFixture.project graph).Imports.Values
        let _, fields = BoundaryDeclarations.recordOf graph imported.Identity |> Option.get
        let typeId = fields |> List.find (fst >> (=) "ReturnType") |> snd
        Assert.Equal(Ok (BoundaryDeclarations.DeclaredTypeRef.Scalar (BoundaryScalar.Integer(32, true))), BoundaryDeclarations.readTypeRef graph typeId)
        let _, _, payload = BoundaryDeclarations.caseOf graph typeId |> Option.get
        let pair = BoundaryDeclarations.valueOf graph payload.Value |> Option.get
        let sign, bits = match pair.Kind with SemanticKind.TupleExpr [sign; bits] -> sign, bits | other -> failwithf "Expected TypeRef tuple: %A" other
        let revised =
            match defect with
            | "non-tuple-payload" -> { pair with Kind = SemanticKind.Application(sign, [bits]); Children = [sign; bits] }
            | "unrepresentable-width" ->
                let width = graph.Nodes[bits]
                match width.Kind with
                | SemanticKind.Literal (NativeLiteral.Int(_, kind)) -> { width with Kind = SemanticKind.Literal (NativeLiteral.Int(int64 System.Int32.MaxValue + 1L, kind)) }
                | other -> failwithf "Expected literal TypeRef width: %A" other
            | _ -> failwith "Unknown TypeRef defect"
        let changed = { graph with Nodes = graph.Nodes.Add(revised.Id, revised) }
        Assert.True(BoundaryDeclarations.readTypeRef changed typeId |> Result.isError)
        Assert.NotEmpty((BoundaryDeclarations.readDescriptors changed).Findings)

    [<Theory>]
    [<InlineData("extern")>]
    [<InlineData("descriptor")>]
    member _.``Deleting a declared module member retracts the import owner contract`` memberRole =
        let graph = BoundaryEmissionFixture.scalar ()
        let imported = Assert.Single (BoundaryEmissionFixture.project graph).Imports.Values
        let scope = graph.Nodes[imported.Scope]
        let memberId =
            match memberRole with
            | "extern" -> imported.Binding
            | "descriptor" -> (BoundaryEmissionFixture.binding "combineDescriptor" graph).Id
            | _ -> failwithf "Unknown boundary module member role: %s" memberRole
        let changedScope =
            match scope.Kind with
            | SemanticKind.ModuleDef(name, members) ->
                Assert.Contains(memberId, members)
                { scope with Kind = SemanticKind.ModuleDef(name, members |> List.filter ((<>) memberId)) }
            | other -> failwithf "Expected admitted module owner, got %A" other
        let changed = { graph with Nodes = graph.Nodes.Add(scope.Id, changedScope) }
        BoundaryEmissionFixture.rejected changed |> ignore
        Assert.True(BoundaryWitness.admit changed |> Result.isError)

    [<Fact>]
    member _.``Changed descriptor symbol retracts the published import contract``() =
        let graph = BoundaryEmissionFixture.scalar ()
        let projection = BoundaryEmissionFixture.project graph
        let imported = Assert.Single projection.Imports.Values
        let descriptor = graph.Nodes[imported.Identity]
        let cname =
            match descriptor.Kind with
            | SemanticKind.RecordExpr(fields, _) -> fields |> List.find (fst >> (=) "CName") |> snd
            | other -> failwithf "Expected exact descriptor record identity, got %A" other
        let node = graph.Nodes[cname]
        let changed = { graph with Nodes = graph.Nodes.Add(cname, { node with Kind = SemanticKind.Literal(NativeLiteral.String "changed") }) }
        BoundaryEmissionFixture.rejected changed |> ignore
        Assert.True(BoundaryWitness.admit changed |> Result.isError)

    [<Theory>]
    [<InlineData("reference")>]
    [<InlineData("binding-value")>]
    member _.``Executable uses cannot borrow an external placeholder body`` useKind =
        let graph = BoundaryEmissionFixture.scalar ()
        let projection = BoundaryEmissionFixture.project graph
        let imported = Assert.Single projection.Imports.Values
        let call = Assert.Single projection.Calls.Values
        let _, body = BoundaryDeclarations.lambdaOfBinding graph imported.Binding |> Option.get
        let actual = graph.Nodes[call.Arguments.Head.Actual]
        let changed, useSite =
            match useKind with
            | "reference" ->
                { graph with Nodes = graph.Nodes.Add(actual.Id, { actual with Kind = SemanticKind.VarRef("placeholder", Some body); Children = [] }) }, actual.Id
            | "binding-value" ->
                let outside =
                    { actual with Id = NodeId.fresh(); Kind = SemanticKind.Binding("outside", false, false, None)
                                  Children = [body]; Parent = Some imported.Scope; Metadata = Map.empty }
                let owner = graph.Nodes[imported.Scope]
                let owner =
                    match owner.Kind with
                    | SemanticKind.ModuleDef(name, members) -> { owner with Kind = SemanticKind.ModuleDef(name, members @ [outside.Id]) }
                    | other -> failwithf "Expected exact source module owner, got %A" other
                { graph with Nodes = graph.Nodes.Add(outside.Id, outside).Add(owner.Id, owner) }, outside.Id
            | _ -> failwithf "Unknown executable placeholder use: %s" useKind
        BoundaryEmissionFixture.rejected changed |> ignore
        let settled = Clef.Compiler.Nanopass.BoundarySettlement.normalize changed
        let failures = BoundaryEmissionFixture.rejected settled
        Assert.Contains(failures, fun failure ->
            failure.Occurrence = Some useSite && failure.Participants.Contains body &&
            failure.Reason.Contains "outside its declaration leaf")
        Assert.True(BoundaryWitness.admit changed |> Result.isError)

    [<Fact>]
    member _.``Negative scalar extension preserves the settled meet and rejects an unsigned replacement``() =
        let signed8: NumericRepresentation =
            { Name = "int8"; Capability = "native"; Family = "int"; Bits = 8
              MinMagnitude = "-128"; MaxMagnitude = "127"; Boundary = "wrap" }
        let context =
            { BoundaryEmissionFixture.platform with
                Representations = BoundaryEmissionFixture.platform.Representations.Add(signed8.Name, signed8) }
        let result = BoundaryEmissionFixture.check (Some context)
                         (BoundaryEmissionFixture.declaration + BoundaryEmissionFixture.descriptor +
                          BoundaryEmissionFixture.entry.Replace("combine 11 7", "combine (-11) 7"))
        DimensionalCases.noErrors result
        let graph = result.Graph
        let projection = BoundaryEmissionFixture.project graph
        let call = Assert.Single projection.Calls.Values
        let signed = call.Arguments |> List.choose _.Adaptation |> List.filter (fun meet -> meet.Adapt = MeetKind.ExtendSigned) |> Assert.Single
        Assert.Equal(8, signed.From)
        Assert.Equal(32, signed.To)
        Assert.Contains(signed, graph.Codata.Value.Meets[call.Site])
        let changedMeets = graph.Codata.Value.Meets[call.Site] |> List.map (fun meet ->
            if meet = signed then { meet with Adapt = MeetKind.ExtendUnsigned } else meet)
        let changed =
            { graph with Codata = lazy { graph.Codata.Value with Meets = graph.Codata.Value.Meets.Add(call.Site, changedMeets) } }
        BoundaryEmissionFixture.rejected changed |> ignore
        Assert.True(BoundaryWitness.admit changed |> Result.isError)

    [<Fact>]
    member _.``Unsigned foreign result retains the source selected unsigned representation``() =
        let graph = BoundaryEmissionFixture.checkedGraph
                        (BoundaryEmissionFixture.declaration +
                         BoundaryEmissionFixture.descriptor.Replace("ReturnType = Integer (Signed, 32)", "ReturnType = Integer (Unsigned, 32)") +
                         BoundaryEmissionFixture.entry)
        let projection = BoundaryEmissionFixture.project graph
        let imported = Assert.Single projection.Imports.Values
        let call = Assert.Single projection.Calls.Values
        Assert.Equal(Some(BoundaryScalar.Integer(32, false)), imported.Result)
        Assert.Equal(imported.Result, call.Result)
        Assert.Equal(Some(ValueRange.unsignedOf 32), graph.Nodes[call.Site].ValueRange)
        let selected = Clef.Compiler.PSGSaturation.SemanticGraph.RangeAnalysis.selectedRepresentation graph call.Site |> Option.get
        Assert.Equal("uint32", selected.Name)
        Assert.Equal("uint", selected.Family)
        Assert.Equal(32, selected.Bits)
        Assert.True call.ResultAdaptation.IsNone

    [<Fact>]
    member _.``Declared foreign return range rejects narrowing justified only by a changed call range``() =
        let unsigned8: NumericRepresentation =
            { Name = "uint8"; Capability = "native"; Family = "uint"; Bits = 8
              MinMagnitude = "0"; MaxMagnitude = "255"; Boundary = "wrap" }
        let context =
            { BoundaryEmissionFixture.platform with
                Representations = BoundaryEmissionFixture.platform.Representations.Add(unsigned8.Name, unsigned8) }
        let result = BoundaryEmissionFixture.check (Some context)
                         (BoundaryEmissionFixture.declaration + BoundaryEmissionFixture.descriptor +
                          "\n[<EntryPoint>]\nlet main _ = if combine 11 7 = 0 then 0 else 1\n")
        DimensionalCases.noErrors result
        let graph = result.Graph
        let projection = BoundaryEmissionFixture.project graph
        let call = Assert.Single projection.Calls.Values
        let site = graph.Nodes[call.Site]
        Assert.Equal(Some(BoundaryScalar.Integer(32, true)), call.Result)
        Assert.True call.ResultAdaptation.IsNone
        // This deliberately stale consumer range cannot replace the declared
        // signed 32-bit return's proof premises with an unsigned byte range.
        let narrowed = { site with ValueRange = Some(ValueRange.Bounded(0I, 255I)) }
        let truncation: Meet = { Consumer = site.Id; Operand = site.Id; From = 32; To = 8; Adapt = MeetKind.Truncate }
        let meets = (graph.Codata.Value.Meets.TryFind site.Id |> Option.defaultValue []) @ [truncation]
        let changed =
            { graph with Nodes = graph.Nodes.Add(site.Id, narrowed)
                         Codata = lazy { graph.Codata.Value with Meets = graph.Codata.Value.Meets.Add(site.Id, meets) } }
        Assert.Equal(Some 8, Clef.Compiler.PSGSaturation.SemanticGraph.RangeAnalysis.heldWidth changed site.Id)
        BoundaryEmissionFixture.rejected changed |> ignore
        Assert.True(BoundaryWitness.admit changed |> Result.isError)

    [<Theory>]
    [<InlineData("void")>]
    [<InlineData("status-result")>]
    [<InlineData("status-discarded")>]
    [<InlineData("status-bound")>]
    [<InlineData("status-caller")>]
    member _.``Owned nullable release publishes its declared Void or signed32 status result`` (shape: string) =
        let status, result = BoundaryEmissionFixture.releaseApplication shape
        Assert.False(Clef.Compiler.Project.ProjectChecker.hasErrors result,
                     String.concat "\n" (Clef.Compiler.Project.ProjectChecker.getErrorMessages result))
        let graph = result.CheckResult.Graph
        let projection = BoundaryEmissionFixture.project graph
        let resource =
            (BoundaryDeclarations.readDescriptors graph).Resources
            |> List.filter (fun row -> row.Contract.Hypothesis.Identity = "fixture-stream-First")
            |> Assert.Single
        let expected = if status then Some(BoundaryScalar.Integer(32, true)) else None
        let handleAbi = BoundaryScalar.ResourceHandle(resource.Quote, false)
        let released = projection.Imports.Values |> Seq.filter (fun import -> import.Binding = resource.Release.Binding) |> Assert.Single
        Assert.Equal(expected, released.Result)
        Assert.Equal<(NodeId * BoundaryScalar) list>([resource.ReleaseFormal, handleAbi], released.Parameters)
        let release = projection.Calls.Values |> Seq.filter (fun call -> call.Import = released.Identity) |> Assert.Single
        Assert.Equal(expected, release.Result)
        Assert.True release.ResultAdaptation.IsNone
        let operand = Assert.Single release.Arguments
        Assert.Equal(handleAbi, operand.Abi)
        Assert.Equal(resource.ReleaseFormal, operand.Formal)
        // The cleanup account is attached to the handle operand for both results.
        let cleanupId, cleanupInfo, cleanup = BoundaryEmissionFixture.cleanupClaims graph |> Assert.Single
        Assert.Equal(resource.Quote, cleanup.Declaration)
        Assert.Equal(resource.Release.Binding, cleanup.Release)
        match release.Resource with
        | Some(BoundaryResourceUse.ReleaseOwned account) ->
            Assert.Equal(resource.Quote, account.Declaration)
            Assert.Equal(cleanup.Acquisition, account.Acquisition)
            Assert.Equal(cleanupId, account.Cleanup)
        | other -> failwithf "The release call has no cleanup account: %A" other
        Assert.Equal<(NodeId * NodeId) list>([operand.Actual, resource.Release.Binding], BoundaryEmissionFixture.releaseEvents cleanup)
        Assert.Contains(cleanup.Points, fun point ->
            point.Site = release.Site && point.Port = EvaluationPort.Exit &&
            point.Event = Some(ResourceFlowEvent.Release(operand.Actual, resource.Release.Binding)))
        let site = graph.Nodes[release.Site]
        if status then
            // The status is an ordinary declared integer result: the full signed
            // 32-bit range, a source-selected 32-bit representation and the numeric
            // owner's ABI account.
            Assert.Equal(Some(ValueRange.twosComplement 32), site.ValueRange)
            let selected = Clef.Compiler.PSGSaturation.SemanticGraph.RangeAnalysis.selectedRepresentation graph release.Site |> Option.get
            Assert.Equal("int", selected.Family)
            Assert.Equal(32, selected.Bits)
            let numeric =
                Clef.Compiler.PSGSaturation.SemanticGraph.NumericPublication.project graph
                |> Result.defaultWith (fun failures -> failwithf "Missing numeric projection: %A" failures)
            let account = numeric.ForeignResultUses |> List.filter (fun account -> account.Application.Call = release.Site) |> Assert.Single
            Assert.Equal(resource.Release.Binding, account.Application.Declaration)
            Assert.Equal<ForeignResultProofRole list>([ForeignResultProofRole.AbiNarrowing], account.Claims |> List.map fst)
        else
            Assert.Equal(Some NTUKind.NTUunit, Types.tryGetNTUKind site.Type)
        match Clef.Compiler.Nanopass.ObligationDischarge.discharge [cleanupInfo] with
        | Ok receipt -> Assert.Equal("unsat", (Assert.Single receipt.Evidence).Verdict)
        | Error reason -> failwithf "The single-release cleanup obligation was not discharged: %s" reason
        let revision =
            Clef.Compiler.Project.ProjectChecker.publish result
            |> Result.defaultWith (fun reason -> failwithf "The release application could not publish: %s" reason)
        let publicId = Clef.Compiler.Baker.Ingredients.PublishedFactRows.nodeId
        Assert.Equal(Clef.Compiler.Baker.Ingredients.PublishedFactRows.mapBoundaryImport released,
                     revision.Emission.Boundary.Imports[publicId released.Identity])
        let published = revision.Emission.Boundary.Calls[publicId release.Site]
        Assert.Equal((if status then Some(Fidelity.PSG.BoundaryScalar.Integer(32, true)) else None), published.Result)
        Assert.Equal(Fidelity.PSG.BoundaryScalar.ResourceHandle(publicId resource.Quote, false), (Assert.Single published.Arguments).Abi)

    // Fidelity.PSG owns the published-contract check. Its
    // Emission.Boundary.ResourceDeclarations.Signature rule reads the release
    // descriptor's ReturnType from the published declaration facts.
    [<Theory>]
    [<InlineData("void")>]
    [<InlineData("status-result")>]
    member _.``Published owned nullable release revision passes the Fidelity.PSG integrity check`` (shape: string) =
        let _, result = BoundaryEmissionFixture.releaseApplication shape
        let revision =
            Clef.Compiler.Project.ProjectChecker.publish result
            |> Result.defaultWith (fun reason -> failwithf "The release application could not publish: %s" reason)
        Assert.Empty(Fidelity.PSG.Integrity.check revision)

    [<Theory>]
    [<InlineData("int", "Integer (Signed, 64)")>]
    [<InlineData("int", "Integer (Signed, 16)")>]
    [<InlineData("int", "Integer (Unsigned, 32)")>]
    [<InlineData("bool", "Bool")>]
    [<InlineData("int", "Pointer 64")>]
    member _.``A release result other than Void or signed32 is a ResourceDescriptor error`` (releaseResult: string, releaseReturn: string) =
        let result =
            BoundaryEmissionFixture.resourceApplication
                (BoundaryEmissionFixture.resourceSource releaseResult releaseReturn)
                (BoundaryEmissionFixture.statusMain "    | Some handle -> BoundaryFixture.closeStreamFirst handle; 0\n")
        let graph = result.CheckResult.Graph
        let reason = "A ResourceDescriptor requires matching nullable CHandle return and unary nonnullable same-handle release declaring a Void or signed 32-bit integer result, with identical declared pointer widths."
        let declared = BoundaryDeclarations.readDescriptors graph
        Assert.Empty declared.Resources
        Assert.Equal(2, declared.Findings |> List.filter (fun finding -> finding.Message = reason) |> List.length)
        Assert.True(Clef.Compiler.Project.ProjectChecker.hasErrors result)
        Assert.True(
            result.CheckResult.Diagnostics |> List.exists (fun diagnostic ->
                diagnostic.Code = "CCS8403" && diagnostic.Message = "Source settlement is required before witnessing: BoundaryEmission: " + reason),
            BoundaryEmissionFixture.diagnosticText result.CheckResult.Diagnostics)
        Assert.True(BoundaryWitness.admit graph |> Result.isError)

    [<Theory>]
    [<InlineData("reference")>]
    [<InlineData("width")>]
    [<InlineData("handle")>]
    member _.``A signed32 status release still requires a by-value same-width same-handle parameter`` (defect: string) =
        let replace (before: string) (after: string) (source: string) =
            let changed = source.Replace(before, after)
            if changed = source then failwithf "Missing status release fixture token: %s" before
            changed
        let edit =
            match defect with
            | "reference" -> replace "Name = \"handle\"; Type = Pointer 64; PassBy = Value" "Name = \"handle\"; Type = Pointer 64; PassBy = Reference"
            | "width" -> replace "Name = \"handle\"; Type = Pointer 64" "Name = \"handle\"; Type = Pointer 32"
            | "handle" ->
                replace "type ResourceDescriptor = {" "type OtherStream = private | OpaqueOtherStream\ntype ResourceDescriptor = {"
                >> replace "(handle: CHandle<unit>) : int" "(handle: CHandle<OtherStream>) : int"
            | _ -> failwithf "Unknown release parameter defect: %s" defect
        let result =
            BoundaryEmissionFixture.resourceApplication
                (edit (BoundaryEmissionFixture.resourceSource "int" "Integer (Signed, 32)"))
                (BoundaryEmissionFixture.statusMain "    | Some handle -> 0\n")
        let graph = result.CheckResult.Graph
        let reason = "A ResourceDescriptor requires matching nullable CHandle return and unary nonnullable same-handle release declaring a Void or signed 32-bit integer result, with identical declared pointer widths."
        let declared = BoundaryDeclarations.readDescriptors graph
        Assert.Empty declared.Resources
        Assert.Equal(2, declared.Findings |> List.filter (fun finding -> finding.Message = reason) |> List.length)
        Assert.True(Clef.Compiler.Project.ProjectChecker.hasErrors result)
        Assert.True(
            result.CheckResult.Diagnostics |> List.exists (fun diagnostic ->
                diagnostic.Code = "CCS8403" && diagnostic.Message = "Source settlement is required before witnessing: BoundaryEmission: " + reason),
            BoundaryEmissionFixture.diagnosticText result.CheckResult.Diagnostics)
        Assert.True(BoundaryWitness.admit graph |> Result.isError)

    [<Theory>]
    [<InlineData("void", "missing")>]
    [<InlineData("status", "missing")>]
    [<InlineData("void", "repeated")>]
    [<InlineData("status", "repeated")>]
    [<InlineData("void", "wrong")>]
    [<InlineData("status", "wrong")>]
    member _.``Missing repeated and wrong releases fail for Void and signed32 status releases alike`` (release: string, defect: string) =
        let status = release = "status"
        let source =
            if status then BoundaryEmissionFixture.resourceSource "int" "Integer (Signed, 32)"
            else BoundaryEmissionFixture.resourceSource "unit" "Void"
        let arm =
            match defect, status with
            | "missing", _ -> "    | Some handle -> 0\n"
            | "repeated", true ->
                "    | Some handle -> BoundaryFixture.closeStreamFirst handle; BoundaryFixture.closeStreamFirst handle\n"
            | "repeated", false -> "    | Some handle -> BoundaryFixture.closeStreamFirst handle; BoundaryFixture.closeStreamFirst handle; 0\n"
            | "wrong", true -> "    | Some handle -> BoundaryFixture.closeStreamSecond handle\n"
            | "wrong", false -> "    | Some handle -> BoundaryFixture.closeStreamSecond handle; 0\n"
            | _ -> failwithf "Unknown release defect: %s" defect
        let result = BoundaryEmissionFixture.resourceApplication source (BoundaryEmissionFixture.statusMain arm)
        let graph = result.CheckResult.Graph
        let hasErrors = Clef.Compiler.Project.ProjectChecker.hasErrors result
        let diagnostics = BoundaryEmissionFixture.diagnosticText result.CheckResult.Diagnostics
        let claims = BoundaryEmissionFixture.cleanupClaims graph
        let resources = (BoundaryDeclarations.readDescriptors graph).Resources
        let first = resources |> List.filter (fun row -> row.Contract.Hypothesis.Identity = "fixture-stream-First") |> Assert.Single
        let second = resources |> List.filter (fun row -> row.Contract.Hypothesis.Identity = "fixture-stream-Second") |> Assert.Single
        let incomplete = "The finite resource cleanup profile is incomplete: the cleanup graph structure or event census is inconsistent."
        match defect with
        | "missing" ->
            // The source check has no error; the cleanup obligation has no
            // release event and the solver finds a counterexample.
            Assert.False(hasErrors, diagnostics)
            let _, info, cleanup = Assert.Single claims
            Assert.Empty(BoundaryEmissionFixture.releaseEvents cleanup)
            match Clef.Compiler.Nanopass.ObligationDischarge.discharge [info] with
            | Ok _ -> failwith "A cleanup obligation without a release was discharged."
            | Error reason -> Assert.Equal(sprintf "Obligation '%s' (%s) was not discharged: solver returned 'sat'" info.Id info.Source, reason)
        | "wrong" ->
            // The other resource's release is recorded as the event; the
            // cleanup profile is inconsistent and the check fails with CCS8403.
            let _, info, cleanup = Assert.Single claims
            Assert.Equal(first.Release.Binding, cleanup.Release)
            Assert.Equal<NodeId list>([second.Release.Binding], BoundaryEmissionFixture.releaseEvents cleanup |> List.map snd)
            Assert.True(hasErrors, diagnostics)
            Assert.True(
                result.CheckResult.Diagnostics |> List.exists (fun diagnostic ->
                    diagnostic.Code = "CCS8403" && diagnostic.Message.EndsWith(incomplete, System.StringComparison.Ordinal)),
                diagnostics)
            match Clef.Compiler.Nanopass.ObligationDischarge.discharge [info] with
            | Ok _ -> failwith "A cleanup obligation with another resource's release was discharged."
            | Error reason -> Assert.Equal(sprintf "Required obligations have unavailable premises: '%s' (%s): %s" info.Id info.Source incomplete, reason)
        | "repeated" ->
            // The source check has no error; both release events are recorded
            // and the solver finds a counterexample.
            Assert.False(hasErrors, diagnostics)
            let _, info, cleanup = Assert.Single claims
            let events = BoundaryEmissionFixture.releaseEvents cleanup
            Assert.Equal(2, events.Length)
            Assert.All(events, fun (_, binding) -> Assert.Equal(first.Release.Binding, binding))
            match Clef.Compiler.Nanopass.ObligationDischarge.discharge [info] with
            | Ok _ -> failwith "A cleanup obligation with two releases of one handle was discharged."
            | Error reason -> Assert.Equal(sprintf "Obligation '%s' (%s) was not discharged: solver returned 'sat'" info.Id info.Source, reason)
        | _ -> failwithf "Unknown release defect: %s" defect

    [<Theory>]
    [<InlineData("int", "consume 7")>]
    [<InlineData("CHandle<unit>", "let pointer = FnPtr.ofFunction forward in 0")>]
    [<InlineData("int array", "consume (Array.zeroCreate 4)")>]
    member _.``A by-value pointer parameter without a declared adapter fails with CCS8403`` (formal: string, entry: string) =
        let body =
            """
[<FidelityExtern("c", "consume")>]
let consume (value: @FORMAL@) : int = NativeDefault.zeroed ()
let consumeDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "consume"; Parameters = [| { Name = "value"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let forward (value: @FORMAL@) : int = consume value
[<EntryPoint>]
let main _ = @ENTRY@
"""
                .Replace("@FORMAL@", formal).Replace("@ENTRY@", entry)
        let result = BoundaryEmissionFixture.check (Some BoundaryEmissionFixture.platform) body
        let reason = "A boundary parameter has no admitted integer or boolean declaration; pointer and aggregate values require a source-settled adapter."
        let failures = BoundaryEmissionFixture.rejected result.Graph
        let binding = BoundaryEmissionFixture.binding "consume" result.Graph
        Assert.Contains(failures, fun failure -> failure.Reason = "BoundaryEmission: " + reason && failure.Participants.Contains binding.Id)
        Assert.True(
            result.Diagnostics |> List.exists (fun diagnostic ->
                diagnostic.Code = "CCS8403" && diagnostic.Message = "Source settlement is required before witnessing: BoundaryEmission: " + reason),
            BoundaryEmissionFixture.diagnosticText result.Diagnostics)
        Assert.True(BoundaryWitness.admit result.Graph |> Result.isError)

    static member private B1bCheck(name: string, source: string, ?prelude: (string * string) list) =
        let authority =
            SourcePlatformFixture.authority
                .Replace("Runtime = \"freestanding\"", "Runtime = \"libc\"")
                .Replace("Spaces = [| rodata |]", "Spaces = [| rodata; { Name = \"stack\"; Kind = \"stack\"; Capacity = 1048576; Alignment = 16; Granularity = 16; Growth = \"fixed\"; Access = \"rw\"; Base = None } |]")
        let root = System.IO.Path.GetFullPath(System.IO.Path.Combine(__SOURCE_DIRECTORY__, "../../artifacts/scratch/step-b1b-projects", System.Guid.NewGuid().ToString("N")))
        System.IO.Directory.CreateDirectory root |> ignore
        try
            let write file (text: string) = System.IO.File.WriteAllText(System.IO.Path.Combine(root, file), text)
            let extra = defaultArg prelude []
            for fileName, content in extra do
                write fileName content
            let appSources =
                (extra |> List.map fst) @ [ name ]
                |> List.map (sprintf "\"%s\"")
                |> String.concat ", "
            write "Platform.clef" authority
            write name ("module BoundaryFixture\n" + source)
            write "Platform.fidproj" "[package]\nname = \"Platform\"\n[compilation]\ntarget = \"cpu\"\n[build]\noutput_kind = \"library\"\nsources = [\"Platform.clef\"]\n[platform]\nruntime_model = \"libc\"\ndescription = \"WriteAuthority.description\"\n"
            write "App.fidproj" ($"[package]\nname = \"App\"\n[compilation]\ntarget = \"cpu\"\nmemory_model = \"stack_only\"\n[build]\noutput_kind = \"executable\"\nsources = [{appSources}]\n[dependencies]\nplatform = {{ path = \"Platform.fidproj\" }}\n[link]\nlibraries = [\"c\"]\n")
            let res =
                Clef.Compiler.Project.ProjectChecker.checkProject (System.IO.Path.Combine(root, "App.fidproj"))
                |> Result.defaultWith (fun failures -> failwithf "%A" failures)
            if not res.ParseErrors.IsEmpty then failwithf "Parse errors in %s: %A" name res.ParseErrors
            res.CheckResult
        finally
            if System.IO.Directory.Exists root then
                try System.IO.Directory.Delete(root, true) with _ -> ()

    [<Fact>]
    member _.``Step B1b readonly explicit-count buffer emits zero-copy and satisfies PSG integrity``() =
        let source = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type EntrySentinel = EntrySentinel of string * int
type PassBy = Value | Reference | ReadOnlyReference | Fixed of EntrySentinel
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }

[<FidelityExtern("c", "digest_bytes")>]
let digestBytes (handle: int) (data: int array) (len: int) : int = NativeDefault.zeroed ()
let digestBytesDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "digest_bytes"
    Parameters = [|
        { Name = "handle"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "data"; Type = Integer (Unsigned, 8); PassBy = ReadOnlyReference }
        { Name = "len"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "destructor"; Type = Pointer 64; PassBy = Fixed (EntrySentinel ("SQLITE_TRANSIENT", -1)) } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let digestBytesReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.digestBytes"; Parameter = 1
    Extent = ExplicitCount 2; Content = RawBytes; Retention = DuringCall
    Hypothesis = { Identity = "test.digest.ro"; Version = "1"; Source = "b1b-ro" } } @>

[<EntryPoint>]
let main _ =
    let payload = Array.zeroCreate 4
    if digestBytes 7 payload 4 = 0 then 0 else 1
"""
        let result = BoundaryEmissionCases.B1bCheck("b1b-ro.clef", source)
        DimensionalCases.noErrors result
        let projection = BoundaryEmissionFixture.project result.Graph
        let roDecl = Assert.Single projection.ReadOnlyBufferDeclarations.Values
        let imported = Assert.Single projection.Imports.Values
        Assert.Equal<(int * string * int * BoundaryFixedType) list>(
            [3, "SQLITE_TRANSIENT", -1, BoundaryFixedType.EntryPointer 64], imported.FixedSentinels)
        Assert.Equal(1, roDecl.Parameter)
        Assert.Equal(Some 2, roDecl.CountParameter)
        let roUse = Assert.Single projection.ReadOnlyBufferUses.Values
        Assert.Equal(0, roUse.Copies)
        let revision =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish result.Graph
            |> Result.defaultWith (sprintf "%A" >> failwith)
        Assert.Empty(Fidelity.PSG.Integrity.check revision)

    [<Fact>]
    member _.``Step B1b readonly buffer rejects explicit-count overflow with CCS8424 and mutation alias with CCS8426``() =
        let mkSource mutateCall =
            let head = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }

[<FidelityExtern("c", "digest_check")>]
let digestCheck (data: int array) (len: int) : int = NativeDefault.zeroed ()
let digestCheckDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "digest_check"
    Parameters = [| { Name = "data"; Type = Integer (Unsigned, 8); PassBy = ReadOnlyReference }; { Name = "len"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let digestCheckReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.digestCheck"; Parameter = 0
    Extent = ExplicitCount 1; Content = RawBytes; Retention = DuringCall
    Hypothesis = { Identity = "test.digest.check"; Version = "1"; Source = "b1b-ro-neg" } } @>

[<EntryPoint>]
let main _ =
    let payload = [| 1; 2; 3 |]
"""
            head + mutateCall
        let run call =
            let res = BoundaryEmissionCases.B1bCheck("b1b-ro-neg.clef", mkSource call)
            BoundaryEmissionFixture.rejected res.Graph
        let overflowFailures = run "    if digestCheck payload 5 = 0 then 0 else 1\n"
        Assert.Contains(overflowFailures, fun f -> f.Reason.Contains "CCS8424:")
        let aliasSource = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type EntrySentinel = EntrySentinel of string * int
type PassBy = Value | Reference | ReadOnlyReference | Fixed of EntrySentinel
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ResourceRelease = { Binding: string; Parameter: int }
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = { Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }

[<FidelityExtern("c", "stmt_create_alias")>]
let createStmt (k: int) : option<CHandle<unit>> = NativeDefault.zeroed ()
let createStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_create_alias"; Parameters = [| { Name = "k"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let createStmtResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 })
    Hypothesis = { Identity = "test.stmt.alias"; Version = "1"; Source = "b1b-ro-alias" } } @>

[<FidelityExtern("c", "stmt_finalize_alias")>]
let finalizeStmt (stmt: CHandle<unit>) : unit = NativeDefault.zeroed ()
let finalizeStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_finalize_alias"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "stmt_bind_alias")>]
let bindStatic (stmt: CHandle<unit>) (idx: int) (data: int array) (len: int) : int = NativeDefault.zeroed ()
let bindStaticDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_bind_alias"
    Parameters = [|
        { Name = "stmt"; Type = Pointer 64; PassBy = Value }
        { Name = "idx"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "data"; Type = Integer (Unsigned, 8); PassBy = ReadOnlyReference }
        { Name = "len"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "dtor"; Type = Pointer 64; PassBy = Fixed (EntrySentinel ("SQLITE_STATIC", 0)) } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let bindStaticReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.bindStatic"; Parameter = 2
    Extent = ExplicitCount 3; Content = RawBytes
    Retention = RetainedUntil (0, [| OwnerRelease { Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 } |])
    Hypothesis = { Identity = "test.bind.alias"; Version = "1"; Source = "b1b-ro-alias" } } @>

let runTest () : int =
    match createStmt 1 with
    | None -> 1
    | Some s ->
        let payload = [| 9; 8 |]
        let rc = bindStatic s 1 payload 2
        payload[0] <- 7
        finalizeStmt s
        rc

[<EntryPoint>]
let main _ = if runTest () = 0 then 0 else 1
"""
        let aliasRes = BoundaryEmissionCases.B1bCheck("b1b-ro-alias.clef", aliasSource)
        let aliasFailures = BoundaryEmissionFixture.rejected aliasRes.Graph
        Assert.Contains(aliasFailures, fun f -> f.Reason.Contains "CCS8426:")

    [<Fact>]
    member _.``Step B1b uncounted NUL-terminated static path borrows static pool and rejects interior NUL``() =
        let mkSource pathExpr =
            let head = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }

[<FidelityExtern("c", "open_path")>]
let openPath (path: string) : int = NativeDefault.zeroed ()
let openPathDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "open_path"; Parameters = [| { Name = "path"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let openPathReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.openPath"; Parameter = 0
    Extent = UncountedNulTerminated; Content = Utf8Text; Retention = DuringCall
    Hypothesis = { Identity = "test.open.path"; Version = "1"; Source = "b1b-nul" } } @>

[<EntryPoint>]
let main _ = if openPath """
            head + pathExpr + " = 0 then 0 else 1\n"
        let okRes = BoundaryEmissionCases.B1bCheck("b1b-nul.clef", mkSource "\"/tmp/test.db\"")
        DimensionalCases.noErrors okRes
        let projection = BoundaryEmissionFixture.project okRes.Graph
        let roUse = Assert.Single projection.ReadOnlyBufferUses.Values
        Assert.Equal(0, roUse.Copies)
        match roUse.Crossing with
        | BoundaryReadOnlyBufferCrossing.StaticImageNulBorrowed _ -> ()
        | other -> failwithf "Expected StaticImageNulBorrowed, got %A" other
        let revision =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish okRes.Graph
            |> Result.defaultWith (sprintf "%A" >> failwith)
        Assert.Empty(Fidelity.PSG.Integrity.check revision)
        let badRes = BoundaryEmissionCases.B1bCheck("b1b-nul-bad.clef", mkSource "\"bad\\u0000path\"")
        let badFailures = BoundaryEmissionFixture.rejected badRes.Graph
        Assert.Contains(badFailures, fun f -> f.Reason.Contains "CCS8424:")

    [<Fact>]
    member _.``Step B1b retained buffer requires owner retirement and rejects non-retiring reset``() =
        let mkSource trailer =
            let head = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type EntrySentinel = EntrySentinel of string * int
type PassBy = Value | Reference | ReadOnlyReference | Fixed of EntrySentinel
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ResourceRelease = { Binding: string; Parameter: int }
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = { Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }

[<FidelityExtern("c", "stmt_create")>]
let createStmt (k: int) : option<CHandle<unit>> = NativeDefault.zeroed ()
let createStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_create"; Parameters = [| { Name = "k"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let createStmtResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 })
    Hypothesis = { Identity = "test.stmt"; Version = "1"; Source = "b1b-ret" } } @>

[<FidelityExtern("c", "stmt_reset")>]
let resetStmt (stmt: CHandle<unit>) : int = NativeDefault.zeroed ()
let resetStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_reset"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>

[<FidelityExtern("c", "stmt_finalize")>]
let finalizeStmt (stmt: CHandle<unit>) : unit = NativeDefault.zeroed ()
let finalizeStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_finalize"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "stmt_bind_static")>]
let bindStatic (stmt: CHandle<unit>) (idx: int) (data: int array) (len: int) : int = NativeDefault.zeroed ()
let bindStaticDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_bind_static"
    Parameters = [|
        { Name = "stmt"; Type = Pointer 64; PassBy = Value }
        { Name = "idx"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "data"; Type = Integer (Unsigned, 8); PassBy = ReadOnlyReference }
        { Name = "len"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "dtor"; Type = Pointer 64; PassBy = Fixed (EntrySentinel ("SQLITE_STATIC", 0)) } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let bindStaticReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.bindStatic"; Parameter = 2
    Extent = ExplicitCount 3; Content = RawBytes
    Retention = RetainedUntil (0, [| OwnerRelease { Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 } |])
    Hypothesis = { Identity = "test.bind.static"; Version = "1"; Source = "b1b-ret" } } @>

let runTest () : int =
    match createStmt 1 with
    | None -> 1
    | Some s ->
        let buf = [| 9; 8 |]
        let rc = bindStatic s 1 buf 2
"""
            head + trailer
        let okSource = mkSource "        let rc2 = resetStmt s\n        finalizeStmt s\n        rc + rc2\n\n[<EntryPoint>]\nlet main _ = if runTest () = 0 then 0 else 1\n"
        let okRes = BoundaryEmissionCases.B1bCheck("b1b-ret.clef", okSource)
        DimensionalCases.noErrors okRes
        let proj = BoundaryEmissionFixture.project okRes.Graph
        let roUse = Assert.Single proj.ReadOnlyBufferUses.Values
        Assert.NotEmpty roUse.Retirements
        let revision =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish okRes.Graph
            |> Result.defaultWith (sprintf "%A" >> failwith)
        Assert.Empty(Fidelity.PSG.Integrity.check revision)
        let noFinalize = mkSource "        let rc2 = resetStmt s\n        rc + rc2\n\n[<EntryPoint>]\nlet main _ = if runTest () = 0 then 0 else 1\n"
        let badRes = BoundaryEmissionCases.B1bCheck("b1b-ret-bad.clef", noFinalize)
        let badFailures = BoundaryEmissionFixture.rejected badRes.Graph
        Assert.Contains(badFailures, fun f -> f.Reason.Contains "CCS8425:")

    [<Fact>]
    member _.``Step B1b BufferAbsenceContract converts Option None and Some cleanly and rejects missing contract``() =
        let barePrelude =
            [ "BAREWireDescriptors.clef",
              "namespace BAREWire.Descriptors\n"
              + "type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }\n"
              + "type BufferAbsenceContract = { Binding: string; Parameter: int; Hypothesis: ExternalExecutionHypothesis }\n" ]
        let mkSource includeContract =
            let contractDecl =
                if includeContract then
                    """
let sendOptBufferAbsenceDescriptor: Expr<BAREWire.Descriptors.BufferAbsenceContract> = <@ {
    BAREWire.Descriptors.BufferAbsenceContract.Binding = "BoundaryFixture.sendOpt"; Parameter = 0
    Hypothesis = { BAREWire.Descriptors.ExternalExecutionHypothesis.Identity = "test.abs"; Version = "1"; Source = "b1b-abs" } } @>
"""
                else ""
            let decls = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }

[<FidelityExtern("c", "send_opt")>]
let sendOpt (buf: option<string>) (len: int) : int = NativeDefault.zeroed ()
let sendOptDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "send_opt"
    Parameters = [| { Name = "buf"; Type = Pointer 64; PassBy = Value }; { Name = "len"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let sendOptReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.sendOpt"; Parameter = 0
    Extent = ExplicitCount 1; Content = RawBytes; Retention = DuringCall
    Hypothesis = { Identity = "test.send.ro"; Version = "1"; Source = "b1b-abs" } } @>
"""
            let entry = """
[<EntryPoint>]
let main _ =
    let a = sendOpt None 0
    let b = sendOpt (Some "ab") 2
    if a + b = 0 then 0 else 1
"""
            decls + contractDecl + entry
        let okRes = BoundaryEmissionCases.B1bCheck("b1b-abs.clef", mkSource true, barePrelude)
        DimensionalCases.noErrors okRes
        let proj = BoundaryEmissionFixture.project okRes.Graph
        Assert.NotEmpty proj.BufferAbsences
        let revision =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish okRes.Graph
            |> Result.defaultWith (sprintf "%A" >> failwith)
        Assert.Empty(Fidelity.PSG.Integrity.check revision)
        let badRes = BoundaryEmissionCases.B1bCheck("b1b-abs-bad.clef", mkSource false, barePrelude)
        let badFailures = BoundaryEmissionFixture.rejected badRes.Graph
        Assert.Contains(badFailures, fun f -> f.Reason.Contains "CCS8427:")

    [<Fact>]
    member _.``Step B1b BorrowedResultViewDescriptor validates companion extent and rejects read past invalidation``() =
        let mkSource useAfterInvalidate =
            let body =
                if useAfterInvalidate then
                    """
        let v = colText s 0
        finalizeStmt s
        readView v 0
"""
                else
                    """
        let col = 0
        let v = colText s col
        let n = colBytes s col
        let r = readView v n
        finalizeStmt s
        r
"""
            let head = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ResourceRelease = { Binding: string; Parameter: int }
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = { Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }
type BorrowedContent = | Utf8Text | RawBytes
type BorrowedExtent = NulTerminated | CompanionCall of string * int array
type OwnerInvalidationCall = { Binding: string; Parameter: int }
type BorrowInvalidation = AnyOwnerCall | OwnerCall of OwnerInvalidationCall
type BorrowedResultViewDescriptor = { Binding: string; Content: BorrowedContent; Extent: BorrowedExtent; Owner: int; InvalidatedBy: BorrowInvalidation array; Hypothesis: ExternalExecutionHypothesis }
type StmtHandle = | StmtHandle

[<FidelityExtern("c", "stmt_create2")>]
let createStmt (k: int) : option<CHandle<StmtHandle>> = NativeDefault.zeroed ()
let createStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_create2"; Parameters = [| { Name = "k"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let createStmtResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 })
    Hypothesis = { Identity = "test.stmt2"; Version = "1"; Source = "b1b-bv" } } @>

[<FidelityExtern("c", "stmt_finalize2")>]
let finalizeStmt (stmt: CHandle<StmtHandle>) : unit = NativeDefault.zeroed ()
let finalizeStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_finalize2"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "stmt_col_bytes")>]
let colBytes (stmt: CHandle<StmtHandle>) (col: int) : int = NativeDefault.zeroed ()
let colBytesDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_col_bytes"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value }; { Name = "col"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>

[<FidelityExtern("c", "stmt_col_text")>]
let colText (stmt: CHandle<StmtHandle>) (col: int) : option<CHandle<unit>> = NativeDefault.zeroed ()
let colTextDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_col_text"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value }; { Name = "col"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let colTextBorrowedResultViewDescriptor: Expr<BorrowedResultViewDescriptor> = <@ {
    Binding = "BoundaryFixture.colText"; Content = RawBytes
    Extent = CompanionCall ("BoundaryFixture.colBytes", [| 0; 1 |]); Owner = 0
    InvalidatedBy = [| OwnerCall { Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 } |]
    Hypothesis = { Identity = "test.bv"; Version = "1"; Source = "b1b-bv" } } @>

let readView (v: option<CHandle<unit>>) (n: int) : int =
    match v with
    | Some _ -> if n >= 0 then 0 else 1
    | None -> 0

[<EntryPoint>]
let main (argv: string[]) =
    match createStmt 1 with
    | None -> 1
    | Some s ->
"""
            head + body
        let okRes = BoundaryEmissionCases.B1bCheck("b1b-bv.clef", mkSource false)
        DimensionalCases.noErrors okRes
        let proj = BoundaryEmissionFixture.project okRes.Graph
        Assert.NotEmpty proj.BorrowedResultViewDeclarations
        Assert.NotEmpty proj.BorrowedResultViewUses
        let revision =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish okRes.Graph
            |> Result.defaultWith (sprintf "%A" >> failwith)
        Assert.Empty(Fidelity.PSG.Integrity.check revision)
        let badRes = BoundaryEmissionCases.B1bCheck("b1b-bv-bad.clef", mkSource true)
        let aliasSource =
            (mkSource false)
                .Replace("[<EntryPoint>]", "let colTextAlias : CHandle<StmtHandle> -> int -> option<CHandle<unit>> = colText\n\n[<EntryPoint>]")
                .Replace("let v = colText s col", "let v = colTextAlias s col")
        let aliasResult = BoundaryEmissionCases.B1bCheck("b1b-bv-alias.clef", aliasSource)
        DimensionalCases.noErrors aliasResult
        let aliasProjection = BoundaryEmissionFixture.project aliasResult.Graph
        Assert.Equal(proj.BorrowedResultViewUses.Count, aliasProjection.BorrowedResultViewUses.Count)
        let badFailures = BoundaryEmissionFixture.rejected badRes.Graph
        let mutSource =
            (mkSource false).Replace(
                "        let col = 0\n        let v = colText s col",
                "        let mutable col = 0\n        let v = colText s col\n        col <- 1")
        let mutRes = BoundaryEmissionCases.B1bCheck("b1b-bv-mut.clef", mutSource)
        let mutFailures = BoundaryEmissionFixture.rejected mutRes.Graph
        Assert.Contains(mutFailures, fun f -> f.Reason.Contains "CCS8424:")
        Assert.Contains(mutRes.Diagnostics, fun d -> d.Code = "CCS8424")
        let condSource =
            (mkSource false).Replace(
                "        let n = colBytes s col",
                "        let n = if argv.Length > 0 then colBytes s col else 0")
        let condRes = BoundaryEmissionCases.B1bCheck("b1b-bv-cond.clef", condSource)
        let condFailures = BoundaryEmissionFixture.rejected condRes.Graph
        Assert.Contains(condFailures, fun f -> f.Reason.Contains "CCS8424:")
        Assert.Contains(condRes.Diagnostics, fun d -> d.Code = "CCS8424")
        let earlyReadSource =
            (mkSource false).Replace(
                "        let n = colBytes s col\n        let r = readView v n",
                "        let r = readView v 0\n        let n = colBytes s col")
        let earlyRead = BoundaryEmissionCases.B1bCheck("b1b-bv-before-extent.clef", earlyReadSource)
        Assert.Contains(earlyRead.Diagnostics, fun d -> d.Code = "CCS8424")
        Assert.Contains(BoundaryEmissionFixture.rejected earlyRead.Graph, fun f ->
            f.Reason.Contains "companion extent measurement before invalidation")
        Assert.Contains(badFailures, fun f -> f.Reason.Contains "CCS8425:")

    [<Fact>]
    member _.``Step B1b RetainedCallbackDescriptor and CountedEntryArrayDescriptor emit clean PSG``() =
        let mkSource uncontractedCallbackUnit useUndeclared =
            let ctxType = if uncontractedCallbackUnit then "CHandle<unit>" else "CHandle<CtxMarker>"
            let transferCase = if useUndeclared then "Undeclared" else "Borrowed"
            $"""
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void | Entry of string
type EntrySentinel = EntrySentinel of string * int
type PassBy = Value | Reference | ReadOnlyReference | Fixed of EntrySentinel
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = {{ Name: string; Type: TypeRef; PassBy: PassBy }}
type FunctionDescriptor = {{ CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }}
type EntrySignature = {{ Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv }}
type ExternalExecutionHypothesis = {{ Identity: string; Version: string; Source: string }}
type ResourceRelease = {{ Binding: string; Parameter: int }}
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = {{ Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }}
type OwnerReleaseTarget = {{ Binding: string; Parameter: int }}
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type RetainedCallbackDescriptor = {{ Binding: string; Parameter: string; Owner: int; Releases: RetentionRelease array }}
type CountedElement = Text | NullableText | Handle of string | NullableHandle of string
type CountedEntryArrayDescriptor = {{ Binding: string; Parameter: int; Argument: int; CountArgument: int; Element: CountedElement }}
type CallbackInvocationContract = {{ Binding: string; Parameter: int; Signature: EntrySignature; Hypothesis: ExternalExecutionHypothesis; Scope: string }}
type DbMarker = | DbMarker
type CtxMarker = | CtxMarker

[<FidelityExtern("c", "db_open")>]
let dbOpen (k: int) : option<CHandle<DbMarker>> = NativeDefault.zeroed ()
let dbOpenDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "db_open"; Parameters = [| {{ Name = "k"; Type = Integer (Signed, 32); PassBy = Value }} |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>
let dbOpenResourceDescriptor: Expr<ResourceDescriptor> = <@ {{
    Resource = OwnedNullableReturn ({{ Binding = "BoundaryFixture.dbClose"; Parameter = 0 }})
    Hypothesis = {{ Identity = "test.db"; Version = "1"; Source = "b1b-cb" }} }} @>

[<FidelityExtern("c", "db_close")>]
let dbClose (db: CHandle<DbMarker>) : unit = NativeDefault.zeroed ()
let dbCloseDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "db_close"; Parameters = [| {{ Name = "db"; Type = Pointer 64; PassBy = Value }} |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>

[<FidelityExtern("c", "db_create_fn")>]
let createFn (db: CHandle<DbMarker>) (xFunc: FnPtr<{ctxType} -> int -> CHandle<unit> -> unit>) : int = NativeDefault.zeroed ()
let createFnDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "db_create_fn"
    Parameters = [|
        {{ Name = "db"; Type = Pointer 64; PassBy = Value }}
        {{ Name = "eTextRep"; Type = Integer (Signed, 32); PassBy = Fixed (EntrySentinel ("SQLITE_UTF8", 1)) }}
        {{ Name = "xFunc"; Type = Entry "BoundaryFixture.xFuncCallbackInvocationContract"; PassBy = Value }} |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = {transferCase} }} @>

let xFuncScope: Expr<RetainedCallbackDescriptor> = <@ {{
    Binding = "BoundaryFixture.createFn"; Parameter = "xFunc"; Owner = 0
    Releases = [| OwnerRelease {{ Binding = "BoundaryFixture.dbClose"; Parameter = 0 }} |] }} @>

let xFuncCallbackInvocationContract: Expr<CallbackInvocationContract> = <@ {{
    Binding = "BoundaryFixture.createFn"; Parameter = 2
    Signature = {{
        Parameters = [|
            {{ Name = "ctx"; Type = Pointer 64; PassBy = Value }}
            {{ Name = "argc"; Type = Integer (Signed, 32); PassBy = Value }}
            {{ Name = "argv"; Type = Pointer 64; PassBy = Value }} |]
        ReturnType = Void; CallingConvention = CDecl }}
    Hypothesis = {{ Identity = "test.xfunc.inv"; Version = "1"; Source = "b1b-cb" }}
    Scope = "BoundaryFixture.xFuncScope" }} @>
let xFuncCountedEntryArrayDescriptor: Expr<CountedEntryArrayDescriptor> = <@ {{
    Binding = "BoundaryFixture.createFn"; Parameter = 2; Argument = 2; CountArgument = 1; Element = Text }} @>

let handler (_ctx: {ctxType}) (argc: int) (_argv: CHandle<unit>) : unit =
    let a = if argc < 0 then 0 elif argc > 15 then 15 else argc
    if a >= 0 then () else ()

let runTest () : int =
    match dbOpen 1 with
    | None -> 1
    | Some db ->
        let rc = createFn db (FnPtr.ofFunction handler)
        dbClose db
        rc

[<EntryPoint>]
let main _ =
    if runTest () = 0 then 0 else 1
"""
        let okRes = BoundaryEmissionCases.B1bCheck("b1b-cb.clef", mkSource false false)
        DimensionalCases.noErrors okRes
        let proj = BoundaryEmissionFixture.project okRes.Graph
        Assert.NotEmpty proj.CountedEntryArrays
        let revision =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish okRes.Graph
            |> Result.defaultWith (sprintf "%A" >> failwith)
        Assert.Empty(Fidelity.PSG.Integrity.check revision)
        let badRes = BoundaryEmissionCases.B1bCheck("b1b-cb-bad.clef", mkSource true false)
        let badFailures = BoundaryEmissionFixture.rejected badRes.Graph
        Assert.Contains(badFailures, fun f -> f.Reason.Contains "CCS8403:")
        Assert.Contains(badRes.Diagnostics, fun d -> d.Code = "CCS8403")
        let badUndeclaredRes = BoundaryEmissionCases.B1bCheck("b1b-cb-undecl.clef", mkSource true true)
        let badUndeclaredFailures = BoundaryEmissionFixture.rejected badUndeclaredRes.Graph
        Assert.Contains(badUndeclaredFailures, fun f -> f.Reason.Contains "CCS8403:")
        Assert.Contains(badUndeclaredRes.Diagnostics, fun d -> d.Code = "CCS8403")

    [<Fact>]
    member _.``Step B1b alias and extern writes during retained borrow are rejected with CCS8426``() =
        let mkSource useExternWrite =
            let mutStmt =
                if useExternWrite then
                    "        writeBuf alias 2"
                else
                    "        alias[0] <- 7"
            $"""
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type EntrySentinel = EntrySentinel of string * int
type PassBy = Value | Reference | ReadOnlyReference | Fixed of EntrySentinel
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = {{ Name: string; Type: TypeRef; PassBy: PassBy }}
type FunctionDescriptor = {{ CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }}
type ExternalExecutionHypothesis = {{ Identity: string; Version: string; Source: string }}
type ResourceRelease = {{ Binding: string; Parameter: int }}
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = {{ Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }}
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = {{ Binding: string; Parameter: int }}
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = {{ Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }}
type WritableBufferDescriptor = {{ Binding: string; Parameter: int; CountParameter: int; Hypothesis: ExternalExecutionHypothesis }}

[<FidelityExtern("c", "stmt_create_alias")>]
let createStmt (k: int) : option<CHandle<unit>> = NativeDefault.zeroed ()
let createStmtDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_create_alias"; Parameters = [| {{ Name = "k"; Type = Integer (Signed, 32); PassBy = Value }} |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>
let createStmtResourceDescriptor: Expr<ResourceDescriptor> = <@ {{
    Resource = OwnedNullableReturn ({{ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 }})
    Hypothesis = {{ Identity = "test.stmt.alias"; Version = "1"; Source = "b1b-alias" }} }} @>

[<FidelityExtern("c", "stmt_finalize_alias")>]
let finalizeStmt (stmt: CHandle<unit>) : unit = NativeDefault.zeroed ()
let finalizeStmtDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_finalize_alias"; Parameters = [| {{ Name = "stmt"; Type = Pointer 64; PassBy = Value }} |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>

[<FidelityExtern("c", "stmt_write_buf")>]
let writeBuf (data: int array) (len: int) : unit = NativeDefault.zeroed ()
let writeBufDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_write_buf"
    Parameters = [|
        {{ Name = "data"; Type = Integer (Unsigned, 8); PassBy = Reference }}
        {{ Name = "len"; Type = Integer (Signed, 32); PassBy = Value }} |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Borrowed }} @>
let writeBufWritableBufferDescriptor: Expr<WritableBufferDescriptor> = <@ {{
    Binding = "BoundaryFixture.writeBuf"; Parameter = 0; CountParameter = 1
    Hypothesis = {{ Identity = "test.write.alias"; Version = "1"; Source = "b1b-alias" }} }} @>

[<FidelityExtern("c", "stmt_bind_alias")>]
let bindStatic (stmt: CHandle<unit>) (idx: int) (data: int array) (len: int) : int = NativeDefault.zeroed ()
let bindStaticDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_bind_alias"
    Parameters = [|
        {{ Name = "stmt"; Type = Pointer 64; PassBy = Value }}
        {{ Name = "idx"; Type = Integer (Signed, 32); PassBy = Value }}
        {{ Name = "data"; Type = Integer (Unsigned, 8); PassBy = ReadOnlyReference }}
        {{ Name = "len"; Type = Integer (Signed, 32); PassBy = Value }}
        {{ Name = "dtor"; Type = Pointer 64; PassBy = Fixed (EntrySentinel ("SQLITE_STATIC", 0)) }} |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed }} @>
let bindStaticReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {{
    Binding = "BoundaryFixture.bindStatic"; Parameter = 2
    Extent = ExplicitCount 3; Content = RawBytes
    Retention = RetainedUntil (0, [| OwnerRelease {{ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 }} |])
    Hypothesis = {{ Identity = "test.bind.alias"; Version = "1"; Source = "b1b-alias" }} }} @>

let runTest () : int =
    match createStmt 1 with
    | None -> 1
    | Some s ->
        let arr = Array.zeroCreate 2
        let alias = arr
        let rc = bindStatic s 1 arr 2
{mutStmt}
        finalizeStmt s
        rc

[<EntryPoint>]
let main _ = if runTest () = 0 then 0 else 1
"""
        for useExternWrite in [ false; true ] do
            let name = if useExternWrite then "b1b-alias-ext-mut.clef" else "b1b-alias-idx-mut.clef"
            let source = mkSource useExternWrite
            let res = BoundaryEmissionCases.B1bCheck(name, source)
            let failures = BoundaryEmissionFixture.rejected res.Graph
            Assert.Contains(failures, fun f -> f.Reason.Contains "CCS8426:")
            Assert.Contains(res.Diagnostics, fun d -> d.Code = "CCS8426")

    [<Fact>]
    member _.``Step B1b BorrowedResultView rejects match pattern escape and conditional invalidation with CCS8425``() =
        let mkSource patternEscape =
            let body =
                if patternEscape then
                    """
        let v = colText s 0
        match v with
        | Some p ->
            finalizeStmt s
            touchPtr p
        | None -> 1
"""
                else
                    """
        let v = colText s 0
        let r = touchView v
        if r > 0 then finalizeStmt s else ()
        r
"""
            $"""
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = {{ Name: string; Type: TypeRef; PassBy: PassBy }}
type FunctionDescriptor = {{ CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }}
type ExternalExecutionHypothesis = {{ Identity: string; Version: string; Source: string }}
type ResourceRelease = {{ Binding: string; Parameter: int }}
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = {{ Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }}
type BorrowedContent = | Utf8Text | RawBytes
type BorrowedExtent = NulTerminated | CompanionCall of string * int array
type OwnerInvalidationCall = {{ Binding: string; Parameter: int }}
type BorrowInvalidation = AnyOwnerCall | OwnerCall of OwnerInvalidationCall
type BorrowedResultViewDescriptor = {{ Binding: string; Content: BorrowedContent; Extent: BorrowedExtent; Owner: int; InvalidatedBy: BorrowInvalidation array; Hypothesis: ExternalExecutionHypothesis }}
type StmtHandle = | StmtHandle

[<FidelityExtern("c", "stmt_create3")>]
let createStmt (k: int) : option<CHandle<StmtHandle>> = NativeDefault.zeroed ()
let createStmtDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_create3"; Parameters = [| {{ Name = "k"; Type = Integer (Signed, 32); PassBy = Value }} |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>
let createStmtResourceDescriptor: Expr<ResourceDescriptor> = <@ {{
    Resource = OwnedNullableReturn ({{ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 }})
    Hypothesis = {{ Identity = "test.stmt3"; Version = "1"; Source = "b1b-bv-neg" }} }} @>

[<FidelityExtern("c", "stmt_finalize3")>]
let finalizeStmt (stmt: CHandle<StmtHandle>) : unit = NativeDefault.zeroed ()
let finalizeStmtDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_finalize3"; Parameters = [| {{ Name = "stmt"; Type = Pointer 64; PassBy = Value }} |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>

[<FidelityExtern("c", "stmt_col_text3")>]
let colText (stmt: CHandle<StmtHandle>) (col: int) : option<CHandle<unit>> = NativeDefault.zeroed ()
let colTextDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_col_text3"; Parameters = [| {{ Name = "stmt"; Type = Pointer 64; PassBy = Value }}; {{ Name = "col"; Type = Integer (Signed, 32); PassBy = Value }} |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Borrowed }} @>
let colTextBorrowedResultViewDescriptor: Expr<BorrowedResultViewDescriptor> = <@ {{
    Binding = "BoundaryFixture.colText"; Content = Utf8Text
    Extent = NulTerminated; Owner = 0
    InvalidatedBy = [| OwnerCall {{ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 }} |]
    Hypothesis = {{ Identity = "test.bv.neg"; Version = "1"; Source = "b1b-bv-neg" }} }} @>

let touchPtr (_p: CHandle<unit>) : int = 0
let touchView (v: option<CHandle<unit>>) : int =
    match v with
    | Some _ -> 1
    | None -> 0

[<EntryPoint>]
let main (argv: string[]) =
    match createStmt 1 with
    | None -> 1
    | Some s ->
{body}
"""
        let patRes = BoundaryEmissionCases.B1bCheck("b1b-bv-pat-escape.clef", mkSource true)
        let patFailures = BoundaryEmissionFixture.rejected patRes.Graph
        Assert.Contains(patFailures, fun f -> f.Reason.Contains "CCS8425:")
        Assert.Contains(patRes.Diagnostics, fun d -> d.Code = "CCS8425")
        let condRes = BoundaryEmissionCases.B1bCheck("b1b-bv-cond-inv.clef", mkSource false)
        let condFailures = BoundaryEmissionFixture.rejected condRes.Graph
        Assert.Contains(condFailures, fun f -> f.Reason.Contains "CCS8425:")
        Assert.Contains(condRes.Diagnostics, fun d -> d.Code = "CCS8425")

    [<Fact>]
    member _.``Step B1b BorrowedResultView rejects deferred closure site, closure/tuple escape, and loop back-edge with CCS8425``() =
        let mkSource mode =
            let body =
                match mode with
                | "deferred" ->
                    """
        let f () =
            let v = colText s 0
            touchView v
        let rc = f ()
        finalizeStmt s
        rc
"""
                | "loop" ->
                    """
        let v = colText s 0
        while argv.Length >= 0 do
            let _ = touchView v
            let _ = resetStmt s
            ()
        finalizeStmt s
        0
"""
                | _ ->
                    """
        let v = colText s 0
        let box = (v, 0)
        let readV () = touchView (fst box)
        finalizeStmt s
        readV ()
"""
            $"""
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = {{ Name: string; Type: TypeRef; PassBy: PassBy }}
type FunctionDescriptor = {{ CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }}
type ExternalExecutionHypothesis = {{ Identity: string; Version: string; Source: string }}
type ResourceRelease = {{ Binding: string; Parameter: int }}
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = {{ Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }}
type BorrowedContent = | Utf8Text | RawBytes
type BorrowedExtent = NulTerminated | CompanionCall of string * int array
type OwnerInvalidationCall = {{ Binding: string; Parameter: int }}
type BorrowInvalidation = AnyOwnerCall | OwnerCall of OwnerInvalidationCall
type BorrowedResultViewDescriptor = {{ Binding: string; Content: BorrowedContent; Extent: BorrowedExtent; Owner: int; InvalidatedBy: BorrowInvalidation array; Hypothesis: ExternalExecutionHypothesis }}
type StmtHandle = | StmtHandle

[<FidelityExtern("c", "stmt_create4")>]
let createStmt (k: int) : option<CHandle<StmtHandle>> = NativeDefault.zeroed ()
let createStmtDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_create4"; Parameters = [| {{ Name = "k"; Type = Integer (Signed, 32); PassBy = Value }} |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>
let createStmtResourceDescriptor: Expr<ResourceDescriptor> = <@ {{
    Resource = OwnedNullableReturn ({{ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 }})
    Hypothesis = {{ Identity = "test.stmt4"; Version = "1"; Source = "b1b-bv-r3" }} }} @>

[<FidelityExtern("c", "stmt_reset4")>]
let resetStmt (stmt: CHandle<StmtHandle>) : int = NativeDefault.zeroed ()
let resetStmtDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_reset4"; Parameters = [| {{ Name = "stmt"; Type = Pointer 64; PassBy = Value }} |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>

[<FidelityExtern("c", "stmt_finalize4")>]
let finalizeStmt (stmt: CHandle<StmtHandle>) : unit = NativeDefault.zeroed ()
let finalizeStmtDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_finalize4"; Parameters = [| {{ Name = "stmt"; Type = Pointer 64; PassBy = Value }} |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>

[<FidelityExtern("c", "stmt_col_text4")>]
let colText (stmt: CHandle<StmtHandle>) (col: int) : option<CHandle<unit>> = NativeDefault.zeroed ()
let colTextDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_col_text4"; Parameters = [| {{ Name = "stmt"; Type = Pointer 64; PassBy = Value }}; {{ Name = "col"; Type = Integer (Signed, 32); PassBy = Value }} |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Borrowed }} @>
let colTextBorrowedResultViewDescriptor: Expr<BorrowedResultViewDescriptor> = <@ {{
    Binding = "BoundaryFixture.colText"; Content = Utf8Text
    Extent = NulTerminated; Owner = 0
    InvalidatedBy = [| OwnerCall {{ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 }}; OwnerCall {{ Binding = "BoundaryFixture.resetStmt"; Parameter = 0 }} |]
    Hypothesis = {{ Identity = "test.bv.r3"; Version = "1"; Source = "b1b-bv-r3" }} }} @>

let touchView (v: option<CHandle<unit>>) : int =
    match v with
    | Some _ -> 1
    | None -> 0

[<EntryPoint>]
let main (argv: string[]) =
    match createStmt 1 with
    | None -> 1
    | Some s ->
{body}
"""
        for mode in [ "deferred"; "loop"; "closure-tuple" ] do
            let res = BoundaryEmissionCases.B1bCheck($"b1b-bv-{mode}.clef", mkSource mode)
            let failures = BoundaryEmissionFixture.rejected res.Graph
            Assert.Contains(failures, fun f -> f.Reason.Contains "CCS8425:")
            if mode = "deferred" then
                Assert.Contains(failures, fun f -> f.Reason.Contains "does not dominate")
            Assert.Contains(res.Diagnostics, fun d -> d.Code = "CCS8425")

    [<Fact>]
    member _.``Step B1b RetainedUntil allows pure local closure, rejects closure/tuple write and loop alias mutation with CCS8426``() =
        let mkSource mode =
            let dataParamType, dataCAbi, helperDecl, runParams, body =
                match mode with
                | "loop" ->
                    "int array",
                    "Integer (Unsigned, 8); PassBy = ReadOnlyReference",
                    "",
                    "()",
                    """
        let arr = Array.zeroCreate 2
        let alias = arr
        let rc = bindStatic s 1 arr 2
        while rc < 0 do
            alias.[0] <- 7
        finalizeStmt s
        rc
"""
                | "pure-closure" ->
                    "string",
                    "Pointer 64; PassBy = Value",
                    "let touchData (_: string) : unit = ()\n",
                    "()",
                    """
        let data = "ab"
        let pair = (data, 0)
        let poke () = touchData (fst pair)
        let rc = bindStatic s 1 data 2
        poke ()
        finalizeStmt s
        rc
"""
                | "mixed-factory" ->
                    "string",
                    "Pointer 64; PassBy = Value",
                    "let mk (c: int) (h: string -> unit) : string -> unit = if c > 0 then (fun _ -> ()) else h\n",
                    "(hook: string -> unit)",
                    """
        let data = "ab"
        let rc = bindStatic s 1 data 2
        (mk rc hook) data
        finalizeStmt s
        rc
"""
                | "mixed-branch" ->
                    "string",
                    "Pointer 64; PassBy = Value",
                    "",
                    "(hook: string -> unit)",
                    """
        let data = "ab"
        let rc = bindStatic s 1 data 2
        (if rc > 0 then (fun _ -> ()) else hook) data
        finalizeStmt s
        rc
"""
                | "mixed-apply" ->
                    "string",
                    "Pointer 64; PassBy = Value",
                    "let pass (f: string -> unit) : string -> unit = f\n",
                    "(hook: string -> unit)",
                    """
        let data = "ab"
        let rc = bindStatic s 1 data 2
        (if rc > 0 then (fun _ -> ()) else pass hook) data
        finalizeStmt s
        rc
"""
                | "extern-alias" ->
                    "string",
                    "Pointer 64; PassBy = Value",
                    "[<FidelityExtern(\"c\", \"ext_touch5\")>]\n"
                    + "let extTouch (buf: string) : unit = NativeDefault.zeroed ()\n",
                    "()",
                    "        let data = \"ab\"\n"
                    + "        let rc = bindStatic s 1 data 2\n"
                    + "        let w = if rc > 0 then (fun _ -> ()) else extTouch\n"
                    + "        w data\n"
                    + "        finalizeStmt s\n"
                    + "        rc\n"
                | _ ->
                    "string",
                    "Pointer 64; PassBy = Value",
                    "",
                    "(hook: string -> unit)",
                    """
        let data = "ab"
        let pair = (data, 0)
        let poke () = hook (fst pair)
        let rc = bindStatic s 1 data 2
        poke ()
        finalizeStmt s
        rc
"""
            let mainBody =
                if mode = "closure-write" || mode = "mixed-factory" || mode = "mixed-branch" || mode = "mixed-apply" then
                    "if runTest (fun _ -> ()) = 0 && runTest (fun s -> let _ = s in ()) = 0 then 0 else 1"
                else
                    "if runTest () = 0 then 0 else 1"
            $"""
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type EntrySentinel = EntrySentinel of string * int
type PassBy = Value | Reference | ReadOnlyReference | Fixed of EntrySentinel
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = {{ Name: string; Type: TypeRef; PassBy: PassBy }}
type FunctionDescriptor = {{ CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }}
type ExternalExecutionHypothesis = {{ Identity: string; Version: string; Source: string }}
type ResourceRelease = {{ Binding: string; Parameter: int }}
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = {{ Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }}
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = {{ Binding: string; Parameter: int }}
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = {{ Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }}
type StmtHandle = | StmtHandle

[<FidelityExtern("c", "stmt_create5")>]
let createStmt (k: int) : option<CHandle<StmtHandle>> = NativeDefault.zeroed ()
let createStmtDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_create5"; Parameters = [| {{ Name = "k"; Type = Integer (Signed, 32); PassBy = Value }} |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>
let createStmtResourceDescriptor: Expr<ResourceDescriptor> = <@ {{
    Resource = OwnedNullableReturn ({{ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 }})
    Hypothesis = {{ Identity = "test.stmt5"; Version = "1"; Source = "b1b-ret-clos" }} }} @>

[<FidelityExtern("c", "stmt_finalize5")>]
let finalizeStmt (stmt: CHandle<StmtHandle>) : unit = NativeDefault.zeroed ()
let finalizeStmtDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_finalize5"; Parameters = [| {{ Name = "stmt"; Type = Pointer 64; PassBy = Value }} |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>

[<FidelityExtern("c", "stmt_bind_static5")>]
let bindStatic (stmt: CHandle<StmtHandle>) (col: int) (data: {dataParamType}) (n: int) : int = NativeDefault.zeroed ()
let bindStaticDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "stmt_bind_static5"
    Parameters = [|
        {{ Name = "stmt"; Type = Pointer 64; PassBy = Value }}
        {{ Name = "col"; Type = Integer (Signed, 32); PassBy = Value }}
        {{ Name = "data"; Type = {dataCAbi} }}
        {{ Name = "n"; Type = Integer (Signed, 32); PassBy = Value }}
        {{ Name = "dtor"; Type = Pointer 64; PassBy = Fixed (EntrySentinel ("SQLITE_STATIC", 0)) }} |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed }} @>
let bindStaticReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {{
    Binding = "BoundaryFixture.bindStatic"; Parameter = 2
    Extent = ExplicitCount 3; Content = RawBytes
    Retention = RetainedUntil (0, [| OwnerRelease {{ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 }} |])
    Hypothesis = {{ Identity = "test.bind.clos"; Version = "1"; Source = "b1b-ret-clos" }} }} @>

{helperDecl}let runTest {runParams} : int =
    match createStmt 1 with
    | None -> 1
    | Some s ->
{body}

[<EntryPoint>]
let main _ = {mainBody}
"""
        let pureRes = BoundaryEmissionCases.B1bCheck("b1b-ret-pure-clos.clef", mkSource "pure-closure")
        DimensionalCases.noErrors pureRes
        let closRes = BoundaryEmissionCases.B1bCheck("b1b-ret-clos.clef", mkSource "closure-write")
        let closFailures = BoundaryEmissionFixture.rejected closRes.Graph
        Assert.Contains(closFailures, fun f -> f.Reason.Contains "CCS8426:")
        Assert.Contains(closRes.Diagnostics, fun d -> d.Code = "CCS8426")
        let mixedRes = BoundaryEmissionCases.B1bCheck("b1b-ret-mixed.clef", mkSource "mixed-factory")
        let mixedFailures = BoundaryEmissionFixture.rejected mixedRes.Graph
        Assert.Contains(mixedFailures, fun f -> f.Reason.Contains "CCS8426:")
        Assert.Contains(mixedRes.Diagnostics, fun d -> d.Code = "CCS8426")
        let branchRes = BoundaryEmissionCases.B1bCheck("b1b-ret-branch.clef", mkSource "mixed-branch")
        let branchFailures = BoundaryEmissionFixture.rejected branchRes.Graph
        Assert.Contains(branchFailures, fun f -> f.Reason.Contains "CCS8426:")
        Assert.Contains(branchRes.Diagnostics, fun d -> d.Code = "CCS8426")
        let idRes = BoundaryEmissionCases.B1bCheck("b1b-ret-apply.clef", mkSource "mixed-apply")
        let idFailures = BoundaryEmissionFixture.rejected idRes.Graph
        Assert.Contains(idFailures, fun f -> f.Reason.Contains "CCS8426:")
        Assert.Contains(idRes.Diagnostics, fun d -> d.Code = "CCS8426")
        let extRes = BoundaryEmissionCases.B1bCheck("b1b-ret-ext.clef", mkSource "extern-alias")
        let extFailures = BoundaryEmissionFixture.rejected extRes.Graph
        Assert.Contains(extFailures, fun f -> f.Reason.Contains "CCS8426:")
        Assert.Contains(extRes.Diagnostics, fun d -> d.Code = "CCS8426")
        let loopRes = BoundaryEmissionCases.B1bCheck("b1b-ret-loop.clef", mkSource "loop")
        let loopFailures = BoundaryEmissionFixture.rejected loopRes.Graph
        Assert.Contains(loopFailures, fun f -> f.Reason.Contains "CCS8426:")
        Assert.Contains(loopRes.Diagnostics, fun d -> d.Code = "CCS8426")

    [<Fact>]
    member _.``Step B1b Fixed sentinel before optional buffer resolves BufferAbsenceContract cleanly``() =
        let barePrelude =
            [ "BAREWireDescriptors.clef",
              "namespace BAREWire.Descriptors\n"
              + "type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }\n"
              + "type BufferAbsenceContract = { Binding: string; Parameter: int; Hypothesis: ExternalExecutionHypothesis }\n" ]
        let mkSource includeContract =
            let contractDecl =
                if includeContract then
                    """
let sendPrefixedBufferAbsenceDescriptor: Expr<BAREWire.Descriptors.BufferAbsenceContract> = <@ {
    BAREWire.Descriptors.BufferAbsenceContract.Binding = "BoundaryFixture.sendPrefixed"; Parameter = 1
    Hypothesis = { BAREWire.Descriptors.ExternalExecutionHypothesis.Identity = "test.abs.fixed"; Version = "1"; Source = "b1b-abs-fixed" } } @>
"""
                else ""
            let decls = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type EntrySentinel = EntrySentinel of string * int
type PassBy = Value | Reference | ReadOnlyReference | Fixed of EntrySentinel
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }

[<FidelityExtern("c", "send_prefixed")>]
let sendPrefixed (buf: option<string>) (len: int) : int = NativeDefault.zeroed ()
let sendPrefixedDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "send_prefixed"
    Parameters = [|
        { Name = "flags"; Type = Integer (Signed, 32); PassBy = Fixed (EntrySentinel ("FLAGS_ZERO", 0)) }
        { Name = "buf"; Type = Pointer 64; PassBy = Value }
        { Name = "len"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let sendPrefixedReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.sendPrefixed"; Parameter = 1
    Extent = ExplicitCount 2; Content = RawBytes; Retention = DuringCall
    Hypothesis = { Identity = "test.send.fixed.ro"; Version = "1"; Source = "b1b-abs-fixed" } } @>
"""
            let entry = """
[<EntryPoint>]
let main _ =
    let a = sendPrefixed None 0
    let b = sendPrefixed (Some "ab") 2
    if a + b = 0 then 0 else 1
"""
            decls + contractDecl + entry
        let okRes = BoundaryEmissionCases.B1bCheck("b1b-abs-fixed.clef", mkSource true, barePrelude)
        DimensionalCases.noErrors okRes
        let proj = BoundaryEmissionFixture.project okRes.Graph
        Assert.NotEmpty proj.BufferAbsences
        let revision =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish okRes.Graph
            |> Result.defaultWith (sprintf "%A" >> failwith)
        Assert.Empty(Fidelity.PSG.Integrity.check revision)
        let badRes = BoundaryEmissionCases.B1bCheck("b1b-abs-fixed-bad.clef", mkSource false, barePrelude)
        let badFailures = BoundaryEmissionFixture.rejected badRes.Graph
        Assert.Contains(badFailures, fun f -> f.Reason.Contains "CCS8427:")

    [<Fact>]
    member _.``Step B1b import-side Pointer CHandle rejects ambiguous resource declarations with CCS8403``() =
        let src =
            """
[<FidelityExtern("c", "res_destroy_a")>]
let destroyA (h: CHandle<unit>) : unit = NativeDefault.zeroed ()
let destroyADescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "res_destroy_a"; Parameters = [| { Name = "h"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "res_destroy_b")>]
let destroyB (h: CHandle<unit>) : unit = NativeDefault.zeroed ()
let destroyBDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "res_destroy_b"; Parameters = [| { Name = "h"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "res_create_a")>]
let createA (k: int) : option<CHandle<unit>> = NativeDefault.zeroed ()
let createADescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "res_create_a"; Parameters = [| { Name = "k"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let createAResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.destroyA"; Parameter = 0 })
    Hypothesis = { Identity = "test.res.a"; Version = "1"; Source = "b1b-amb" } } @>

[<FidelityExtern("c", "res_create_b")>]
let createB (k: int) : option<CHandle<unit>> = NativeDefault.zeroed ()
let createBDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "res_create_b"; Parameters = [| { Name = "k"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let createBResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.destroyB"; Parameter = 0 })
    Hypothesis = { Identity = "test.res.b"; Version = "1"; Source = "b1b-amb" } } @>

[<FidelityExtern("c", "res_use")>]
let useRes (h: CHandle<unit>) : int = NativeDefault.zeroed ()
let useResDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "res_use"; Parameters = [| { Name = "h"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>

[<EntryPoint>]
let main _ =
    match createA 1, createB 1 with
    | Some a, Some b ->
        let r = useRes a
        destroyA a
        destroyB b
        r
    | _ -> 1
"""
        let res = BoundaryEmissionFixture.check (Some BoundaryEmissionFixture.platform) ("""
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ResourceRelease = { Binding: string; Parameter: int }
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = { Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }
""" + src)
        let failures = BoundaryEmissionFixture.rejected res.Graph
        Assert.Contains(failures, fun f -> f.Reason.Contains "Ambiguous")
        Assert.Contains(res.Diagnostics, fun d -> d.Code = "CCS8403" && d.Message.Contains "Ambiguous")

    [<Fact>]
    member _.``Step B1b.2 ReadOnlyView settles option layout, integer byte buffer representation, and BorrowedResultView ops``() =
        let mkSource mode =
            let prelude =
                """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ResourceRelease = { Binding: string; Parameter: int }
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = { Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }
type BorrowedContent = | Utf8Text | RawBytes
type BorrowedExtent = NulTerminated | CompanionCall of string * int array
type OwnerInvalidationCall = { Binding: string; Parameter: int }
type BorrowInvalidation = AnyOwnerCall | OwnerCall of OwnerInvalidationCall
type BorrowedResultViewDescriptor = { Binding: string; Content: BorrowedContent; Extent: BorrowedExtent; Owner: int; InvalidatedBy: BorrowInvalidation array; Hypothesis: ExternalExecutionHypothesis }
type StmtHandle = | StmtHandle
type ViewBox = { mutable Held: option<ReadOnlyView<int>> }

[<FidelityExtern("c", "stmt_create_ro")>]
let createStmt (k: int) : option<CHandle<StmtHandle>> = NativeDefault.zeroed ()
let createStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_create_ro"; Parameters = [| { Name = "k"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let createStmtResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 })
    Hypothesis = { Identity = "test.ro.stmt"; Version = "1"; Source = "b1b2-bv" } } @>

[<FidelityExtern("c", "stmt_finalize_ro")>]
let finalizeStmt (stmt: CHandle<StmtHandle>) : unit = NativeDefault.zeroed ()
let finalizeStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_finalize_ro"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "stmt_col_bytes_ro")>]
let colBytes (stmt: CHandle<StmtHandle>) (col: int) : int = NativeDefault.zeroed ()
let colBytesDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_col_bytes_ro"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value }; { Name = "col"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>

[<FidelityExtern("c", "stmt_col_text_ro")>]
let colText (stmt: CHandle<StmtHandle>) (col: int) : option<ReadOnlyView<int>> = NativeDefault.zeroed ()
let colTextDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_col_text_ro"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value }; { Name = "col"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let colTextBorrowedResultViewDescriptor: Expr<BorrowedResultViewDescriptor> = <@ {
    Binding = "BoundaryFixture.colText"; Content = RawBytes
    Extent = CompanionCall ("BoundaryFixture.colBytes", [| 0; 1 |]); Owner = 0
    InvalidatedBy = [| OwnerCall { Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 } |]
    Hypothesis = { Identity = "test.ro.bv"; Version = "1"; Source = "b1b2-bv" } } @>
"""
            let extra =
                match mode with
                | "field-set" ->
                    """
[<EntryPoint>]
let main _ =
    match createStmt 1 with
    | None -> 1
    | Some s ->
        let col = 0
        let box = { Held = None }
        let v = colText s col
        let _ = colBytes s col
        box.Held <- v
        finalizeStmt s
        match box.Held with
        | Some ro -> if ReadOnlyView.length ro > 0 then ReadOnlyView.get ro 0 else 0
        | None -> 0
"""
                | "use-after" ->
                    """
[<EntryPoint>]
let main _ =
    match createStmt 1 with
    | None -> 1
    | Some s ->
        let col = 0
        let v = colText s col
        let _ = colBytes s col
        finalizeStmt s
        match v with
        | Some ro -> if ReadOnlyView.length ro > 0 then ReadOnlyView.get ro 0 else 0
        | None -> 0
"""
                | _ ->
                    """
let sumPrefix (v: ReadOnlyView<int>) : int =
    let n = ReadOnlyView.length v
    if n > 1 then
        let sub = ReadOnlyView.slice v 0 1
        ReadOnlyView.get v 0 + ReadOnlyView.get sub 0
    elif n = 1 then ReadOnlyView.get v 0
    else 0

let readView (v: option<ReadOnlyView<int>>) : int =
    match v with
    | Some ro -> sumPrefix ro
    | None -> 0

[<EntryPoint>]
let main _ =
    match createStmt 1 with
    | None -> 1
    | Some s ->
        let col = 0
        let v = colText s col
        let _ = colBytes s col
        let r = readView v
        finalizeStmt s
        r
"""
            prelude + extra
        let okRes = BoundaryEmissionCases.B1bCheck("b1b2-bv-ok.clef", mkSource "ok")
        DimensionalCases.noErrors okRes
        let unionLayouts =
            okRes.Graph.Layouts.Value
            |> Map.toList
            |> List.choose (fun (_, layout) ->
                match layout with
                | SettledLayout.Union(cases, Some 8, Some 48, Some 8)
                    when cases |> List.exists (fun (name, slot) -> name = "Some" && slot = Some(SettledSlot.Pointer 5)) ->
                    Some layout
                | _ -> None)
        Assert.NotEmpty unionLayouts
        let revision =
            match Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish okRes.Graph with
            | Ok r -> r
            | Error failures -> failwith (failures |> List.map (fun f -> f.Reason) |> String.concat "; ")
        Assert.Empty(Fidelity.PSG.Integrity.check revision)
        let roReps =
            revision.Emission.Numeric.TypeRepresentations
            |> Map.toList
            |> List.choose (fun (_, rep) ->
                match rep with
                | Ok (Fidelity.PSG.ValueRepresentation.Buffer(None, Fidelity.PSG.ValueRepresentation.Scalar(Fidelity.PSG.SettledSlot.Integer(8, _)))) -> Some rep
                | _ -> None)
        Assert.NotEmpty roReps
        let useAfterRes = BoundaryEmissionCases.B1bCheck("b1b2-bv-after.clef", mkSource "use-after")
        Assert.Contains(BoundaryEmissionFixture.rejected useAfterRes.Graph, fun f -> f.Reason.Contains "CCS8425:")
        let fieldSetRes = BoundaryEmissionCases.B1bCheck("b1b2-bv-fieldset.clef", mkSource "field-set")
        Assert.Contains(BoundaryEmissionFixture.rejected fieldSetRes.Graph, fun f -> f.Reason.Contains "CCS8425:")

    [<Fact>]
    member _.``Step B1b.2 ReadOnlyView ofArray, ofString, slice propagate byte ranges and reject set, mutation, and overflow``() =
        let mkSource mode =
            let prelude =
                """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type EntrySentinel = EntrySentinel of string * int
type PassBy = Value | Reference | ReadOnlyReference | Fixed of EntrySentinel
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ResourceRelease = { Binding: string; Parameter: int }
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = { Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }
type DevHandle = | DevHandle

[<FidelityExtern("c", "dev_open")>]
let openDev (k: int) : option<CHandle<DevHandle>> = NativeDefault.zeroed ()
let openDevDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "dev_open"; Parameters = [| { Name = "k"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let openDevResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.closeDev"; Parameter = 0 })
    Hypothesis = { Identity = "test.ro.dev"; Version = "1"; Source = "b1b2-ro" } } @>

[<FidelityExtern("c", "dev_close")>]
let closeDev (d: CHandle<DevHandle>) : unit = NativeDefault.zeroed ()
let closeDevDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "dev_close"; Parameters = [| { Name = "d"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "dev_write_during")>]
let writeView (h: int) (view: ReadOnlyView<int>) (len: int) : int = NativeDefault.zeroed ()
let writeViewDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "dev_write_during"
    Parameters = [|
        { Name = "h"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "view"; Type = Integer (Unsigned, 8); PassBy = ReadOnlyReference }
        { Name = "len"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let writeViewReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.writeView"; Parameter = 1
    Extent = ExplicitCount 2; Content = RawBytes; Retention = DuringCall
    Hypothesis = { Identity = "test.ro.write"; Version = "1"; Source = "b1b2-ro" } } @>

[<FidelityExtern("c", "dev_bind_retained")>]
let bindRetained (d: CHandle<DevHandle>) (col: int) (view: ReadOnlyView<int>) (len: int) : int = NativeDefault.zeroed ()
let bindRetainedDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "dev_bind_retained"
    Parameters = [|
        { Name = "d"; Type = Pointer 64; PassBy = Value }
        { Name = "col"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "view"; Type = Integer (Unsigned, 8); PassBy = ReadOnlyReference }
        { Name = "len"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "dtor"; Type = Pointer 64; PassBy = Fixed (EntrySentinel ("SQLITE_STATIC", 0)) } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let bindRetainedReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.bindRetained"; Parameter = 2
    Extent = ExplicitCount 3; Content = RawBytes
    Retention = RetainedUntil (0, [| OwnerRelease { Binding = "BoundaryFixture.closeDev"; Parameter = 0 } |])
    Hypothesis = { Identity = "test.ro.retained"; Version = "1"; Source = "b1b2-ro" } } @>
"""
            let body =
                match mode with
                | "ok" ->
                    """
[<EntryPoint>]
let main _ =
    let payload = [| 0x80; 0x00 |]
    let v = ReadOnlyView.ofArray payload
    let s = ReadOnlyView.slice v 0 2
    let b = ReadOnlyView.get s 0
    let r1 = writeView 1 s 2 + b
    let r2 = writeView 1 (ReadOnlyView.ofString "ok") 2
    if r1 >= 0 && r2 = 0 then 0 else 1
"""
                | "set" ->
                    """
[<EntryPoint>]
let main _ =
    let payload = Array.zeroCreate 2
    let v = ReadOnlyView.ofArray payload
    ReadOnlyView.set v 0 1
    0
"""
                | "mut-ofarray" ->
                    """
[<EntryPoint>]
let main _ =
    match openDev 1 with
    | None -> 1
    | Some d ->
        let arr = Array.zeroCreate 2
        let rc = bindRetained d 1 (ReadOnlyView.ofArray arr) 2
        arr.[0] <- 1
        closeDev d
        rc
"""
                | "mut-slice" ->
                    """
[<EntryPoint>]
let main _ =
    match openDev 1 with
    | None -> 1
    | Some d ->
        let arr = Array.zeroCreate 2
        let sub = ReadOnlyView.slice (ReadOnlyView.ofArray arr) 0 2
        let rc = bindRetained d 1 sub 2
        arr.[0] <- 1
        closeDev d
        rc
"""
                | "overflow" ->
                    """
[<EntryPoint>]
let main _ =
    match openDev 1 with
    | None -> 1
    | Some d ->
        let arr = Array.zeroCreate 2
        let sub = ReadOnlyView.slice (ReadOnlyView.ofArray arr) 0 2
        let rc = bindRetained d 1 sub 4
        closeDev d
        rc
"""
                | _ -> failwith mode
            prelude + body
        let okRes = BoundaryEmissionCases.B1bCheck("b1b2-ro-ok.clef", mkSource "ok")
        DimensionalCases.noErrors okRes
        let intKey = Clef.Compiler.NativeTypedTree.TypeIdentities.ofType Types.intType
        Assert.Equal(ValueRange.Bounded(0I, 128I), okRes.Graph.ElementRanges.Value[intKey])
        let revision =
            match Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish okRes.Graph with
            | Ok r -> r
            | Error failures -> failwith (failures |> List.map (fun f -> f.Reason) |> String.concat "; ")
        Assert.Empty(Fidelity.PSG.Integrity.check revision)
        Assert.Contains(revision.Emission.Numeric.ElementTypes |> Map.toList, fun (_, slot) ->
            match slot with
            | Fidelity.PSG.SettledSlot.Integer(8, _) -> true
            | _ -> false)
        let setRes = BoundaryEmissionCases.B1bCheck("b1b2-ro-set.clef", mkSource "set")
        Assert.Contains(setRes.Diagnostics, fun d ->
            d.Message.Contains "Unknown ReadOnlyView operation: ReadOnlyView.set"
            && d.Message.Contains "length, get, ofArray, ofString, slice")
        let mutOfArrayRes = BoundaryEmissionCases.B1bCheck("b1b2-ro-mut-arr.clef", mkSource "mut-ofarray")
        Assert.Contains(BoundaryEmissionFixture.rejected mutOfArrayRes.Graph, fun f -> f.Reason.Contains "CCS8426:")
        let mutSliceRes = BoundaryEmissionCases.B1bCheck("b1b2-ro-mut-slice.clef", mkSource "mut-slice")
        Assert.Contains(BoundaryEmissionFixture.rejected mutSliceRes.Graph, fun f -> f.Reason.Contains "CCS8426:")
        let overflowRes = BoundaryEmissionCases.B1bCheck("b1b2-ro-overflow.clef", mkSource "overflow")
        Assert.Contains(BoundaryEmissionFixture.rejected overflowRes.Graph, fun f -> f.Reason.Contains "CCS8424:")

    [<Fact>]
    member _.``Step B1b.2 ReadOnlyView enforces slice bounds and byte range, supports non-FFI and record views, avoids copy/scalar false positives, and preserves user ReadOnlyView``() =
        let roPrelude =
            """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type EntrySentinel = EntrySentinel of string * int
type PassBy = Value | Reference | ReadOnlyReference | Fixed of EntrySentinel
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ResourceRelease = { Binding: string; Parameter: int }
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = { Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }
type DevHandle = | DevHandle

[<FidelityExtern("c", "dev_open_d")>]
let openDev (k: int) : option<CHandle<DevHandle>> = NativeDefault.zeroed ()
let openDevDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "dev_open_d"; Parameters = [| { Name = "k"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let openDevResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.closeDev"; Parameter = 0 })
    Hypothesis = { Identity = "test.ro.devd"; Version = "1"; Source = "b1b2-rod" } } @>

[<FidelityExtern("c", "dev_close_d")>]
let closeDev (d: CHandle<DevHandle>) : unit = NativeDefault.zeroed ()
let closeDevDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "dev_close_d"; Parameters = [| { Name = "d"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "dev_write_during_d")>]
let writeView (h: int) (view: ReadOnlyView<int>) (len: int) : int = NativeDefault.zeroed ()
let writeViewDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "dev_write_during_d"
    Parameters = [|
        { Name = "h"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "view"; Type = Integer (Unsigned, 8); PassBy = ReadOnlyReference }
        { Name = "len"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let writeViewReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.writeView"; Parameter = 1
    Extent = ExplicitCount 2; Content = RawBytes; Retention = DuringCall
    Hypothesis = { Identity = "test.ro.writed"; Version = "1"; Source = "b1b2-rod" } } @>

[<FidelityExtern("c", "dev_write_cstr_d")>]
let writeCStr (view: ReadOnlyView<int>) : int = NativeDefault.zeroed ()
let writeCStrDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "dev_write_cstr_d"
    Parameters = [| { Name = "view"; Type = Integer (Unsigned, 8); PassBy = ReadOnlyReference } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let writeCStrReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.writeCStr"; Parameter = 0
    Extent = UncountedNulTerminated; Content = Utf8Text; Retention = DuringCall
    Hypothesis = { Identity = "test.ro.cstrd"; Version = "1"; Source = "b1b2-rod" } } @>

[<FidelityExtern("c", "dev_bind_retained_d")>]
let bindRetained (d: CHandle<DevHandle>) (col: int) (view: ReadOnlyView<int>) (len: int) : int = NativeDefault.zeroed ()
let bindRetainedDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "dev_bind_retained_d"
    Parameters = [|
        { Name = "d"; Type = Pointer 64; PassBy = Value }
        { Name = "col"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "view"; Type = Integer (Unsigned, 8); PassBy = ReadOnlyReference }
        { Name = "len"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "dtor"; Type = Pointer 64; PassBy = Fixed (EntrySentinel ("SQLITE_STATIC", 0)) } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let bindRetainedReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.bindRetained"; Parameter = 2
    Extent = ExplicitCount 3; Content = RawBytes
    Retention = RetainedUntil (0, [| OwnerRelease { Binding = "BoundaryFixture.closeDev"; Parameter = 0 } |])
    Hypothesis = { Identity = "test.ro.retainedd"; Version = "1"; Source = "b1b2-rod" } } @>

[<FidelityExtern("c", "dev_release_plain_d")>]
let releasePlain (h: int) : unit = NativeDefault.zeroed ()
let releasePlainDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "dev_release_plain_d"; Parameters = [| { Name = "h"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "dev_bind_copy_d")>]
let bindCopyRetained (h: int) (view: ReadOnlyView<int>) (len: int) : int = NativeDefault.zeroed ()
let bindCopyRetainedDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "dev_bind_copy_d"
    Parameters = [|
        { Name = "h"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "view"; Type = Integer (Unsigned, 8); PassBy = ReadOnlyReference }
        { Name = "len"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let bindCopyRetainedReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.bindCopyRetained"; Parameter = 1
    Extent = ExplicitCount 2; Content = RawBytes
    Retention = RetainedUntil (0, [| OwnerRelease { Binding = "BoundaryFixture.releasePlain"; Parameter = 0 } |])
    Hypothesis = { Identity = "test.ro.copyret"; Version = "1"; Source = "b1b2-rod" } } @>
"""
        let checkRo name body = BoundaryEmissionCases.B1bCheck(name, roPrelude + body)
        let elemOverflowBody =
            """
[<EntryPoint>]
let main _ =
    let payload = [| 1000; 0 |]
    writeView 1 (ReadOnlyView.ofArray payload) 2
"""
        let elemOverflowRes = checkRo "b1b2-elem-overflow.clef" elemOverflowBody
        Assert.Contains(BoundaryEmissionFixture.rejected elemOverflowRes.Graph, fun f -> f.Reason.Contains "CCS8424:")

        let sliceOobBody =
            """
[<EntryPoint>]
let main _ =
    let payload = [| 1; 2 |]
    let sub = ReadOnlyView.slice (ReadOnlyView.ofArray payload) 1 2
    writeView 1 sub 1
"""
        let sliceOobRes = checkRo "b1b2-slice-oob.clef" sliceOobBody
        Assert.Contains(BoundaryEmissionFixture.rejected sliceOobRes.Graph, fun f -> f.Reason.Contains "CCS8424:")

        let sliceNarrowBody =
            """
[<EntryPoint>]
let main _ =
    let payload = [| 1; 2; 3; 4 |]
    let sub = ReadOnlyView.slice (ReadOnlyView.ofArray payload) 1 2
    writeView 1 sub 3
"""
        let sliceNarrowRes = checkRo "b1b2-slice-narrow.clef" sliceNarrowBody
        Assert.Contains(BoundaryEmissionFixture.rejected sliceNarrowRes.Graph, fun f -> f.Reason.Contains "CCS8424:")

        let sliceUncntBody =
            """
[<EntryPoint>]
let main _ =
    let sub = ReadOnlyView.slice (ReadOnlyView.ofString "abcd") 1 2
    writeCStr sub
"""
        let sliceUncntRes = checkRo "b1b2-slice-uncnt.clef" sliceUncntBody
        Assert.Contains(BoundaryEmissionFixture.rejected sliceUncntRes.Graph, fun f -> f.Reason.Contains "CCS8424:")

        let nonFfiSrc =
            """
[<EntryPoint>]
let main _ =
    let wide = [| 1000; 1 |]
    let wv = ReadOnlyView.ofArray wide
    let sv = ReadOnlyView.slice wv 0 2
    ReadOnlyView.get sv 0 + ReadOnlyView.length sv
"""
        let nonFfiRes = BoundaryEmissionCases.B1bCheck("b1b2-nonffi-ro.clef", nonFfiSrc)
        DimensionalCases.noErrors nonFfiRes
        let nonFfiRev =
            match Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish nonFfiRes.Graph with
            | Ok r -> r
            | Error failures -> failwith (failures |> List.map (fun f -> f.Reason) |> String.concat "; ")
        Assert.Empty(Fidelity.PSG.Integrity.check nonFfiRev)
        let arrayExtentCount =
            nonFfiRev.Emission.Memory.Operations
            |> Map.values
            |> Seq.filter (function Fidelity.PSG.MemoryWitnessOperation.ArrayExtent _ -> true | _ -> false)
            |> Seq.length
        Assert.True(arrayExtentCount >= 1)
        Assert.DoesNotContain(nonFfiRev.Emission.Memory.Operations |> Map.values, function
            | Fidelity.PSG.MemoryWitnessOperation.StringView _ -> true
            | _ -> false)

        let recViewSrc =
            """
type EntryPair = { Key: int; Value: int }

let keepRecordView (rv: ReadOnlyView<EntryPair>) : int =
    ReadOnlyView.length rv + (ReadOnlyView.get rv 0).Key

[<EntryPoint>]
let main _ =
    let p = { Key = 10; Value = 20 }
    keepRecordView (ReadOnlyView.ofArray [| p |]) + p.Key + p.Value
"""
        let recViewRes = BoundaryEmissionCases.B1bCheck("b1b2-rec-ro.clef", recViewSrc)
        DimensionalCases.noErrors recViewRes
        let recViewRev =
            match Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish recViewRes.Graph with
            | Ok r -> r
            | Error failures -> failwith (failures |> List.map (fun f -> f.Reason) |> String.concat "; ")
        Assert.Empty(Fidelity.PSG.Integrity.check recViewRev)
        let entrySize =
            recViewRev.Emission.Numeric.TypeRepresentations
            |> Map.values
            |> Seq.pick (function
                | Ok(Fidelity.PSG.ValueRepresentation.Record([ "Key", _; "Value", _ ], Some(_, size, _))) when size > 0 -> Some size
                | _ -> None)
        Assert.Contains(recViewRev.Emission.Numeric.TypeRepresentations |> Map.values, function
            | Ok(Fidelity.PSG.ValueRepresentation.Buffer(None, Fidelity.PSG.ValueRepresentation.Buffer(Some size, Fidelity.PSG.ValueRepresentation.Scalar(Fidelity.PSG.SettledSlot.Integer(8, None)))))
                when size = entrySize -> true
            | _ -> false)

        let copyNoFalsePosBody =
            """
[<EntryPoint>]
let main _ =
    let h = 1
    let src = Array.zeroCreate 4
    let copy = Array.sub src 0 2
    let rc = bindCopyRetained h (ReadOnlyView.ofArray copy) 2
    src.[0] <- 1
    releasePlain h
    rc
"""
        let copyNoFalsePosRes = checkRo "b1b2-sub-copy.clef" copyNoFalsePosBody
        DimensionalCases.noErrors copyNoFalsePosRes
        let copyNoFalsePosProj = BoundaryEmissionFixture.project copyNoFalsePosRes.Graph
        Assert.NotEmpty copyNoFalsePosProj.ReadOnlyBufferUses
        let copyNoFalsePosRev =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish copyNoFalsePosRes.Graph
            |> Result.defaultWith (sprintf "%A" >> failwith)
        Assert.Empty(Fidelity.PSG.Integrity.check copyNoFalsePosRev)

        let scalarBvSrc =
            """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ResourceRelease = { Binding: string; Parameter: int }
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = { Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }
type BorrowedContent = | Utf8Text | RawBytes
type BorrowedExtent = NulTerminated | CompanionCall of string * int array
type OwnerInvalidationCall = { Binding: string; Parameter: int }
type BorrowInvalidation = AnyOwnerCall | OwnerCall of OwnerInvalidationCall
type BorrowedResultViewDescriptor = { Binding: string; Content: BorrowedContent; Extent: BorrowedExtent; Owner: int; InvalidatedBy: BorrowInvalidation array; Hypothesis: ExternalExecutionHypothesis }
type StmtHandle = | StmtHandle

[<FidelityExtern("c", "stmt_create_s")>]
let createStmt (k: int) : option<CHandle<StmtHandle>> = NativeDefault.zeroed ()
let createStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_create_s"; Parameters = [| { Name = "k"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let createStmtResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 })
    Hypothesis = { Identity = "test.ro.stmts"; Version = "1"; Source = "b1b2-bvs" } } @>

[<FidelityExtern("c", "stmt_finalize_s")>]
let finalizeStmt (stmt: CHandle<StmtHandle>) : unit = NativeDefault.zeroed ()
let finalizeStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_finalize_s"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "stmt_col_bytes_s")>]
let colBytes (stmt: CHandle<StmtHandle>) (col: int) : int = NativeDefault.zeroed ()
let colBytesDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_col_bytes_s"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value }; { Name = "col"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>

[<FidelityExtern("c", "stmt_col_text_s")>]
let colText (stmt: CHandle<StmtHandle>) (col: int) : option<ReadOnlyView<int>> = NativeDefault.zeroed ()
let colTextDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "stmt_col_text_s"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value }; { Name = "col"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let colTextBorrowedResultViewDescriptor: Expr<BorrowedResultViewDescriptor> = <@ {
    Binding = "BoundaryFixture.colText"; Content = RawBytes
    Extent = CompanionCall ("BoundaryFixture.colBytes", [| 0; 1 |]); Owner = 0
    InvalidatedBy = [| OwnerCall { Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 } |]
    Hypothesis = { Identity = "test.ro.bvs"; Version = "1"; Source = "b1b2-bvs" } } @>

let readLen (v: option<ReadOnlyView<int>>) : int =
    match v with
    | Some ro -> ReadOnlyView.length ro
    | None -> 0

[<EntryPoint>]
let main _ =
    match createStmt 1 with
    | None -> 1
    | Some s ->
        let col = 0
        let v = colText s col
        let _ = colBytes s col
        let n = readLen v
        finalizeStmt s
        n
"""
        let scalarBvRes = BoundaryEmissionCases.B1bCheck("b1b2-bv-scalar.clef", scalarBvSrc)
        DimensionalCases.noErrors scalarBvRes
        let scalarBvProj = BoundaryEmissionFixture.project scalarBvRes.Graph
        Assert.NotEmpty scalarBvProj.BorrowedResultViewUses
        let scalarBvRev =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish scalarBvRes.Graph
            |> Result.defaultWith (sprintf "%A" >> failwith)
        Assert.Empty(Fidelity.PSG.Integrity.check scalarBvRev)

        let userShadowSrc =
            """
type ReadOnlyView<'T> = { Own: 'T }

module ReadOnlyView =
    let make x = { Own = x }

[<EntryPoint>]
let main _ =
    let v = ReadOnlyView.make 42
    v.Own - 42
"""
        let userShadowRes = BoundaryEmissionCases.B1bCheck("b1b2-user-ro.clef", userShadowSrc)
        DimensionalCases.noErrors userShadowRes

    [<Fact>]
    member _.``Step B1b.2 proof invariants scale ZeroCopyBufferExtent, enforce Value Pointer byte range, and discharge BufferAbsence with SAT premises``() =
        let barePrelude =
            [ "BAREWireDescriptors.clef",
              "namespace BAREWire.Descriptors\n"
              + "type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }\n"
              + "type BufferAbsenceContract = { Binding: string; Parameter: int; Hypothesis: ExternalExecutionHypothesis }\n" ]
        let zcBody overflow =
            Clef.Compiler.PSGSaturation.SemanticGraph.Types.ObligationBody.ZeroCopyBufferExtent
                { Call = Clef.Compiler.NativeTypedTree.NativeTypes.NodeId 1
                  Declaration = Clef.Compiler.NativeTypedTree.NativeTypes.NodeId 2
                  Parameter = 1
                  CountParameter = 2
                  Buffer = Clef.Compiler.NativeTypedTree.NativeTypes.NodeId 3
                  Count = Clef.Compiler.NativeTypedTree.NativeTypes.NodeId 4
                  MinimumCount = 0I
                  MaximumCount = (if overflow then 3I else 2I)
                  ExtentCapacity = 4I
                  ElementBytes = 2
                  CountCoverage = Clef.Compiler.NativeTypedTree.NativeTypes.NodeId 5 }
        let mkZc id overflow =
            ({ Id = id; Kind = "foreign-zero-copy-buffer-extent"; Logic = "QF_LIA"
               Statement = "ZeroCopyBufferExtent scales by element bytes."
               Source = "test"; Refs = []; Body = zcBody overflow } : Clef.Compiler.PSGSaturation.SemanticGraph.Types.ObligationInfo)
        let okZc = mkZc "zc_ok" false
        let badZc = mkZc "zc_bad" true
        Assert.Contains("(* 2 2)", Clef.Compiler.Nanopass.ObligationDischarge.smtLib [okZc])
        match Clef.Compiler.Nanopass.ObligationDischarge.discharge [okZc] with
        | Ok receipt -> Assert.Equal("unsat", (Assert.Single receipt.Evidence).Verdict)
        | Error reason -> failwithf "Expected scaled ZeroCopyBufferExtent to discharge, got %s" reason
        match Clef.Compiler.Nanopass.ObligationDischarge.discharge [badZc] with
        | Error _ -> ()
        | Ok receipt -> failwithf "Expected overflowing multi-byte ZeroCopyBufferExtent to refute, got %A" receipt

        let ptrRoSrc =
            """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }

[<FidelityExtern("c", "write_ptr_ro")>]
let writePtr (h: int) (view: ReadOnlyView<int>) (len: int) : int = NativeDefault.zeroed ()
let writePtrDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "write_ptr_ro"
    Parameters = [|
        { Name = "h"; Type = Integer (Signed, 32); PassBy = Value }
        { Name = "view"; Type = Pointer 64; PassBy = Value }
        { Name = "len"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let writePtrReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.writePtr"; Parameter = 1
    Extent = ExplicitCount 2; Content = Utf8Text; Retention = DuringCall
    Hypothesis = { Identity = "test.ptr.ro"; Version = "1"; Source = "b1b2-ptr-ro" } } @>

[<EntryPoint>]
let main _ =
    let payload = [| 1000; 0 |]
    writePtr 1 (ReadOnlyView.ofArray payload) 2
"""
        let ptrRoRes = BoundaryEmissionCases.B1bCheck("b1b2-ptr-ro.clef", ptrRoSrc)
        Assert.Contains(BoundaryEmissionFixture.rejected ptrRoRes.Graph, fun f -> f.Reason.Contains "CCS8424:")

        let absSrc =
            """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }

[<FidelityExtern("c", "send_abs_ro")>]
let sendAbs (buf: option<string>) (len: int) : int = NativeDefault.zeroed ()
let sendAbsDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "send_abs_ro"
    Parameters = [| { Name = "buf"; Type = Pointer 64; PassBy = Value }; { Name = "len"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let sendAbsReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.sendAbs"; Parameter = 0
    Extent = ExplicitCount 1; Content = RawBytes; Retention = DuringCall
    Hypothesis = { Identity = "test.send.abs"; Version = "1"; Source = "b1b2-abs-proof" } } @>
let sendAbsBufferAbsenceDescriptor: Expr<BAREWire.Descriptors.BufferAbsenceContract> = <@ {
    BAREWire.Descriptors.BufferAbsenceContract.Binding = "BoundaryFixture.sendAbs"; Parameter = 0
    Hypothesis = { BAREWire.Descriptors.ExternalExecutionHypothesis.Identity = "test.send.abs.contract"; Version = "1"; Source = "b1b2-abs-proof" } } @>

[<EntryPoint>]
let main _ =
    let a = sendAbs None 0
    let b = sendAbs (Some "ab") 2
    if a + b = 0 then 0 else 1
"""
        let absRes = BoundaryEmissionCases.B1bCheck("b1b2-abs-proof.clef", absSrc, barePrelude)
        DimensionalCases.noErrors absRes
        let absClaims =
            Clef.Compiler.Nanopass.ObligationDischarge.ofGraph absRes.Graph
            |> List.filter (fun ob -> match ob.Body with Clef.Compiler.PSGSaturation.SemanticGraph.Types.ObligationBody.BufferAbsenceArgumentConversion _ -> true | _ -> false)
        Assert.Equal(2, absClaims.Length)
        let ledger = Clef.Compiler.Nanopass.ObligationDischarge.ledgerJson absClaims
        Assert.Contains("\"target-pending\"", ledger)
        match Clef.Compiler.Nanopass.ObligationDischarge.discharge absClaims with
        | Ok receipt -> Assert.Equal(2, receipt.Evidence.Length)
        | Error reason -> failwithf "Expected BufferAbsenceArgumentConversion obligations to discharge with SAT premises, got %s" reason

    [<Fact>]
    member _.``Step B1b DuckDB 198 PassBy Reference Named record accepts record array and rejects mismatched element``() =
        let mkSource paramType =
            $"""
module DuckFixture

type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void | Named of string
type PassBy = Value | Reference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = {{ Name: string; Type: TypeRef; PassBy: PassBy }}
type FunctionDescriptor = {{ CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }}
type DuckConfig = {{ Flags: int }}
type OtherConfig = {{ Other: int }}

[<FidelityExtern("c", "duckdb_create_config")>]
let createConfig (cfg: {paramType}) : int = NativeDefault.zeroed ()
let createConfigDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "duckdb_create_config"
    Parameters = [| {{ Name = "out_config"; Type = Named "DuckConfig"; PassBy = Reference }} |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>

let invoke (cfg: {paramType}) : int = createConfig cfg
"""
        let check name src =
            match parseAndCheck src name with
            | Success res | CheckFailure res -> res
            | ParseFailure errs -> failwith (sprintf "%s: %d parse errors" name errs.Length)
        let okRes = check "b1b-duckdb-ok.clef" (mkSource "DuckConfig array" + "\nlet invokeEmpty () : int = createConfig [||]\n")
        DimensionalCases.noErrors okRes
        let descriptors = BoundaryDeclarations.readDescriptors okRes.Graph
        Assert.Empty descriptors.Findings
        let fnDesc = Assert.Single descriptors.Functions
        Assert.NotEmpty fnDesc.RecordReferences
        let badRes = check "b1b-duckdb-bad.clef" (mkSource "OtherConfig array")
        let badDescriptors = BoundaryDeclarations.readDescriptors badRes.Graph
        Assert.Contains(badDescriptors.Findings, fun f ->
            f.Defect = BoundaryDeclarations.DeclarationDefect.Invalid
            && f.Message.Contains "the reference 'out_config' of 'duckdb_create_config' requires the declared record 'DuckConfig'")
        let badFn = Assert.Single badDescriptors.Functions
        Assert.Empty badFn.RecordReferences
        let scalarRes = check "b1b-duckdb-scalar.clef" (mkSource "DuckConfig")
        let scalarDescriptors = BoundaryDeclarations.readDescriptors scalarRes.Graph
        Assert.Contains(scalarDescriptors.Findings, fun f ->
            f.Defect = BoundaryDeclarations.DeclarationDefect.Invalid
            && f.Message.Contains "the reference 'out_config' of 'duckdb_create_config' requires the declared record 'DuckConfig'")
        let scalarFn = Assert.Single scalarDescriptors.Functions
        Assert.Empty scalarFn.RecordReferences

    [<Fact>]
    member _.``Step B1b.2 isolates string byte views from arrays, rejects mixed flow and OOB slices, forbids mutability, and reconciles RawBytes pointers``() =
        // (a) ReadOnlyView.ofString + int array [| 1000; 2000 |] coexist without element-range collision.
        let coexSrc =
            """
[<EntryPoint>]
let main _ =
    let bv = ReadOnlyView.ofString "hello"
    let arr = [| 1000; 2000 |]
    ReadOnlyView.get bv 0 + arr.[0]
"""
        let coexRes = BoundaryEmissionCases.B1bCheck("b1b2-coex.clef", coexSrc)
        DimensionalCases.noErrors coexRes
        let intKey = Clef.Compiler.NativeTypedTree.TypeIdentities.ofType Types.intType
        Assert.Equal(ValueRange.Bounded(1000I, 2000I), coexRes.Graph.ElementRanges.Value[intKey])
        let coexRev =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish coexRes.Graph
            |> Result.defaultWith (fun failures -> failwith (failures |> List.map _.Reason |> String.concat "; "))
        Assert.Empty(Fidelity.PSG.Integrity.check coexRev)
        let hasByteView =
            coexRev.Emission.Numeric.OccurrenceRepresentations.Values
            |> Seq.exists (function
                | Ok(Fidelity.PSG.ValueRepresentation.Buffer(None, Fidelity.PSG.ValueRepresentation.Scalar(Fidelity.PSG.SettledSlot.Integer(8, _)))) -> true
                | _ -> false)
        let hasWideArray =
            coexRev.Emission.Numeric.OccurrenceRepresentations.Values
            |> Seq.exists (function
                | Ok(Fidelity.PSG.ValueRepresentation.Buffer(None, Fidelity.PSG.ValueRepresentation.Scalar(Fidelity.PSG.SettledSlot.Integer(bits, _)))) when bits > 8 -> true
                | _ -> false)
        Assert.True(hasByteView, "Expected 8-bit byte-view carrier alongside wider int array.")
        Assert.True(hasWideArray, "Expected wider-than-8-bit carrier on [| 1000; 2000 |].")

        // (b1) Helper taking (v: ReadOnlyView<int>) called with ReadOnlyView.ofString keeps byte width.
        let helperSrc =
            """
let readFirst (v: ReadOnlyView<int>) : int = ReadOnlyView.get v 0

[<EntryPoint>]
let main _ =
    readFirst (ReadOnlyView.ofString "hello")
"""
        let helperRes = BoundaryEmissionCases.B1bCheck("b1b2-helper-byte.clef", helperSrc)
        DimensionalCases.noErrors helperRes
        let helperRev =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish helperRes.Graph
            |> Result.defaultWith (fun failures -> failwith (failures |> List.map _.Reason |> String.concat "; "))
        Assert.Empty(Fidelity.PSG.Integrity.check helperRev)

        // (b2) Mixed branch joining ofString and ofArray [| 1000 |] is refused cleanly.
        let mixedSrc =
            """
let choose (x: int) : ReadOnlyView<int> =
    if x > 0 then ReadOnlyView.ofString "a" else ReadOnlyView.ofArray [| 1000 |]

[<EntryPoint>]
let main _ =
    let a = choose 1
    let b = choose 0
    ReadOnlyView.length a + ReadOnlyView.length b
"""
        let mixedRes = BoundaryEmissionCases.B1bCheck("b1b2-mixed-view.clef", mixedSrc)
        Assert.True(
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish mixedRes.Graph |> Result.isError,
            "Expected mixed byte-backed/array-backed ReadOnlyView publication to be rejected.")
        Assert.Contains(mixedRes.Diagnostics, fun d -> d.Message.Contains "mix byte-backed and array-backed")

        // (c1) Valid non-FFI ReadOnlyView.slice emits proven IntegerRepresentationCoverage obligation.
        let okSliceSrc =
            """
[<EntryPoint>]
let main _ =
    let sub = ReadOnlyView.slice (ReadOnlyView.ofArray [| 10; 20; 30 |]) 1 2
    ReadOnlyView.get sub 0
"""
        let okSliceRes = BoundaryEmissionCases.B1bCheck("b1b2-slice-valid.clef", okSliceSrc)
        DimensionalCases.noErrors okSliceRes
        let okSliceRev =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish okSliceRes.Graph
            |> Result.defaultWith (fun failures -> failwith (failures |> List.map _.Reason |> String.concat "; "))
        Assert.Empty(Fidelity.PSG.Integrity.check okSliceRev)
        let graphSliceProofs =
            okSliceRes.Graph.Edges
            |> List.choose (fun e ->
                match e.Role with
                | Clef.Compiler.PSGSaturation.SemanticGraph.Types.EdgeRole.MemoryProof p -> Some p
                | _ -> None)
            |> List.filter (fun p ->
                match p.Body with
                | Clef.Compiler.PSGSaturation.SemanticGraph.Types.ObligationBody.IntegerRepresentationCoverage(lo, hi, minB, maxB)
                    when lo = 0I && hi = 3I && minB = 0I && maxB = 3I -> p.Proven
                | _ -> false)
        Assert.NotEmpty graphSliceProofs
        let revSliceObligations =
            okSliceRev.Obligations
            |> List.filter (fun o ->
                o.Kind = "memory-slice_bounds" &&
                match o.Body with
                | Fidelity.PSG.ObligationBody.IntegerRepresentationCoverage(lo, hi, minB, maxB) ->
                    lo = 0I && hi = 3I && minB = 0I && maxB = 3I
                | _ -> false)
        Assert.NotEmpty revSliceObligations

        // (c2) Out-of-bounds non-FFI ReadOnlyView.slice is refused.
        let oobSliceSrc =
            """
[<EntryPoint>]
let main _ =
    let sub = ReadOnlyView.slice (ReadOnlyView.ofArray [| 10; 20 |]) 1 2
    ReadOnlyView.length sub
"""
        let oobSliceRes = BoundaryEmissionCases.B1bCheck("b1b2-slice-nonffi-oob.clef", oobSliceSrc)
        Assert.True(
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish oobSliceRes.Graph |> Result.isError,
            "Expected non-FFI out-of-bounds ReadOnlyView.slice publication to be rejected.")
        Assert.Contains(oobSliceRes.Diagnostics, fun d -> d.Message.Contains "exceed settled source extent")

        // (d) Mutable IndexSet / ElementAddress targeting ReadOnlyView is refused.
        let mutTemplateSrc =
            """
[<EntryPoint>]
let main _ =
    let arr = [| 10; 20 |]
    let rv = ReadOnlyView.ofArray [| 10; 20 |]
    arr.[0] <- 30
    ReadOnlyView.get rv 0 + Array.get arr 0
"""
        let mutRes = BoundaryEmissionCases.B1bCheck("b1b2-ro-mut-check.clef", mutTemplateSrc)
        DimensionalCases.noErrors mutRes
        let rvId =
            mutRes.Graph.Nodes.Values
            |> Seq.pick (fun n ->
                if n.IsReachable then
                    match n.Type with
                    | NativeType.TApp(tc, [_]) when Types.isReadOnlyViewTypeCon tc -> Some n.Id
                    | _ -> None
                else None)
        let tamperedNodes =
            mutRes.Graph.Nodes
            |> Map.map (fun _ n ->
                match n.Kind with
                | SemanticKind.IndexSet(_, idx, value) ->
                    { n with Kind = SemanticKind.IndexSet(rvId, idx, value); Children = [rvId; idx; value] }
                | _ -> n)
        let settledTampered =
            { mutRes.Graph with Nodes = tamperedNodes }
            |> Clef.Compiler.Nanopass.OrdinaryDemand.normalize
            |> Clef.Compiler.Nanopass.NumericSettlement.normalize
            |> Clef.Compiler.Nanopass.MemorySettlement.normalize
        match Clef.Compiler.PSGSaturation.SemanticGraph.MemoryPublication.project settledTampered with
        | Ok _ -> failwith "Expected IndexSet on ReadOnlyView to be rejected."
        | Error failures ->
            Assert.Contains(failures, fun f -> f.Reason.Contains "read-only")

        // (e) Value Pointer RawBytes accepts wide ReadOnlyView<int> and scales byte extent; Value Pointer Utf8Text rejects wide elements.
        let ptrPrelude contentCase =
            $"""
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = {{ Name: string; Type: TypeRef; PassBy: PassBy }}
type FunctionDescriptor = {{ CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }}
type ExternalExecutionHypothesis = {{ Identity: string; Version: string; Source: string }}
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = RawBytes | Utf8Text
type BufferRetention = | DuringCall
type ReadOnlyBufferDescriptor = {{ Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }}

[<FidelityExtern("c", "ptr_write_raw")>]
let writePtr (buf: ReadOnlyView<int>) (len: int) : int = NativeDefault.zeroed ()
let writePtrDescriptor: Expr<FunctionDescriptor> = <@ {{
    CName = "ptr_write_raw"
    Parameters = [| {{ Name = "buf"; Type = Pointer 64; PassBy = Value }}; {{ Name = "len"; Type = Integer (Signed, 32); PassBy = Value }} |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared }} @>
let writePtrReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {{
    Binding = "BoundaryFixture.writePtr"; Parameter = 0
    Extent = ExplicitCount 1; Content = {contentCase}; Retention = DuringCall
    Hypothesis = {{ Identity = "test.ptr.ro"; Version = "1"; Source = "b1b2-ptr" }} }} @>

[<EntryPoint>]
let main _ =
    let wide = [| 1000; 0 |]
    writePtr (ReadOnlyView.ofArray wide) 2
"""
        let rawOkRes = BoundaryEmissionCases.B1bCheck("b1b2-ptr-raw-ok.clef", ptrPrelude "RawBytes")
        DimensionalCases.noErrors rawOkRes
        let rawOkProj = BoundaryEmissionFixture.project rawOkRes.Graph
        let rawRow = (Assert.Single rawOkProj.ReadOnlyBufferUses).Value
        match rawRow.Crossing with
        | Clef.Compiler.PSGSaturation.SemanticGraph.Types.BoundaryReadOnlyBufferCrossing.ExplicitZeroCopy(_, _, cap, _) ->
            Assert.Equal(8I, cap)
            let extentObs =
                Clef.Compiler.Nanopass.ObligationDischarge.ofGraph rawOkRes.Graph
                |> List.pick (fun o ->
                    match o.Body with
                    | Clef.Compiler.PSGSaturation.SemanticGraph.Types.ObligationBody.ZeroCopyBufferExtent m when m.ExtentCapacity = 8I -> Some o
                    | _ -> None)
            let smt = Clef.Compiler.Nanopass.ObligationDischarge.smtLib [extentObs]
            Assert.Contains("(<= (* 2 4) 8)", smt)
        | _ -> failwith "Expected ExplicitZeroCopy for RawBytes Value Pointer."

        let utf8BadRes = BoundaryEmissionCases.B1bCheck("b1b2-ptr-utf8-bad.clef", ptrPrelude "Utf8Text")
        Assert.Contains(BoundaryEmissionFixture.rejected utf8BadRes.Graph, fun f -> f.Reason.Contains "CCS8424:")

        // (f1) Mutable ReadOnlyView reassignment between guard and slice must not reuse guard proof.
        let mutReassignSliceSrc =
            """
[<EntryPoint>]
let main _ =
    let mutable v = ReadOnlyView.ofArray [| 1; 2; 3; 4; 5 |]
    let sub =
        if ReadOnlyView.length v >= 5 then
            v <- ReadOnlyView.ofArray [| 1 |]
            ReadOnlyView.slice v 0 5
        else ReadOnlyView.slice v 0 0
    ReadOnlyView.length sub
"""
        let mutSliceGuardRes = BoundaryEmissionCases.B1bCheck("b1b2-mut-slice-guard.clef", mutReassignSliceSrc)
        Assert.True(
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish mutSliceGuardRes.Graph |> Result.isError,
            "Expected slice across mutable ReadOnlyView reassignment to be rejected.")
        Assert.Contains(mutSliceGuardRes.Diagnostics, fun d -> d.Message.Contains "settled source extent or dominating length guard")

        // (f2) Mutable ReadOnlyView tracks byte provenance and rejects mixed byte/array reassignments.
        let mutByteOkSrc =
            """
[<EntryPoint>]
let main _ =
    let mutable v = ReadOnlyView.ofString "hello"
    v <- ReadOnlyView.ofString "world"
    if ReadOnlyView.length v > 0 then ReadOnlyView.get v 0 else 0
"""
        let mutByteOkRes = BoundaryEmissionCases.B1bCheck("b1b2-mut-byte-ok.clef", mutByteOkSrc)
        DimensionalCases.noErrors mutByteOkRes
        let mutByteOkRev =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish mutByteOkRes.Graph
            |> Result.defaultWith (fun failures -> failwith (failures |> List.map _.Reason |> String.concat "; "))
        Assert.Empty(Fidelity.PSG.Integrity.check mutByteOkRev)
        let mutHasByteCarrier =
            mutByteOkRev.Emission.Numeric.OccurrenceRepresentations.Values
            |> Seq.exists (function
                | Ok(Fidelity.PSG.ValueRepresentation.Buffer(None, Fidelity.PSG.ValueRepresentation.Scalar(Fidelity.PSG.SettledSlot.Integer(8, _)))) -> true
                | _ -> false)
        Assert.True(mutHasByteCarrier, "Expected 8-bit byte-view carrier on mutable string-backed ReadOnlyView.")

        let mutMixedSrc =
            """
[<EntryPoint>]
let main _ =
    let mutable v = ReadOnlyView.ofString "hello"
    v <- ReadOnlyView.ofArray [| 1000; 2000 |]
    ReadOnlyView.length v
"""
        let mutMixedRes = BoundaryEmissionCases.B1bCheck("b1b2-mut-mixed.clef", mutMixedSrc)
        Assert.True(
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish mutMixedRes.Graph |> Result.isError,
            "Expected mutable ReadOnlyView mixing ofString and ofArray to be rejected.")
        Assert.Contains(mutMixedRes.Diagnostics, fun d -> d.Message.Contains "mix byte-backed and array-backed")

        // (f3) Tuple projection preserves ByteBacked provenance; joining ByteBacked with opaque Unknown parameter is rejected as MixedConflict.
        let tupleByteOkSrc =
            """
[<EntryPoint>]
let main _ =
    let pair = (ReadOnlyView.ofString "hi", 42)
    let (bv, _) = pair
    if ReadOnlyView.length bv > 0 then ReadOnlyView.get bv 0 else 0
"""
        let tupleByteOkRes = BoundaryEmissionCases.B1bCheck("b1b2-tuple-byte-ok.clef", tupleByteOkSrc)
        DimensionalCases.noErrors tupleByteOkRes
        let tupleByteOkRev =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish tupleByteOkRes.Graph
            |> Result.defaultWith (fun failures -> failwith (failures |> List.map _.Reason |> String.concat "; "))
        Assert.Empty(Fidelity.PSG.Integrity.check tupleByteOkRev)

        let byteVsUnknownSrc =
            """
let choose (flag: bool) (unknownView: ReadOnlyView<int>) : int =
    let v = if flag then ReadOnlyView.ofString "hi" else unknownView
    ReadOnlyView.length v
"""
        let byteVsUnknownRes =
            match parseAndCheck byteVsUnknownSrc "b1b2-byte-vs-unknown.clef" with
            | Success r | CheckFailure r -> r
            | ParseFailure errs -> failwithf "%A" errs
        let byteVsUnknownClass =
            let classifier = Clef.Compiler.Baker.Ingredients.ArrayShapes.readOnlyViewClassifier byteVsUnknownRes.Graph
            byteVsUnknownRes.Graph.Nodes.Values
            |> Seq.choose (fun n ->
                match n.Kind with
                | SemanticKind.IfThenElse _ -> Some(classifier n.Id)
                | _ -> None)
            |> Seq.toList
        Assert.Contains(Clef.Compiler.Baker.Ingredients.ArrayShapes.ReadOnlyViewProvenance.MixedConflict, byteVsUnknownClass)

        // (f4) Dominating length guard tightens a conservative 0I shape lower bound for ReadOnlyView.slice.
        let guardTightenSliceSrc =
            """
let sliceWhenAtLeast3 (flag: bool) : int =
    let v =
        if flag then ReadOnlyView.ofArray [| 10; 20; 30; 40 |]
        else ReadOnlyView.ofArray [| 10 |]
    let sub =
        if ReadOnlyView.length v >= 3 then ReadOnlyView.slice v 0 3
        else ReadOnlyView.slice v 0 1
    ReadOnlyView.length sub

[<EntryPoint>]
let main _ =
    sliceWhenAtLeast3 true + sliceWhenAtLeast3 false
"""
        let guardTightenRes = BoundaryEmissionCases.B1bCheck("b1b2-guard-tighten-slice.clef", guardTightenSliceSrc)
        DimensionalCases.noErrors guardTightenRes
        let guardTightenRev =
            Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish guardTightenRes.Graph
            |> Result.defaultWith (fun failures -> failwith (failures |> List.map _.Reason |> String.concat "; "))
        Assert.Empty(Fidelity.PSG.Integrity.check guardTightenRev)

        // (f5) UncountedNulTerminated with RawBytes and multi-byte element representation fails with CCS8424.
        let nulWideRawSrc =
            (ptrPrelude "RawBytes")
                .Replace("Extent = ExplicitCount 1", "Extent = UncountedNulTerminated")
                .Replace("let wide = [| 1000; 0 |]", "let wide = [| 1000; 65; 0 |]")
        let nulWideRawRes = BoundaryEmissionCases.B1bCheck("b1b2-nul-wide-raw-bad.clef", nulWideRawSrc)
        Assert.Contains(BoundaryEmissionFixture.rejected nulWideRawRes.Graph, fun f ->
            f.Reason.Contains "CCS8424:" && f.Reason.Contains "single-byte element representation")

    [<Fact>]
    member _.``M10 SharedBufferPlacement and zero-copy view use publish current schema rows, discharge obligations, and refuse FS9220-FS9223``() =
        let authoritySource =
            SourcePlatformFixture.authority
                .Replace("type TargetCore = { Arch: string; Os: string; Runtime: string; Triple: string; Widths: WidthDeclaration array; Representations: Representation array }",
                         "type TargetCore = { Arch: string; Os: string; Runtime: string; Triple: string; Endianness: string; WordSizeBits: int; Widths: WidthDeclaration array; Representations: Representation array }")
                .Replace("type MemorySpace = { Name: string; Kind: string; Capacity: int; Alignment: int; Granularity: int; Growth: string; Access: string; Base: int option }",
                         "type MemorySpace = { Name: string; Kind: string; Capacity: int; Alignment: int; Granularity: int; Growth: string; Access: string; Base: int option; Notes: string; MapKind: string; Since: string; Until: string }")
                .Replace("let rodata = { Name = \"rodata\"; Kind = \"rodata\"; Capacity = 4096; Alignment = 16; Granularity = 16; Growth = \"fixed\"; Access = \"r\"; Base = None }",
                         "let rodata = { Name = \"rodata\"; Kind = \"rodata\"; Capacity = 4096; Alignment = 16; Granularity = 16; Growth = \"fixed\"; Access = \"r\"; Base = None; Notes = \"\"; MapKind = \"\"; Since = \"\"; Until = \"\" }")
                .Replace("Runtime = \"freestanding\"; Triple = \"x86_64-unknown-linux-gnu\"",
                         "Runtime = \"libc\"; Triple = \"x86_64-unknown-linux-gnu\"; Endianness = \"little\"; WordSizeBits = 64")
                .Replace(
                    "type BoundarySurface = { Endpoints: Endpoint array }\n",
                    "type BoundarySurface = { Endpoints: Endpoint array }\ntype BufferSchema = { Name: string; Schema: string; Capacity: int; Framing: string; Delimiter: int; TrimDelimiter: bool; Space: string; Lifetime: string; Access: string; Slot: int }\n")
                .Replace(
                    "type PlatformDescription = { Id: string; Core: TargetCore option; Spaces: MemorySpace array; ProgramLifetime: ProgramLifetimeSpaces option; Surfaces: BoundarySurface array }",
                    "type PlatformDescription = { Id: string; Core: TargetCore option; Spaces: MemorySpace array; ProgramLifetime: ProgramLifetimeSpaces option; Surfaces: BoundarySurface array; Buffers: BufferSchema array }")
                .Replace(
                    "Spaces = [| rodata |]; ProgramLifetime = Some { Immutable = \"rodata\"; Mutable = None }; Surfaces = [| { Endpoints = [| write |] } |]",
                    "Spaces = [| rodata; { Name = \"shared_mmap\"; Kind = \"view-backed\"; Capacity = 65536; Alignment = 16; Granularity = 16; Growth = \"fixed\"; Access = \"rw\"; Base = None; Notes = \"\"; MapKind = \"\"; Since = \"\"; Until = \"\" } |]; ProgramLifetime = Some { Immutable = \"rodata\"; Mutable = None }; Surfaces = [| { Endpoints = [| write |] } |]; Buffers = [| { Name = \"ring_schema\"; Schema = \"RingSlot\"; Capacity = 4096; Framing = \"fixed\"; Delimiter = -1; TrimDelimiter = false; Space = \"shared_mmap\"; Lifetime = \"scope\"; Access = \"rw\"; Slot = 0 } |]")
        let mkSharedSource (placementOverrides: string -> string) =
            let basePlacement =
                """module SharedBufferFixture

type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }

type BitFieldDescriptor = { Name: string; Position: int; Width: int; Access: string }
type FieldDescriptor = { Name: string; Offset: int; Repr: string; Count: int; Access: string; BitFields: BitFieldDescriptor array; Documentation: string option }
type PeripheralLayout = { Size: int; Alignment: int; Fields: FieldDescriptor array }
type StructDescriptor = { Name: string; Layout: PeripheralLayout; MayAlias: bool; Documentation: string option }
type MemorySpaceDescriptor = {
    Space: string
    MemoryRegion: string
    Access: string
    ByteOrder: string
    ElementSize: int
    ElementCount: int
    RegionByteExtent: int
    RegionAlignment: int
    RegionLifetimeDepth: int
    LibraryRetentionDepth: int
}
type ViewLayoutDescriptor = { Schema: string; Element: string; Alignment: int; Access: string }
type SharedBufferPlacement = {
    Name: string
    SpaceDescriptor: MemorySpaceDescriptor
    SpaceOffset: int
    StructLayout: StructDescriptor
    ViewLayout: ViewLayoutDescriptor
    MeasuredElementSize: int
    LayoutAlignment: int
    LayoutByteOrder: string
    HasRawPointerFields: bool
    HasVerifiedExports: bool
    MappedDepth: int
    FirstUseDepth: int
    LastUseDepth: int
    LibraryRetentionEndDepth: int
    UnmapDepth: int
    LeakedAtExit: bool
    ConcurrentClefMutation: bool
    LibraryMutatesBuffer: bool
    OverlappingMutableShare: bool
    MaxAccessedElementIndex: int
}
type SharedBufferRegionDescriptor = {
    Placement: string
    Acquire: string
    Release: string option
    Sync: string array
    ForeignUses: string array
}

type RingSlot = { Seq: int; Payload: int }

let ringLayoutDescriptor: Expr<StructDescriptor> = <@ {
    Name = "RingSlot"
    Layout = {
        Size = 8
        Alignment = 4
        Fields = [|
            { Name = "Seq"; Offset = 0; Repr = "i32"; Count = 1; Access = "rw"; BitFields = [||]; Documentation = None }
            { Name = "Payload"; Offset = 4; Repr = "i32"; Count = 1; Access = "rw"; BitFields = [||]; Documentation = None }
        |]
    }
    MayAlias = false
    Documentation = None
} @>

let ringPlacementDescriptor: Expr<SharedBufferPlacement> = <@ {
    Name = "ring_slot"
    SpaceDescriptor = {
        Space = "shared_mmap"
        MemoryRegion = "dma"
        Access = "ExclusiveMutable"
        ByteOrder = "little"
        ElementSize = 8
        ElementCount = 16
        RegionByteExtent = 128
        RegionAlignment = 16
        RegionLifetimeDepth = 2
        LibraryRetentionDepth = 3
    }
    SpaceOffset = 0
    StructLayout = {
        Name = "RingSlot"
        Layout = {
            Size = 8
            Alignment = 4
            Fields = [|
                { Name = "Seq"; Offset = 0; Repr = "i32"; Count = 1; Access = "rw"; BitFields = [||]; Documentation = None }
                { Name = "Payload"; Offset = 4; Repr = "i32"; Count = 1; Access = "rw"; BitFields = [||]; Documentation = None }
            |]
        }
        MayAlias = false
        Documentation = None
    }
    ViewLayout = {
        Schema = "ring_schema"
        Element = "i32"
        Alignment = 4
        Access = "rw"
    }
    MeasuredElementSize = 8
    LayoutAlignment = 4
    LayoutByteOrder = "little"
    HasRawPointerFields = false
    HasVerifiedExports = true
    MappedDepth = 1
    FirstUseDepth = 2
    LastUseDepth = 3
    LibraryRetentionEndDepth = 4
    UnmapDepth = 5
    LeakedAtExit = false
    ConcurrentClefMutation = false
    LibraryMutatesBuffer = false
    OverlappingMutableShare = false
    MaxAccessedElementIndex = 15
} @>

let ringRegionDescriptor: Expr<SharedBufferRegionDescriptor> = <@ {
    Placement = "ring_slot"
    Acquire = "SharedBufferFixture.mmapRing"
    Release = Some "SharedBufferFixture.munmapRing"
    Sync = [| "SharedBufferFixture.msyncRing" |]
    ForeignUses = [| "SharedBufferFixture.ringKick" |]
} @>

[<FidelityExtern("c", "mmap_ring")>]
let mmapRing (fd: int) : RingSlot = NativeDefault.zeroed ()
let mmapRingDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "mmap_ring"
    Parameters = [| { Name = "fd"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "msync_ring")>]
let msyncRing (slot: RingSlot) : unit = NativeDefault.zeroed ()
let msyncRingDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "msync_ring"
    Parameters = [| { Name = "slot"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "ring_kick")>]
let ringKick (slot: RingSlot) : unit = NativeDefault.zeroed ()
let ringKickDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "ring_kick"
    Parameters = [| { Name = "slot"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "munmap_ring")>]
let munmapRing (slot: RingSlot) : unit = NativeDefault.zeroed ()
let munmapRingDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "munmap_ring"
    Parameters = [| { Name = "slot"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<EntryPoint>]
let main _ =
    let slot = mmapRing 3
    let projected = slot.Seq
    msyncRing slot
    munmapRing slot
    if projected = 0 then 0 else 1
"""
            placementOverrides basePlacement
        let runCaseWithAuthority (auth: string) (placementOverrides: string -> string) =
            SourcePlatformFixture.checkProjectWithMemoryPolicy "stack_only" [] auth (mkSharedSource placementOverrides)
        let runCase (placementOverrides: string -> string) =
            runCaseWithAuthority authoritySource placementOverrides

        let okRes = runCase id
        DimensionalCases.noErrors okRes
        let okProj = BoundaryEmissionFixture.project okRes.Graph
        let placementDecl = Assert.Single okProj.SharedBufferPlacements.Values
        Assert.Equal("ring_slot", placementDecl.Placement.Name)
        Assert.Equal("ring_slot", placementDecl.RegionDescriptor.Placement)
        Assert.Equal("SharedBufferFixture.mmapRing", placementDecl.RegionDescriptor.Acquire)
        Assert.Equal(5, placementDecl.Obligations.Length)
        let viewUse = Assert.Single okProj.SharedBufferViewUses.Values
        Assert.Equal(0, viewUse.Copies)
        Assert.Equal(SettledSlot.InlineBytes(8, 4), viewUse.ElementSlot)
        Assert.Equal(placementDecl.Identity, viewUse.PlacementDeclaration)
        Assert.NotEqual(viewUse.ExtentObligation, viewUse.SpaceExtentObligation)
        Assert.True(viewUse.RegionReleaseCall.IsSome)
        Assert.Single(viewUse.SyncCalls) |> ignore
        Assert.True(okProj.Calls.ContainsKey viewUse.RegionAcquisitionCall)
        match viewUse.RegionReleaseCall with
        | Some rel -> Assert.True(okProj.Calls.ContainsKey rel)
        | None -> Assert.Fail("Expected RegionReleaseCall")
        Assert.All(viewUse.SyncCalls, fun sc -> Assert.True(okProj.Calls.ContainsKey sc))
        let okRevRes = Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish okRes.Graph
        Assert.True(Result.isOk okRevRes)
        match okRevRes with
        | Ok okRev ->
            Assert.Equal(Fidelity.PSG.Revision.Schema, okRev.Header.Schema)
            Assert.Empty(Fidelity.PSG.Integrity.check okRev)
            let revPlacement = Assert.Single okRev.Emission.Boundary.SharedBufferPlacements.Values
            Assert.Equal(5, revPlacement.Obligations.Length)
            let revViewUse = Assert.Single okRev.Emission.Boundary.SharedBufferViewUses.Values
            Assert.Equal(0, revViewUse.Copies)
            Assert.Equal(Fidelity.PSG.SettledSlot.InlineBytes(8, 4), revViewUse.ElementSlot)
            Assert.NotEqual(revViewUse.ExtentObligation, revViewUse.SpaceExtentObligation)
            Assert.Single(revViewUse.SyncCalls) |> ignore
            Assert.True(okRev.Emission.Boundary.Calls.ContainsKey revViewUse.RegionAcquisitionCall)
        | Error failures ->
            Assert.Empty(failures)
        let sharedClaimsOf graph =
            Clef.Compiler.Nanopass.ObligationDischarge.ofGraph graph
            |> List.filter (fun ob ->
                match ob.Body with
                | ObligationBody.SharedBufferPlacementObligation _ -> true
                | _ -> false)
        let sharedClaims = sharedClaimsOf okRes.Graph
        Assert.Equal(5, sharedClaims.Length)
        let dischargeRes = Clef.Compiler.Nanopass.ObligationDischarge.discharge sharedClaims
        Assert.True(Result.isOk dischargeRes)
        match dischargeRes with
        | Ok receipt ->
            Assert.Equal(5, receipt.Premises.Length)
            Assert.All(receipt.Premises, fun pr -> Assert.Equal("sat", pr.Verdict))
            Assert.Equal(84, receipt.NonVacuity.Length)
            Assert.DoesNotContain(receipt.NonVacuity, fun nv -> nv.Clause |> Option.exists (fun c -> c.StartsWith("clause_")))
            Assert.All(receipt.NonVacuity, fun nv -> Assert.Equal("sat", nv.Verdict))
            Assert.Equal(5, receipt.Evidence.Length)
            Assert.All(receipt.Evidence, fun ev -> Assert.Equal("unsat", ev.Verdict))
        | Error reason ->
            Assert.Equal("", reason)

        // Both roots check the same declaration. Only the explicit call can admit its duties.
        let withRingHelper entry (source: string) =
            source.Replace("[<EntryPoint>]\nlet main _ =", "let exerciseRing () =") +
                "\n[<EntryPoint>]\nlet main _ = " + entry + "\n"
        let unusedRes = runCase (withRingHelper "0")
        let calledRes = runCase (withRingHelper "exerciseRing ()")
        DimensionalCases.noErrors calledRes
        Assert.Equal<string list>(sharedClaims |> List.map _.Id, sharedClaimsOf calledRes.Graph |> List.map _.Id)
        DimensionalCases.noErrors unusedRes
        Assert.Empty(sharedClaimsOf unusedRes.Graph)
        let unusedProj = BoundaryEmissionFixture.project unusedRes.Graph
        Assert.Empty(unusedProj.SharedBufferPlacements.Values)
        Assert.True(unusedProj.SharedBufferViewUses.IsEmpty)
        let unusedRevRes = Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish unusedRes.Graph
        Assert.True(Result.isOk unusedRevRes)
        match unusedRevRes with
        | Ok unusedRev ->
            Assert.Empty(Fidelity.PSG.Integrity.check unusedRev)
            Assert.Empty(unusedRev.Emission.Boundary.SharedBufferPlacements.Values)
            Assert.True(unusedRev.Emission.Boundary.SharedBufferViewUses.IsEmpty)
        | Error failures ->
            Assert.Empty(failures)

        // Cross-module unused placement check (GA-C4-R4-1): RingSlot + ringPlacementDescriptor in a library module, ConsumerApp with main _ = 0
        let libPlacementSource =
            let baseSrc = mkSharedSource id
            let idx = baseSrc.IndexOf("[<EntryPoint>]")
            if idx >= 0 then baseSrc.Substring(0, idx) else baseSrc
        let crossModuleUnusedRes =
            SourcePlatformFixture.checkProjectWithMemoryPolicy "stack_only" [ ("SharedBufferFixture.clef", libPlacementSource) ] authoritySource "module ConsumerApp\n\n[<EntryPoint>]\nlet main _ = 0\n"
        DimensionalCases.noErrors crossModuleUnusedRes
        Assert.Empty(sharedClaimsOf crossModuleUnusedRes.Graph)
        let crossModuleUnusedProj = BoundaryEmissionFixture.project crossModuleUnusedRes.Graph
        Assert.Empty(crossModuleUnusedProj.SharedBufferPlacements.Values)
        Assert.True(crossModuleUnusedProj.SharedBufferViewUses.IsEmpty)
        let crossModuleUnusedRevRes = Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish crossModuleUnusedRes.Graph
        Assert.True(Result.isOk crossModuleUnusedRevRes)
        match crossModuleUnusedRevRes with
        | Ok crossUnusedRev ->
            Assert.Empty(Fidelity.PSG.Integrity.check crossUnusedRev)
            Assert.Empty(crossUnusedRev.Emission.Boundary.SharedBufferPlacements.Values)
            Assert.True(crossUnusedRev.Emission.Boundary.SharedBufferViewUses.IsEmpty)
        | Error failures ->
            Assert.Empty(failures)

        // Positive multi-placement sharing the same RingSlot record type (F3)
        let multiPlacementSource (s: string) =
                let idx = s.IndexOf("[<EntryPoint>]")
                let auxDecls =
                    """
let ringPlacementAuxDescriptor: Expr<SharedBufferPlacement> = <@ {
    Name = "ring_slot_aux"
    SpaceDescriptor = {
        Space = "shared_mmap"
        MemoryRegion = "dma"
        Access = "ExclusiveMutable"
        ByteOrder = "little"
        ElementSize = 8
        ElementCount = 16
        RegionByteExtent = 128
        RegionAlignment = 16
        RegionLifetimeDepth = 2
        LibraryRetentionDepth = 3
    }
    SpaceOffset = 128
    StructLayout = {
        Name = "RingSlot"
        Layout = {
            Size = 8
            Alignment = 4
            Fields = [|
                { Name = "Seq"; Offset = 0; Repr = "i32"; Count = 1; Access = "rw"; BitFields = [||]; Documentation = None }
                { Name = "Payload"; Offset = 4; Repr = "i32"; Count = 1; Access = "rw"; BitFields = [||]; Documentation = None }
            |]
        }
        MayAlias = false
        Documentation = None
    }
    ViewLayout = {
        Schema = "ring_schema"
        Element = "i32"
        Alignment = 4
        Access = "rw"
    }
    MeasuredElementSize = 8
    LayoutAlignment = 4
    LayoutByteOrder = "little"
    HasRawPointerFields = false
    HasVerifiedExports = true
    MappedDepth = 1
    FirstUseDepth = 2
    LastUseDepth = 3
    LibraryRetentionEndDepth = 4
    UnmapDepth = 5
    LeakedAtExit = false
    ConcurrentClefMutation = false
    LibraryMutatesBuffer = false
    OverlappingMutableShare = false
    MaxAccessedElementIndex = 15
} @>

let ringRegionAuxDescriptor: Expr<SharedBufferRegionDescriptor> = <@ {
    Placement = "ring_slot_aux"
    Acquire = "SharedBufferFixture.mmapRingAux"
    Release = Some "SharedBufferFixture.munmapRingAux"
    Sync = [| "SharedBufferFixture.msyncRingAux" |]
    ForeignUses = [||]
} @>

[<FidelityExtern("c", "mmap_ring_aux")>]
let mmapRingAux (fd: int) : RingSlot = NativeDefault.zeroed ()
let mmapRingAuxDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "mmap_ring_aux"
    Parameters = [| { Name = "fd"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "msync_ring_aux")>]
let msyncRingAux (slot: RingSlot) : unit = NativeDefault.zeroed ()
let msyncRingAuxDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "msync_ring_aux"
    Parameters = [| { Name = "slot"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "munmap_ring_aux")>]
let munmapRingAux (slot: RingSlot) : unit = NativeDefault.zeroed ()
let munmapRingAuxDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "munmap_ring_aux"
    Parameters = [| { Name = "slot"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<EntryPoint>]
let main _ =
    let slotA = mmapRing 3
    let slotB = mmapRingAux 4
    let vA = slotA.Seq
    let vB = slotB.Payload
    msyncRing slotA
    msyncRingAux slotB
    munmapRing slotA
    munmapRingAux slotB
    if vA + vB = 0 then 0 else 1
"""
                let prefix = if idx >= 0 then s.Substring(0, idx) else s
                prefix + auxDecls
        let multiPlacementRes = runCase multiPlacementSource
        let ambiguousAcquire =
            runCase (fun source ->
                (multiPlacementSource source).Replace("Acquire = \"SharedBufferFixture.mmapRingAux\"", "Acquire = \"SharedBufferFixture.mmapRing\""))
        Assert.Contains(BoundaryEmissionFixture.rejected ambiguousAcquire.Graph, fun row ->
            row.Reason.Contains "FS9220: shared-buffer region descriptor call-role binding is shared across placements")
        DimensionalCases.noErrors multiPlacementRes
        let multiProj = BoundaryEmissionFixture.project multiPlacementRes.Graph
        Assert.Equal(2, multiProj.SharedBufferPlacements.Count)
        Assert.Equal(2, multiProj.SharedBufferViewUses.Count)
        let multiPlacementByName =
            multiProj.SharedBufferPlacements.Values
            |> Seq.map (fun p -> p.Placement.Name, p)
            |> Map.ofSeq
        let viewUsesByPlacement =
            multiProj.SharedBufferViewUses.Values
            |> Seq.map (fun vu -> vu.PlacementDeclaration, vu)
            |> Map.ofSeq
        match Map.tryFind "ring_slot" multiPlacementByName, Map.tryFind "ring_slot_aux" multiPlacementByName with
        | Some pPrimary, Some pAux ->
            Assert.Equal("SharedBufferFixture.mmapRing", pPrimary.RegionDescriptor.Acquire)
            Assert.Equal("SharedBufferFixture.mmapRingAux", pAux.RegionDescriptor.Acquire)
            match Map.tryFind pPrimary.Identity viewUsesByPlacement, Map.tryFind pAux.Identity viewUsesByPlacement with
            | Some vuPrimary, Some vuAux ->
                Assert.Equal(pPrimary.Identity, vuPrimary.PlacementDeclaration)
                Assert.Equal(pAux.Identity, vuAux.PlacementDeclaration)
                Assert.NotEqual(vuPrimary.RegionAcquisitionCall, vuAux.RegionAcquisitionCall)
                match multiProj.Calls.TryFind vuPrimary.RegionAcquisitionCall |> Option.bind (fun c -> multiProj.Imports.TryFind c.Import),
                      multiProj.Calls.TryFind vuAux.RegionAcquisitionCall |> Option.bind (fun c -> multiProj.Imports.TryFind c.Import) with
                | Some impPrimary, Some impAux ->
                    Assert.Equal("mmap_ring", impPrimary.Symbol)
                    Assert.Equal("mmap_ring_aux", impAux.Symbol)
                    Assert.Equal((BoundaryEmissionFixture.binding "mmapRing" multiPlacementRes.Graph).Id, impPrimary.Binding)
                    Assert.Equal((BoundaryEmissionFixture.binding "mmapRingAux" multiPlacementRes.Graph).Id, impAux.Binding)
                | _ -> Assert.Fail("Expected both RegionAcquisitionCall nodes to resolve through multiProj.Calls and multiProj.Imports.")
            | _ -> Assert.Fail("Expected one SharedBufferViewUse row per placement identity.")
        | _ -> Assert.Fail("Expected both 'ring_slot' and 'ring_slot_aux' placement declarations.")

        let scopedPlacementSource entry source =
            let both = multiPlacementSource source
            let entryStart = both.IndexOf("[<EntryPoint>]")
            let program = """
let usePrimary () =
    let slot = mmapRing 3
    let projected = slot.Seq
    msyncRing slot
    munmapRing slot
    if projected = 0 then 0 else 1

let useAuxiliary () =
    let slot = mmapRingAux 4
    let projected = slot.Payload
    msyncRingAux slot
    munmapRingAux slot
    if projected = 0 then 0 else 1

[<EntryPoint>]
let main _ =
"""
            both.Substring(0, entryStart) + program + entry
        let activePlacement = runCase (scopedPlacementSource "    let _ = useAuxiliary ()\n    usePrimary ()\n")
        let dormantPlacement = runCase (scopedPlacementSource "    usePrimary ()\n")
        DimensionalCases.noErrors activePlacement
        DimensionalCases.noErrors dormantPlacement
        let warmPlacement =
            match Clef.Compiler.PSGSaturation.SemanticGraph.Rebuild.rebuildSelective activePlacement.Graph dormantPlacement.Graph with
            | Result.Ok (graph, _, _) -> graph
            | Result.Error failure -> failwithf "Selective shared-buffer retirement failed: %A" failure
        let preparedPlacement =
            match Clef.Compiler.PSGSaturation.SemanticGraph.WitnessEmission.prepare warmPlacement with
            | Result.Ok graph -> graph
            | Result.Error failures -> failwithf "Retired shared-buffer view invalidated the witness: %A" failures
        let warmRevision =
            match Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish preparedPlacement with
            | Result.Ok revision -> revision
            | Result.Error failures -> failwithf "Shared-buffer retirement could not publish: %A" failures
        Assert.Empty(Fidelity.PSG.Integrity.check warmRevision)
        let warmView = Assert.Single warmRevision.Emission.Boundary.SharedBufferViewUses.Values
        let warmPlacementRow = Assert.Single warmRevision.Emission.Boundary.SharedBufferPlacements.Values
        Assert.Equal("ring_slot", warmPlacementRow.Placement.Name)
        Assert.Equal(warmPlacementRow.Identity, warmView.PlacementDeclaration)
        let canonicalClaims graph =
            sharedClaimsOf graph
            |> List.map (fun claim -> claim.Id, claim.Logic, claim.Statement, claim.Refs)
            |> List.sort
        Assert.Equal<(string * string * string * string list) list>(
            canonicalClaims dormantPlacement.Graph, canonicalClaims preparedPlacement)

        let barePlat : BAREWire.Platform.PlatformDescription =
            { Id = "linux_x86_64"
              DisplayName = "linux_x86_64"
              Substrate = ""
              Core =
                  Some
                      { Os = "linux"
                        Arch = "x86_64"
                        WordSizeBits = 64
                        Endianness = placementDecl.PlatformEndianness
                        Runtime = "libc"
                        Triple = "x86_64-unknown-linux-gnu"
                        CpuModel = ""
                        Widths = [||]
                        Representations = [||] }
              Spaces = [| placementDecl.Space |]
              ProgramLifetime = None
              Buffers = [| placementDecl.BufferSchema |]
              Surfaces = [||]
              Transports = [||]
              Lifecycle = { Clocks = [||]; Resets = [||]; Entry = ""; Teardown = ""; Persistence = "" }
              Notes = [||]
              Limits = [||] }
        let dischargeMutatedPlacement (mutate: BAREWire.Platform.SharedBufferPlacement -> BAREWire.Platform.SharedBufferPlacement) =
            let mutatedPlacement = mutate placementDecl.Placement
            let mutatedClaims =
                BAREWire.Platform.Obligations.sharedBufferObligations barePlat [| mutatedPlacement |]
                |> Array.toList
                |> List.map (fun ob ->
                    { Clef.Compiler.PSGSaturation.SemanticGraph.Types.ObligationInfo.Id = ob.Id
                      Kind = ob.Kind
                      Logic = ob.Logic
                      Statement = ob.Statement
                      Source = ob.Source
                      Refs = Array.toList ob.Refs
                      Body = ObligationBody.SharedBufferPlacementObligation ob })
            Clef.Compiler.Nanopass.ObligationDischarge.discharge mutatedClaims

        // Negative 1a: FS9220 (SharedBufferLayoutInvalid - single-rule mutant: HasRawPointerFields = true)
        let fs9220Res =
            runCase (fun s ->
                s.Replace("HasRawPointerFields = false", "HasRawPointerFields = true"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9220Res.Graph, fun f -> f.Reason.Contains "FS9220:")
        Assert.Contains(fs9220Res.Diagnostics, fun d -> d.Code = "FS9220")
        let fs9220DischargeRes = dischargeMutatedPlacement (fun p -> { p with HasRawPointerFields = true })
        Assert.True(Result.isError fs9220DischargeRes)
        match fs9220DischargeRes with
        | Error reason ->
            Assert.Contains("fs9220_layout_ring_slot", reason)
            Assert.Contains("solver returned 'sat'", reason)
        | Ok _ -> Assert.Fail("Expected cvc5 to refute HasRawPointerFields = true mutant.")

        // Negative 1b: FS9220 (Record layout mismatch against StructDescriptor)
        let fs9220RecordMismatchRes =
            runCase (fun s ->
                let pIdx = s.IndexOf("let ringPlacementDescriptor")
                let prefix, suffixSrc =
                    if pIdx >= 0 then s.Substring(0, pIdx), s.Substring(pIdx)
                    else "", s
                let suffix =
                    suffixSrc
                     .Replace("ElementSize = 8", "ElementSize = 16")
                     .Replace("RegionByteExtent = 128", "RegionByteExtent = 256")
                     .Replace("Size = 8", "Size = 16")
                     .Replace("Alignment = 4", "Alignment = 8")
                     .Replace("{ Name = \"Payload\"; Offset = 4; Repr = \"i32\"", "{ Name = \"Payload\"; Offset = 8; Repr = \"i64\"")
                     .Replace("MeasuredElementSize = 8", "MeasuredElementSize = 16")
                     .Replace("LayoutAlignment = 4", "LayoutAlignment = 8")
                prefix + suffix)
        Assert.Contains(BoundaryEmissionFixture.rejected fs9220RecordMismatchRes.Graph, fun f -> f.Reason.Contains "FS9220:")
        Assert.Contains(fs9220RecordMismatchRes.Diagnostics, fun d -> d.Code = "FS9220")

        // Negative 1c: FS9220 (Unused placement record width mismatch with hasActiveUse = false)
        let fs9220UnusedRecordMismatchRes =
            runCase (fun s ->
                let pIdx = s.IndexOf("let ringPlacementDescriptor")
                let prefix, suffixSrc =
                    if pIdx >= 0 then s.Substring(0, pIdx), s.Substring(pIdx)
                    else "", s
                let suffix =
                    suffixSrc
                     .Replace("ElementSize = 8", "ElementSize = 16")
                     .Replace("RegionByteExtent = 128", "RegionByteExtent = 256")
                     .Replace("Size = 8", "Size = 16")
                     .Replace("Alignment = 4", "Alignment = 8")
                     .Replace("{ Name = \"Payload\"; Offset = 4; Repr = \"i32\"", "{ Name = \"Payload\"; Offset = 8; Repr = \"i64\"")
                     .Replace("MeasuredElementSize = 8", "MeasuredElementSize = 16")
                     .Replace("LayoutAlignment = 4", "LayoutAlignment = 8")
                let combined = prefix + suffix
                let mIdx = combined.IndexOf("[<EntryPoint>]")
                let mPrefix = if mIdx >= 0 then combined.Substring(0, mIdx) else combined
                mPrefix + "[<EntryPoint>]\nlet main _ = 0\n")
        Assert.Contains(BoundaryEmissionFixture.rejected fs9220UnusedRecordMismatchRes.Graph, fun f -> f.Reason.Contains "FS9220:")
        Assert.Contains(fs9220UnusedRecordMismatchRes.Diagnostics, fun d -> d.Code = "FS9220")

        // Negative 2a: FS9221 (SharedBufferExtentInvalid - single-rule mutant: MaxAccessedElementIndex out of bounds while RegionByteExtent = 128 remains valid)
        let fs9221Res =
            runCase (fun s ->
                s.Replace("MaxAccessedElementIndex = 15", "MaxAccessedElementIndex = 16"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9221Res.Graph, fun f -> f.Reason.Contains "FS9221:")
        Assert.Contains(fs9221Res.Diagnostics, fun d -> d.Code = "FS9221")
        let fs9221DischargeRes = dischargeMutatedPlacement (fun p -> { p with MaxAccessedElementIndex = 16 })
        Assert.True(Result.isError fs9221DischargeRes)
        match fs9221DischargeRes with
        | Error reason ->
            Assert.Contains("fs9221_extent_ring_slot", reason)
            Assert.Contains("solver returned 'sat'", reason)
        | Ok _ -> Assert.Fail("Expected cvc5 to refute MaxAccessedElementIndex = 16 mutant.")

        // Negative 2b: FS9221 (Dynamic IndexGet on shared-buffer view: both non-literal bounded out-of-range and unbounded ValueRange)
        let fs9221DynamicBoundedIndexRes =
            runCase (fun s ->
                s.Replace("let mmapRing (fd: int) : RingSlot", "let mmapRing (fd: int) : RingSlot array")
                 .Replace("let msyncRing (slot: RingSlot)", "let msyncRing (slot: RingSlot array)")
                 .Replace("let ringKick (slot: RingSlot)", "let ringKick (slot: RingSlot array)")
                 .Replace("let munmapRing (slot: RingSlot)", "let munmapRing (slot: RingSlot array)")
                 .Replace("let projected = slot.Seq", "let first = slot.[0].Seq\n    let dynIdx = if first = 0 then 2 else 16\n    let projected = slot.[dynIdx].Seq"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9221DynamicBoundedIndexRes.Graph, fun f -> f.Reason.Contains "FS9221:")
        Assert.Contains(fs9221DynamicBoundedIndexRes.Diagnostics, fun d -> d.Code = "FS9221")

        let fs9221UnboundedIndexRes =
            runCase (fun s ->
                s.Replace("let mmapRing (fd: int) : RingSlot", "let mmapRing (fd: int) : RingSlot array")
                 .Replace("let msyncRing (slot: RingSlot)", "let msyncRing (slot: RingSlot array)")
                 .Replace("let ringKick (slot: RingSlot)", "let ringKick (slot: RingSlot array)")
                 .Replace("let munmapRing (slot: RingSlot)", "let munmapRing (slot: RingSlot array)")
                 .Replace("[<EntryPoint>]\nlet main _ =\n    let slot = mmapRing 3\n    let projected = slot.Seq", "let readAt (idx: int) =\n    let slot = mmapRing 3\n    let projected = slot.[idx].Seq\n    msyncRing slot\n    munmapRing slot\n    projected\n\n[<EntryPoint>]\nlet main (argv: string array) =\n    let projected = readAt argv.Length")
                 .Replace("    msyncRing slot\n    munmapRing slot\n    if projected = 0 then 0 else 1", "    if projected = 0 then 0 else 1"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9221UnboundedIndexRes.Graph, fun f -> f.Reason.Contains "FS9221:")

        // Negative 3a: FS9222 (SharedBufferLifetimeInvalid - single-rule mutant: UnmapDepth = LibraryRetentionEndDepth)
        let fs9222Res =
            runCase (fun s ->
                s.Replace("UnmapDepth = 5", "UnmapDepth = 4"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9222Res.Graph, fun f -> f.Reason.Contains "FS9222:")
        Assert.Contains(fs9222Res.Diagnostics, fun d -> d.Code = "FS9222")
        let fs9222DischargeRes = dischargeMutatedPlacement (fun p -> { p with UnmapDepth = 4 })
        Assert.True(Result.isError fs9222DischargeRes)
        match fs9222DischargeRes with
        | Error reason ->
            Assert.Contains("fs9222_lifetime_ring_slot", reason)
            Assert.Contains("solver returned 'sat'", reason)
        | Ok _ -> Assert.Fail("Expected cvc5 to refute UnmapDepth = 4 mutant.")

        let fs9222MissingAcquireRes =
            runCase (fun s ->
                s.Replace("    let slot = mmapRing 3\n    let projected = slot.Seq\n    msyncRing slot\n    munmapRing slot", "    let slot : RingSlot = { Seq = 10; Payload = 11 }\n    let projected = slot.Seq"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9222MissingAcquireRes.Graph, fun f -> f.Reason.Contains "FS9222:")
        Assert.Contains(fs9222MissingAcquireRes.Diagnostics, fun d -> d.Code = "FS9222")

        let fs9222UseAfterUnmapRes =
            runCase (fun s ->
                s.Replace("let projected = slot.Seq\n    msyncRing slot\n    munmapRing slot", "msyncRing slot\n    munmapRing slot\n    let projected = slot.Seq"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9222UseAfterUnmapRes.Graph, fun f -> f.Reason.Contains "FS9222:")
        Assert.Contains(fs9222UseAfterUnmapRes.Diagnostics, fun d -> d.Code = "FS9222")

        // Negative 3b: FS9222 (Branch-only release while acquisition is in outer scope)
        let fs9222BranchReleaseRes =
            runCase (fun s ->
                s.Replace("    msyncRing slot\n    munmapRing slot", "    msyncRing slot\n    if projected = 0 then munmapRing slot"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9222BranchReleaseRes.Graph, fun f -> f.Reason.Contains "FS9222:")
        Assert.Contains(fs9222BranchReleaseRes.Diagnostics, fun d -> d.Code = "FS9222")

        // Negative 3c: FS9222 (Unbracketed foreign use before Clef projection without intervening sync)
        let fs9222UnbracketedForeignRes =
            runCase (fun s ->
                s.Replace("    let projected = slot.Seq\n    msyncRing slot", "    ringKick slot\n    let projected = slot.Seq\n    msyncRing slot"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9222UnbracketedForeignRes.Graph, fun f -> f.Reason.Contains "FS9222:")
        Assert.Contains(fs9222UnbracketedForeignRes.Diagnostics, fun d -> d.Code = "FS9222")

        // Negative 4a: FS9223 (SharedBufferConflictingAccess - single-rule mutant: OverlappingMutableShare = true)
        let fs9223Res =
            runCase (fun s ->
                s.Replace("OverlappingMutableShare = false", "OverlappingMutableShare = true"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9223Res.Graph, fun f -> f.Reason.Contains "FS9223:")
        Assert.Contains(fs9223Res.Diagnostics, fun d -> d.Code = "FS9223")
        let fs9223DischargeRes = dischargeMutatedPlacement (fun p -> { p with OverlappingMutableShare = true })
        Assert.True(Result.isError fs9223DischargeRes)
        match fs9223DischargeRes with
        | Error reason ->
            Assert.Contains("fs9223_exclusivity_ring_slot", reason)
            Assert.Contains("solver returned 'sat'", reason)
        | Ok _ -> Assert.Fail("Expected cvc5 to refute OverlappingMutableShare = true mutant.")

        // Negative 4b: FS9223 (Write projection on a ReadOnly placement)
        let roAuthority =
            authoritySource.Replace("Access = \"rw\"", "Access = \"r\"")
        let fs9223ReadOnlyWriteRes =
            runCaseWithAuthority roAuthority (fun s ->
                s.Replace("type RingSlot = { Seq: int; Payload: int }", "type RingSlot = { mutable Seq: int; Payload: int }")
                 .Replace("Access = \"ExclusiveMutable\"", "Access = \"ReadOnly\"")
                 .Replace("Access = \"rw\"", "Access = \"ro\"")
                 .Replace("let projected = slot.Seq", "slot.Seq <- 1\n    let projected = slot.Seq"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9223ReadOnlyWriteRes.Graph, fun f -> f.Reason.Contains "FS9223:")
        Assert.Contains(fs9223ReadOnlyWriteRes.Diagnostics, fun d -> d.Code = "FS9223")

        // Negative 4c: FS9223 (Clef write projection when Access = "ReadWrite", LibraryMutatesBuffer = true, and ConcurrentClefMutation = false)
        let fs9223LibraryMutatesConflictRes =
            runCase (fun s ->
                s.Replace("type RingSlot = { Seq: int; Payload: int }", "type RingSlot = { mutable Seq: int; Payload: int }")
                 .Replace("Access = \"ExclusiveMutable\"", "Access = \"ReadWrite\"")
                 .Replace("LibraryMutatesBuffer = false", "LibraryMutatesBuffer = true")
                 .Replace("let projected = slot.Seq", "slot.Seq <- 1\n    let projected = slot.Seq"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9223LibraryMutatesConflictRes.Graph, fun f -> f.Reason.Contains "FS9223:")
        Assert.Contains(fs9223LibraryMutatesConflictRes.Diagnostics, fun d -> d.Code = "FS9223")

        // Negative 4d: FS9223 (Access = "ExclusiveMutable" with LibraryMutatesBuffer = true, read-only Clef projection so only the ExclusiveMutable && LibraryMutatesBuffer branch fires)
        let fs9223ExclusiveLibraryMutatesRes =
            runCase (fun s ->
                s.Replace("LibraryMutatesBuffer = false", "LibraryMutatesBuffer = true"))
        Assert.Contains(BoundaryEmissionFixture.rejected fs9223ExclusiveLibraryMutatesRes.Graph, fun f -> f.Reason.Contains "FS9223:")
        Assert.Contains(fs9223ExclusiveLibraryMutatesRes.Diagnostics, fun d -> d.Code = "FS9223")

    [<Fact>]
    member _.``clef #197: non-monotone SSA remap preserves all remaining boundary buffer, absence, counted-entry, and native-entry lists and companion roles``() =
        let rowRefusal =
            "BoundaryEmission: The ordered boundary relation, adaptation, rewrite record or proof outcome is missing, duplicated or inconsistent."
        let verifyNonMonotone
            (label: string)
            (graph: SemanticGraph)
            (listSpecs: (string * (BoundaryDomain -> NodeId list) * (BoundaryDomain -> NodeId list -> BoundaryDomain) * string * bool) list)
            (pairListSpecs: (string * (BoundaryDomain -> (NodeId * int) list) * (BoundaryDomain -> (NodeId * int) list -> BoundaryDomain) * string) list)
            (rolePredicates: (string * (EdgeRole -> bool) * (Hyperedge -> NodeId list)) list) =
            let baselinePlan =
                graph.Codata.Value.SSAAssignment
                |> Option.defaultWith (fun () -> failwithf "%s: expected baseline SSAAssignment plan." label)
            let origDomain =
                graph.Edges |> List.pick (fun e -> match e.Role with EdgeRole.BoundaryDomain d -> Some d | _ -> None)
            let toReassign =
                [ for name, getter, _, _, _ in listSpecs do
                      let items = getter origDomain
                      Assert.True(items.Length >= 2, sprintf "%s/%s: expected >=2 entries, got %d" label name items.Length)
                      yield List.min items
                  for name, getter, _, _ in pairListSpecs do
                      let items = getter origDomain
                      Assert.True(items.Length >= 2, sprintf "%s/%s: expected >=2 entries, got %d" label name items.Length)
                      yield items |> List.map fst |> List.min
                  for name, pred, getNodes in rolePredicates do
                      let matching = graph.Edges |> List.filter (fun e -> pred e.Role)
                      Assert.True(not matching.IsEmpty, sprintf "%s/%s: expected matching companion edge" label name)
                      let nodes = getNodes matching.Head |> List.filter graph.Nodes.ContainsKey
                      Assert.True(nodes.Length >= 2, sprintf "%s/%s: expected >=2 source nodes" label name)
                      yield List.min nodes ]
                |> Set.ofList
            Assert.True(not toReassign.IsEmpty, sprintf "%s: expected non-empty reassigned set" label)
            for id in toReassign do
                Assert.True(graph.Nodes.ContainsKey id, sprintf "%s: reassigned %A must be a graph node" label id)
            let allNodes = graph.Nodes.Keys |> Set.ofSeq
            let retained = Set.difference allNodes toReassign
            let alignment = allNodes |> Seq.map (fun id -> id, id) |> Map.ofSeq
            let reconciled, plan =
                match DimensionalCases.reconcileCheckedPhysical graph alignment retained graph with
                | Result.Ok pair -> pair
                | Result.Error failure -> failwithf "%s: non-monotone SSA remap refused: %A" label failure
            let remappedDomain =
                reconciled.Edges |> List.pick (fun e -> match e.Role with EdgeRole.BoundaryDomain d -> Some d | _ -> None)
            for name, getter, _, _, _ in listSpecs do
                let origItems = getter origDomain
                let minId = List.min origItems
                Assert.True(toReassign.Contains minId, sprintf "%s/%s: min was not reassigned" label name)
                let remappedMin = plan.NodeRemap[minId]
                let peer = origItems |> List.find (fun id -> not (toReassign.Contains id))
                Assert.True(NodeId.value remappedMin > baselinePlan.NodeHighWater, sprintf "%s/%s: min did not advance" label name)
                Assert.Equal(peer, plan.NodeRemap[peer])
                Assert.True(remappedMin > plan.NodeRemap[peer], sprintf "%s/%s: order not inverted" label name)
                let unsorted = origItems |> List.map (fun id -> plan.NodeRemap[id])
                let sorted = List.sort unsorted
                Assert.NotEqual<NodeId list>(unsorted, sorted)
                Assert.Equal<NodeId list>(sorted, getter remappedDomain)
            for name, getter, _, _ in pairListSpecs do
                let origItems = getter origDomain
                let minId = origItems |> List.map fst |> List.min
                Assert.True(toReassign.Contains minId, sprintf "%s/%s: min was not reassigned" label name)
                let remappedMin = plan.NodeRemap[minId]
                let peer = origItems |> List.map fst |> List.find (fun id -> not (toReassign.Contains id))
                Assert.True(NodeId.value remappedMin > baselinePlan.NodeHighWater, sprintf "%s/%s: min did not advance" label name)
                Assert.Equal(peer, plan.NodeRemap[peer])
                Assert.True(remappedMin > plan.NodeRemap[peer], sprintf "%s/%s: order not inverted" label name)
                let unsorted = origItems |> List.map (fun (id, ord) -> plan.NodeRemap[id], ord)
                let sorted = List.sort unsorted
                Assert.NotEqual<(NodeId * int) list>(unsorted, sorted)
                Assert.Equal<(NodeId * int) list>(sorted, getter remappedDomain)
            // Positive control: prepare + publish + Integrity.check = 0 defects.
            let prepared =
                Clef.Compiler.PSGSaturation.SemanticGraph.WitnessEmission.prepare reconciled
                |> Result.defaultWith (fun f -> failwithf "%s: WitnessEmission.prepare refused: %A" label f)
            let revision =
                Clef.Compiler.PSGSaturation.Publication.RevisionPublication.publish prepared
                |> Result.defaultWith (fun f -> failwithf "%s: RevisionPublication.publish refused: %A" label f)
            let defects = Fidelity.PSG.Integrity.check revision
            Assert.True(defects.IsEmpty, sprintf "%s: %s" label (Fidelity.PSG.Integrity.describe defects))
            // Exact-reason companion-role Sources-reversal negatives.
            for name, pred, _ in rolePredicates do
                let mutable flipped = false
                let edges =
                    reconciled.Edges |> List.map (fun e ->
                        if not flipped && pred e.Role && e.Sources.Length >= 2 && e.Sources <> List.rev e.Sources then
                            flipped <- true
                            { e with Sources = List.rev e.Sources }
                        else e)
                Assert.True(flipped, sprintf "%s/%s: expected to flip companion edge Sources" label name)
                match Clef.Compiler.PSGSaturation.SemanticGraph.WitnessEmission.prepare { reconciled with Edges = edges } with
                | Result.Ok _ -> failwithf "%s/%s: reversed companion Sources was admitted" label name
                | Result.Error failures -> Assert.Contains(failures, fun f -> f.Reason = rowRefusal)
            // Fault-injection negative controls (unsorted where order-checked + withdrawal on every list).
            let assertDomainFault desc mutate expectedReason =
                let faulted =
                    { reconciled with
                        Edges =
                            reconciled.Edges |> List.map (fun e ->
                                match e.Role with
                                | EdgeRole.BoundaryDomain d -> { e with Role = EdgeRole.BoundaryDomain (mutate d) }
                                | _ -> e) }
                match Clef.Compiler.PSGSaturation.SemanticGraph.WitnessEmission.prepare faulted with
                | Result.Ok _ -> failwithf "%s/%s: fault was admitted (expected %s)" label desc expectedReason
                | Result.Error failures -> Assert.Contains(failures, fun f -> f.Reason = expectedReason)
            for name, getter, setter, reason, strictOrder in listSpecs do
                if strictOrder then
                    let unsorted = getter origDomain |> List.map (fun id -> plan.NodeRemap[id])
                    assertDomainFault (name + ".unsorted") (fun d -> setter d unsorted) reason
                assertDomainFault (name + ".withdrawn") (fun d -> setter d (List.tail (getter d))) reason
            for name, getter, setter, reason in pairListSpecs do
                assertDomainFault (name + ".withdrawn") (fun d -> setter d (List.tail (getter d))) reason

        // 1. WritableBufferDeclarations + WritableBufferUses + BoundaryWritableBufferDeclaration + BoundaryWritableBufferUse.
        let writableSrc = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type WritableBufferDescriptor = { Binding: string; Parameter: int; CountParameter: int; Hypothesis: ExternalExecutionHypothesis }

[<FidelityExtern("c", "wbuf_a")>]
let writeA (buffer: int array) (count: int) : unit = NativeDefault.zeroed ()
let writeADescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "wbuf_a"
    Parameters = [| { Name = "buffer"; Type = Integer (Unsigned, 8); PassBy = Reference }; { Name = "count"; Type = Integer (Unsigned, 64); PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let writeAWritableBufferDescriptor: Expr<WritableBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.writeA"; Parameter = 0; CountParameter = 1
    Hypothesis = { Identity = "test.wb.a"; Version = "1"; Source = "clef197-wb" } } @>

[<FidelityExtern("c", "wbuf_b")>]
let writeB (buffer: int array) (count: int) : unit = NativeDefault.zeroed ()
let writeBDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "wbuf_b"
    Parameters = [| { Name = "buffer"; Type = Integer (Unsigned, 8); PassBy = Reference }; { Name = "count"; Type = Integer (Unsigned, 64); PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let writeBWritableBufferDescriptor: Expr<WritableBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.writeB"; Parameter = 0; CountParameter = 1
    Hypothesis = { Identity = "test.wb.b"; Version = "1"; Source = "clef197-wb" } } @>

[<EntryPoint>]
let main _ =
    let a = Array.zeroCreate 4
    let b = Array.zeroCreate 4
    writeA a 3
    writeB b 3
    if a[0] = b[0] then 0 else 1
"""
        let writableRes = BoundaryEmissionCases.B1bCheck("clef197-wb.clef", writableSrc)
        DimensionalCases.noErrors writableRes
        verifyNonMonotone
            "WritableBuffers"
            writableRes.Graph
            [ "WritableBufferDeclarations", (fun d -> d.WritableBufferDeclarations), (fun d v -> { d with WritableBufferDeclarations = v }),
              "BoundaryEmission: The source writable buffer declaration account was withdrawn or duplicated.", false ]
            [ "WritableBufferUses", (fun d -> d.WritableBufferUses), (fun d v -> { d with WritableBufferUses = v }),
              "BoundaryEmission: The exact writable application or native buffer ordinal was withdrawn or duplicated." ]
            [ "BoundaryWritableBufferDeclaration", (function EdgeRole.BoundaryWritableBufferDeclaration _ -> true | _ -> false), (fun e -> e.Sources)
              "BoundaryWritableBufferUse", (function EdgeRole.BoundaryWritableBufferUse _ -> true | _ -> false), (fun e -> e.Sources) ]

        // 2. ReadOnlyBufferDeclarations + ReadOnlyBufferUses + BufferAbsences + BoundaryBufferAbsence.
        let barePrelude =
            [ "BAREWireDescriptors.clef",
              "namespace BAREWire.Descriptors\n"
              + "type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }\n"
              + "type BufferAbsenceContract = { Binding: string; Parameter: int; Hypothesis: ExternalExecutionHypothesis }\n" ]
        let roAndAbsSrc = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ReadOnlyBufferExtent = ExplicitCount of int | UncountedNulTerminated
type BorrowedContent = | Utf8Text | RawBytes
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type BufferRetention = DuringCall | RetainedUntil of int * RetentionRelease array
type ReadOnlyBufferDescriptor = { Binding: string; Parameter: int; Extent: ReadOnlyBufferExtent; Content: BorrowedContent; Retention: BufferRetention; Hypothesis: ExternalExecutionHypothesis }

[<FidelityExtern("c", "send_opt_a")>]
let sendOptA (buf: option<string>) (len: int) : int = NativeDefault.zeroed ()
let sendOptADescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "send_opt_a"
    Parameters = [| { Name = "buf"; Type = Pointer 64; PassBy = Value }; { Name = "len"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let sendOptAReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.sendOptA"; Parameter = 0
    Extent = ExplicitCount 1; Content = RawBytes; Retention = DuringCall
    Hypothesis = { Identity = "test.send.ro.a"; Version = "1"; Source = "clef197-ro" } } @>
let sendOptABufferAbsenceDescriptor: Expr<BAREWire.Descriptors.BufferAbsenceContract> = <@ {
    BAREWire.Descriptors.BufferAbsenceContract.Binding = "BoundaryFixture.sendOptA"; Parameter = 0
    Hypothesis = { BAREWire.Descriptors.ExternalExecutionHypothesis.Identity = "test.abs.a"; Version = "1"; Source = "clef197-abs" } } @>

[<FidelityExtern("c", "send_opt_b")>]
let sendOptB (buf: option<string>) (len: int) : int = NativeDefault.zeroed ()
let sendOptBDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "send_opt_b"
    Parameters = [| { Name = "buf"; Type = Pointer 64; PassBy = Value }; { Name = "len"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let sendOptBReadOnlyBufferDescriptor: Expr<ReadOnlyBufferDescriptor> = <@ {
    Binding = "BoundaryFixture.sendOptB"; Parameter = 0
    Extent = ExplicitCount 1; Content = RawBytes; Retention = DuringCall
    Hypothesis = { Identity = "test.send.ro.b"; Version = "1"; Source = "clef197-ro" } } @>
let sendOptBBufferAbsenceDescriptor: Expr<BAREWire.Descriptors.BufferAbsenceContract> = <@ {
    BAREWire.Descriptors.BufferAbsenceContract.Binding = "BoundaryFixture.sendOptB"; Parameter = 0
    Hypothesis = { BAREWire.Descriptors.ExternalExecutionHypothesis.Identity = "test.abs.b"; Version = "1"; Source = "clef197-abs" } } @>

[<EntryPoint>]
let main _ =
    let r1 = sendOptA None 0
    let r2 = sendOptA (Some "ab") 2
    let r3 = sendOptB None 0
    let r4 = sendOptB (Some "cd") 2
    if r1 + r2 + r3 + r4 = 0 then 0 else 1
"""
        let roAndAbsRes = BoundaryEmissionCases.B1bCheck("clef197-ro-abs.clef", roAndAbsSrc, barePrelude)
        DimensionalCases.noErrors roAndAbsRes
        verifyNonMonotone
            "ReadOnlyBuffersAndAbsences"
            roAndAbsRes.Graph
            [ "ReadOnlyBufferDeclarations", (fun d -> d.ReadOnlyBufferDeclarations), (fun d v -> { d with ReadOnlyBufferDeclarations = v }),
              "BoundaryEmission: The source read-only buffer declaration account was withdrawn or duplicated.", false
              "BufferAbsences", (fun d -> d.BufferAbsences), (fun d v -> { d with BufferAbsences = v }),
              "BoundaryEmission: The source buffer absence account was withdrawn or duplicated.", false ]
            [ "ReadOnlyBufferUses", (fun d -> d.ReadOnlyBufferUses), (fun d v -> { d with ReadOnlyBufferUses = v }),
              "BoundaryEmission: The exact read-only buffer application or native ordinal was withdrawn or duplicated." ]
            [ "BoundaryBufferAbsence", (function EdgeRole.BoundaryBufferAbsence _ -> true | _ -> false), (fun e -> e.Sources) ]

        // 3. BorrowedResultViewDeclarations + BorrowedResultViewUses.
        let bvSrc = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference | ReadOnlyReference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ResourceRelease = { Binding: string; Parameter: int }
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = { Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }
type BorrowedContent = | Utf8Text | RawBytes
type BorrowedExtent = NulTerminated | CompanionCall of string * int array
type OwnerInvalidationCall = { Binding: string; Parameter: int }
type BorrowInvalidation = AnyOwnerCall | OwnerCall of OwnerInvalidationCall
type BorrowedResultViewDescriptor = { Binding: string; Content: BorrowedContent; Extent: BorrowedExtent; Owner: int; InvalidatedBy: BorrowInvalidation array; Hypothesis: ExternalExecutionHypothesis }
type StmtHandle = | StmtHandle

[<FidelityExtern("c", "bv_create")>]
let createStmt (k: int) : option<CHandle<StmtHandle>> = NativeDefault.zeroed ()
let createStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "bv_create"; Parameters = [| { Name = "k"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let createStmtResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 })
    Hypothesis = { Identity = "test.bv.stmt"; Version = "1"; Source = "clef197-bv" } } @>

[<FidelityExtern("c", "bv_finalize")>]
let finalizeStmt (stmt: CHandle<StmtHandle>) : unit = NativeDefault.zeroed ()
let finalizeStmtDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "bv_finalize"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "bv_col_bytes")>]
let colBytes (stmt: CHandle<StmtHandle>) (col: int) : int = NativeDefault.zeroed ()
let colBytesDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "bv_col_bytes"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value }; { Name = "col"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>

[<FidelityExtern("c", "bv_col_text_a")>]
let colTextA (stmt: CHandle<StmtHandle>) (col: int) : option<CHandle<unit>> = NativeDefault.zeroed ()
let colTextADescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "bv_col_text_a"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value }; { Name = "col"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let colTextABorrowedResultViewDescriptor: Expr<BorrowedResultViewDescriptor> = <@ {
    Binding = "BoundaryFixture.colTextA"; Content = RawBytes
    Extent = CompanionCall ("BoundaryFixture.colBytes", [| 0; 1 |]); Owner = 0
    InvalidatedBy = [| OwnerCall { Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 } |]
    Hypothesis = { Identity = "test.bv.a"; Version = "1"; Source = "clef197-bv" } } @>

[<FidelityExtern("c", "bv_col_text_b")>]
let colTextB (stmt: CHandle<StmtHandle>) (col: int) : option<CHandle<unit>> = NativeDefault.zeroed ()
let colTextBDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "bv_col_text_b"; Parameters = [| { Name = "stmt"; Type = Pointer 64; PassBy = Value }; { Name = "col"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let colTextBBorrowedResultViewDescriptor: Expr<BorrowedResultViewDescriptor> = <@ {
    Binding = "BoundaryFixture.colTextB"; Content = RawBytes
    Extent = CompanionCall ("BoundaryFixture.colBytes", [| 0; 1 |]); Owner = 0
    InvalidatedBy = [| OwnerCall { Binding = "BoundaryFixture.finalizeStmt"; Parameter = 0 } |]
    Hypothesis = { Identity = "test.bv.b"; Version = "1"; Source = "clef197-bv" } } @>

let readView (v: option<CHandle<unit>>) (n: int) : int =
    match v with
    | Some _ -> if n >= 0 then 0 else 1
    | None -> 0

[<EntryPoint>]
let main _ =
    match createStmt 1 with
    | None -> 1
    | Some s ->
        let col = 0
        let v1 = colTextA s col
        let n1 = colBytes s col
        let r1 = readView v1 n1
        let v2 = colTextB s col
        let n2 = colBytes s col
        let r2 = readView v2 n2
        finalizeStmt s
        r1 + r2
"""
        let bvRes = BoundaryEmissionCases.B1bCheck("clef197-bv.clef", bvSrc)
        DimensionalCases.noErrors bvRes
        verifyNonMonotone
            "BorrowedResultViews"
            bvRes.Graph
            [ "BorrowedResultViewDeclarations", (fun d -> d.BorrowedResultViewDeclarations), (fun d v -> { d with BorrowedResultViewDeclarations = v }),
              "BoundaryEmission: The source borrowed result view declaration account was withdrawn or duplicated.", false
              "BorrowedResultViewUses", (fun d -> d.BorrowedResultViewUses), (fun d v -> { d with BorrowedResultViewUses = v }),
              "BoundaryEmission: The exact borrowed result view application was withdrawn or duplicated.", false ]
            []
            []

        // 4. CountedEntryArrays (>= 2).
        let ceaSrc = """
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void | Entry of string
type EntrySentinel = EntrySentinel of string * int
type PassBy = Value | Reference | ReadOnlyReference | Fixed of EntrySentinel
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }
type EntrySignature = { Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv }
type ExternalExecutionHypothesis = { Identity: string; Version: string; Source: string }
type ResourceRelease = { Binding: string; Parameter: int }
type ResourceProtocol = OwnedNullableReturn of ResourceRelease
type ResourceDescriptor = { Resource: ResourceProtocol; Hypothesis: ExternalExecutionHypothesis }
type OwnerReleaseTarget = { Binding: string; Parameter: int }
type RetentionRelease = Redefinition of int array | OwnerRelease of OwnerReleaseTarget
type RetainedCallbackDescriptor = { Binding: string; Parameter: string; Owner: int; Releases: RetentionRelease array }
type CountedElement = Text | NullableText | Handle of string | NullableHandle of string
type CountedEntryArrayDescriptor = { Binding: string; Parameter: int; Argument: int; CountArgument: int; Element: CountedElement }
type CallbackInvocationContract = { Binding: string; Parameter: int; Signature: EntrySignature; Hypothesis: ExternalExecutionHypothesis; Scope: string }
type DbMarker = | DbMarker
type CtxMarker = | CtxMarker

[<FidelityExtern("c", "cea_open")>]
let dbOpen (k: int) : option<CHandle<DbMarker>> = NativeDefault.zeroed ()
let dbOpenDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "cea_open"; Parameters = [| { Name = "k"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Pointer 64; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>
let dbOpenResourceDescriptor: Expr<ResourceDescriptor> = <@ {
    Resource = OwnedNullableReturn ({ Binding = "BoundaryFixture.dbClose"; Parameter = 0 })
    Hypothesis = { Identity = "test.cea.db"; Version = "1"; Source = "clef197-cea" } } @>

[<FidelityExtern("c", "cea_close")>]
let dbClose (db: CHandle<DbMarker>) : unit = NativeDefault.zeroed ()
let dbCloseDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "cea_close"; Parameters = [| { Name = "db"; Type = Pointer 64; PassBy = Value } |]
    ReturnType = Void; CallingConvention = CDecl; OwnershipTransfer = Undeclared } @>

[<FidelityExtern("c", "cea_create_a")>]
let createFnA (db: CHandle<DbMarker>) (xFunc: FnPtr<CHandle<CtxMarker> -> int -> CHandle<unit> -> unit>) : int = NativeDefault.zeroed ()
let createFnADescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "cea_create_a"
    Parameters = [|
        { Name = "db"; Type = Pointer 64; PassBy = Value }
        { Name = "eTextRep"; Type = Integer (Signed, 32); PassBy = Fixed (EntrySentinel ("SQLITE_UTF8", 1)) }
        { Name = "xFunc"; Type = Entry "BoundaryFixture.xFuncACallbackInvocationContract"; PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let xFuncAScope: Expr<RetainedCallbackDescriptor> = <@ {
    Binding = "BoundaryFixture.createFnA"; Parameter = "xFunc"; Owner = 0
    Releases = [| OwnerRelease { Binding = "BoundaryFixture.dbClose"; Parameter = 0 } |] } @>
let xFuncACallbackInvocationContract: Expr<CallbackInvocationContract> = <@ {
    Binding = "BoundaryFixture.createFnA"; Parameter = 2
    Signature = {
        Parameters = [|
            { Name = "ctx"; Type = Pointer 64; PassBy = Value }
            { Name = "argc"; Type = Integer (Signed, 32); PassBy = Value }
            { Name = "argv"; Type = Pointer 64; PassBy = Value } |]
        ReturnType = Void; CallingConvention = CDecl }
    Hypothesis = { Identity = "test.cea.a"; Version = "1"; Source = "clef197-cea" }
    Scope = "BoundaryFixture.xFuncAScope" } @>
let xFuncACountedEntryArrayDescriptor: Expr<CountedEntryArrayDescriptor> = <@ {
    Binding = "BoundaryFixture.createFnA"; Parameter = 2; Argument = 2; CountArgument = 1; Element = Text } @>

[<FidelityExtern("c", "cea_create_b")>]
let createFnB (db: CHandle<DbMarker>) (xFunc: FnPtr<CHandle<CtxMarker> -> int -> CHandle<unit> -> unit>) : int = NativeDefault.zeroed ()
let createFnBDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "cea_create_b"
    Parameters = [|
        { Name = "db"; Type = Pointer 64; PassBy = Value }
        { Name = "eTextRep"; Type = Integer (Signed, 32); PassBy = Fixed (EntrySentinel ("SQLITE_UTF8", 1)) }
        { Name = "xFunc"; Type = Entry "BoundaryFixture.xFuncBCallbackInvocationContract"; PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>
let xFuncBScope: Expr<RetainedCallbackDescriptor> = <@ {
    Binding = "BoundaryFixture.createFnB"; Parameter = "xFunc"; Owner = 0
    Releases = [| OwnerRelease { Binding = "BoundaryFixture.dbClose"; Parameter = 0 } |] } @>
let xFuncBCallbackInvocationContract: Expr<CallbackInvocationContract> = <@ {
    Binding = "BoundaryFixture.createFnB"; Parameter = 2
    Signature = {
        Parameters = [|
            { Name = "ctx"; Type = Pointer 64; PassBy = Value }
            { Name = "argc"; Type = Integer (Signed, 32); PassBy = Value }
            { Name = "argv"; Type = Pointer 64; PassBy = Value } |]
        ReturnType = Void; CallingConvention = CDecl }
    Hypothesis = { Identity = "test.cea.b"; Version = "1"; Source = "clef197-cea" }
    Scope = "BoundaryFixture.xFuncBScope" } @>
let xFuncBCountedEntryArrayDescriptor: Expr<CountedEntryArrayDescriptor> = <@ {
    Binding = "BoundaryFixture.createFnB"; Parameter = 2; Argument = 2; CountArgument = 1; Element = Text } @>

let handler (_ctx: CHandle<CtxMarker>) (argc: int) (_argv: CHandle<unit>) : unit =
    let a = if argc < 0 then 0 elif argc > 15 then 15 else argc
    if a >= 0 then () else ()

let runTest () : int =
    match dbOpen 1 with
    | None -> 1
    | Some db ->
        let r1 = createFnA db (FnPtr.ofFunction handler)
        let r2 = createFnB db (FnPtr.ofFunction handler)
        dbClose db
        r1 + r2

[<EntryPoint>]
let main _ =
    if runTest () = 0 then 0 else 1
"""
        let ceaRes = BoundaryEmissionCases.B1bCheck("clef197-cea.clef", ceaSrc)
        DimensionalCases.noErrors ceaRes
        verifyNonMonotone
            "CountedEntryArrays"
            ceaRes.Graph
            [ "CountedEntryArrays", (fun d -> d.CountedEntryArrays), (fun d v -> { d with CountedEntryArrays = v }),
              "BoundaryEmission: The source counted entry array account was withdrawn or duplicated.", false ]
            []
            []

        // 5. Entries (>= 2 via FnPtr.ofExtern + ProcessLinkContract) + BoundaryEntry + strict-order fault injection.
        let entryAuthority =
            SourcePlatformFixture.authority.Replace("Runtime = \"freestanding\"", "Runtime = \"libc\"")
            + """
type ProcessLinkContract = { Identity: string; Version: string; Source: string; Library: string; Runtime: string; Os: string; Arch: string; LoadAt: string; LiveUntil: string; Unloading: string; ExportedLibrary: string }
let loading: ProcessLinkContract = {
    Identity = "linux-libc-loading-clef197"; Version = "1"; Source = "WriteAuthority.loading"
    Library = "c"; Runtime = "libc"; Os = "linux"; Arch = "x86_64"
    LoadAt = "ProcessStartup"; LiveUntil = "ProcessTermination"
    Unloading = "Forbidden"; ExportedLibrary = "Forbidden"
}
"""
        let entryBody = """module EntryFixture
type Signedness = Signed | Unsigned
type TypeRef = Integer of Signedness * int | Bool | Pointer of int | Void
type PassBy = Value | Reference
type CallConv = | CDecl
type Transfer = | Borrowed | Undeclared
type ParameterInfo = { Name: string; Type: TypeRef; PassBy: PassBy }
type FunctionDescriptor = { CName: string; Parameters: ParameterInfo array; ReturnType: TypeRef; CallingConvention: CallConv; OwnershipTransfer: Transfer }

[<FidelityExtern("c", "ext_entry_a")>]
let extA (x: int) : int = NativeDefault.zeroed ()
let extADescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "ext_entry_a"; Parameters = [| { Name = "x"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>

[<FidelityExtern("c", "ext_entry_b")>]
let extB (x: int) : int = NativeDefault.zeroed ()
let extBDescriptor: Expr<FunctionDescriptor> = <@ {
    CName = "ext_entry_b"; Parameters = [| { Name = "x"; Type = Integer (Signed, 32); PassBy = Value } |]
    ReturnType = Integer (Signed, 32); CallingConvention = CDecl; OwnershipTransfer = Borrowed } @>

[<EntryPoint>]
let main _ =
    let f1 = FnPtr.ofExtern extA
    let f2 = FnPtr.ofExtern extB
    let a = FnPtr.invoke f1 1
    let b = FnPtr.invoke f2 2
    if a + b = 0 then 0 else 1
"""
        let parse text path =
            match Clef.Compiler.NativeService.parseStringWithDefaults text path with
            | Clef.Compiler.NativeService.ParseSuccess input -> input
            | Clef.Compiler.NativeService.ParseError errors -> failwithf "Parse failed: %A" errors
        let entryCtx =
            { SourcePlatformFixture.platform with
                RuntimeModel = Some RuntimeModel.Libc
                PlatformLoading = Some "WriteAuthority.loading" }
        let entryRes =
            Clef.Compiler.NativeService.checkParsedInputsWithPlatform
                [ parse entryAuthority "write-authority.clef"; parse entryBody "clef197-entries.clef" ]
                (Some entryCtx)
        DimensionalCases.noErrors entryRes
        verifyNonMonotone
            "Entries"
            entryRes.Graph
            [ "Entries", (fun d -> d.Entries), (fun d v -> { d with Entries = v }),
              "BoundaryEmission: The boundary domain lost or duplicated an import, call or ordered coverage occurrence.", true ]
            []
            [ "BoundaryEntry", (function EdgeRole.BoundaryEntry _ -> true | _ -> false), (fun e -> e.Sources) ]
