// SPDX-License-Identifier: MIT

/// Baker Saturation - Pass 3 (Fan-Out) and Pass 4 (Fold-In)
///
/// Baker saturation decomposes higher-order functions and language features
/// to primitive structures that Alex can witness directly.
///
/// Decomposition categories:
/// - HOF decomposition: List.map → recursive traversal
/// - Match expressions: Match → IfThenElse decision tree
/// - Seq expressions: seq { } → state machine (handled by SeqRecipes)
/// - Lazy expressions: lazy x → thunk structure (handled by LazyRecipes)
///
/// See: docs/PSG_Elaboration_Fold_Architecture.md
/// See: docs/Baker_Saturation_Architecture.md
module Clef.Compiler.Nanopass.BakerSaturation

open Clef.Compiler.NativeTypedTree.NativeTypes

open Clef.Compiler.PSGSaturation.SemanticGraph.Types
open Clef.Compiler.PSGSaturation.SemanticGraph.Core
open Clef.Compiler.PSGSaturation.SemanticGraph.Elaboration
open Clef.Compiler.Nanopass.Recipe
open Clef.Compiler.Baker.Recipes.Decomposition

// Import existing recipe modules from Baker
module ListRecipes = Clef.Compiler.Baker.Recipes.ListRecipes
module MapRecipes = Clef.Compiler.Baker.Recipes.MapRecipes
module SetRecipes = Clef.Compiler.Baker.Recipes.SetRecipes
module OptionRecipes = Clef.Compiler.Baker.Recipes.OptionRecipes
module ResultRecipes = Clef.Compiler.Baker.Recipes.ResultRecipes
module SeqRecipes = Clef.Compiler.Baker.Recipes.SeqRecipes
module StringRecipes = Clef.Compiler.Baker.Recipes.StringRecipes
module NumericRecipes = Clef.Compiler.Baker.Recipes.NumericRecipes
module MatchRecipes = Clef.Compiler.Baker.Recipes.MatchRecipes

/// A native entry operand is a declaration reference, not a closure value.
/// Preserve its edge for function-pointer settlement instead of eta-expanding it.
let private isNativeCallbackArgument (graph: SemanticGraph) (node: SemanticNode) =
    let rec parentUse child parent =
        match SemanticGraph.tryGetNode parent graph with
        | Some { Kind = SemanticKind.TypeAnnotation _; Parent = Some next } -> parentUse parent next
        | Some { Kind = SemanticKind.Application (fn, [arg]) } when arg = child ->
            match SemanticGraph.tryGetNode fn graph with
            | Some { Kind = SemanticKind.Intrinsic info } ->
                info.Module = IntrinsicModule.FnPtr && (info.Operation = "ofFunction" || info.Operation = "ofExtern")
            | _ -> false
        | _ -> false
    node.Parent |> Option.exists (parentUse node.Id)

/// An immutable re-export used only as a callee keeps its foreign declaration
/// identity. Reifying it would move the boundary application into a synthetic
/// activation, separating buffer actuals from their source lifetime scope.
let private isDirectNativeAlias (graph: SemanticGraph) (node: SemanticNode) =
    let rec directUse seen (value: SemanticNode) =
        if Set.contains value.Id seen then false else
        let seen = Set.add value.Id seen
        match value.Parent |> Option.bind (fun id -> graph.Nodes.TryFind id) with
        | Some { Kind = SemanticKind.Application(callee, _) } -> callee = value.Id
        | Some ({ Kind = SemanticKind.TypeAnnotation(inner, _); Children = [child] } as parent)
            when inner = value.Id && child = value.Id -> directUse seen parent
        | Some ({ Kind = SemanticKind.Binding(_, false, _, _); Children = [child] } as binding) when child = value.Id ->
            graph.Nodes.Values |> Seq.forall (fun use' ->
                match use'.Kind with
                | SemanticKind.VarRef(_, Some id) when id = binding.Id && use'.IsReachable -> directUse seen use'
                | _ -> true)
        | _ -> isNativeCallbackArgument graph value
    match Clef.Compiler.Baker.Recipes.BoundaryDeclarations.target graph node.Id with
    | Some(declaration, _) when Clef.Compiler.Baker.Recipes.BoundaryDeclarations.isExternal declaration -> directUse Set.empty node
    | _ -> false

//-------------------------------------------------------------------------
// Checked Higher-Order Operand Types
//-------------------------------------------------------------------------

let private extractListElementType (ty: NativeType) : NativeType option =
    match ty with
    | NativeType.TList elemTy -> Some elemTy
    | _ -> None

let private extractMapTypes (ty: NativeType) : (NativeType * NativeType) option =
    match ty with
    | NativeType.TMap (keyTy, valTy) -> Some (keyTy, valTy)
    | _ -> None

let private extractSetElementType (ty: NativeType) : NativeType option =
    match ty with
    | NativeType.TSet elemTy -> Some elemTy
    | _ -> None

let private extractOptionInnerType (ty: NativeType) : NativeType option =
    match ty with
    | NativeType.TApp (tycon, [innerTy]) when tycon = Types.optionTyCon -> Some innerTy
    | NativeType.TApp (tycon, [innerTy]) when tycon = Types.voptionTyCon -> Some innerTy
    | _ -> None

let private enclosingFunctionName (graph: SemanticGraph) nodeId =
    let rec find nodeId =
        match SemanticGraph.tryGetNode nodeId graph with
        | Some { Kind = SemanticKind.Lambda (_, _, _, enclosing, _); Parent = Some bindingId } ->
            match SemanticGraph.tryGetNode bindingId graph with
            | Some { Kind = SemanticKind.Binding (name, _, _, _) } -> Some name
            | _ -> enclosing
        | Some { Kind = SemanticKind.Lambda (_, _, _, enclosing, _) } -> enclosing
        | Some { Parent = Some parentId } -> find parentId
        | _ -> None
    SemanticGraph.tryGetNode nodeId graph |> Option.bind (fun node -> node.Parent) |> Option.bind find

let private extractSeqElementType (ty: NativeType) : NativeType option =
    match ty with
    | NativeType.TSeq elemTy -> Some elemTy
    | _ -> None

//-------------------------------------------------------------------------
// Decomposition Decision Logic (from HOFDecomposition)
//-------------------------------------------------------------------------

let private shouldDecomposeIntrinsic (info: IntrinsicInfo) : bool =
    match info.Module, info.Operation with
    // List HOFs
    | IntrinsicModule.List, "map" -> true
    | IntrinsicModule.List, "fold" -> true
    | IntrinsicModule.List, "filter" -> true
    | IntrinsicModule.List, "exists" -> true
    | IntrinsicModule.List, "forall" -> true
    | IntrinsicModule.List, "length" -> true
    | IntrinsicModule.List, "rev" -> true
    | IntrinsicModule.List, "append" -> true
    | IntrinsicModule.List, "collect" -> true
    | IntrinsicModule.List, "contains" -> true
    | IntrinsicModule.List, "tryPick" -> true
    | IntrinsicModule.List, "minBy" -> true
    | IntrinsicModule.List, "max" -> true
    | IntrinsicModule.List, "forall2" -> true
    | IntrinsicModule.List, "sumBy" -> true
    // Map HOFs
    | IntrinsicModule.Map, "toList" -> true
    | IntrinsicModule.Map, "toSeq" -> true
    | IntrinsicModule.Map, "tryFind" -> true
    | IntrinsicModule.Map, "add" -> true
    | IntrinsicModule.Map, "containsKey" -> true
    | IntrinsicModule.Map, "keys" -> true
    | IntrinsicModule.Map, "values" -> true
    | IntrinsicModule.Map, "forall" -> true
    // Set HOFs
    | IntrinsicModule.Set, "add" -> true
    | IntrinsicModule.Set, "contains" -> true
    | IntrinsicModule.Set, "remove" -> true
    | IntrinsicModule.Set, "union" -> true
    | IntrinsicModule.Set, "intersect" -> true
    | IntrinsicModule.Set, "difference" -> true
    // Option HOFs
    | IntrinsicModule.Option, "map" -> true
    | IntrinsicModule.Option, "bind" -> true
    | IntrinsicModule.Option, "filter" -> true
    | IntrinsicModule.Option, "exists" -> true
    | IntrinsicModule.Option, "forall" -> true
    | IntrinsicModule.Option, "iter" -> true
    | IntrinsicModule.Option, ("fold" | "foldBack") -> true
    | IntrinsicModule.Option, "defaultValue" -> true
    | IntrinsicModule.Option, "defaultWith" -> true
    | IntrinsicModule.Option, "orElse" -> true
    | IntrinsicModule.Option, "orElseWith" -> true
    | IntrinsicModule.Option, ("isSome" | "isNone" | "get") -> true
    | IntrinsicModule.Result, ("map" | "mapError" | "bind" | "defaultValue" | "defaultWith" | "iter" | "isOk" | "isError") -> true
    // Seq HOFs - Producers
    | IntrinsicModule.Seq, "map" -> true
    | IntrinsicModule.Seq, "filter" -> true
    | IntrinsicModule.Seq, "collect" -> true
    | IntrinsicModule.Seq, "append" -> true
    | IntrinsicModule.Seq, "take" -> true
    // Seq HOFs - Consumers
    | IntrinsicModule.Seq, "toList" -> true
    | IntrinsicModule.Seq, "toArray" -> true
    | IntrinsicModule.Seq, "fold" -> true
    | IntrinsicModule.Seq, "iter" -> true
    | IntrinsicModule.Seq, "tryPick" -> true
    | IntrinsicModule.Seq, "max" -> true
    | IntrinsicModule.Seq, "min" -> true
    | IntrinsicModule.Seq, "minBy" -> true
    | IntrinsicModule.Seq, "maxBy" -> true
    | IntrinsicModule.Seq, "exists" -> true
    | IntrinsicModule.Seq, "forall" -> true
    | IntrinsicModule.Seq, "length" -> true
    | IntrinsicModule.Seq, "isEmpty" -> true
    | IntrinsicModule.Seq, "head" -> true
    | IntrinsicModule.Seq, "tryHead" -> true
    // Primitives - Alex witnesses directly
    | IntrinsicModule.List, ("empty" | "isEmpty" | "head" | "tail" | "cons") -> false
    | IntrinsicModule.Map, ("empty" | "isEmpty") -> false
    | IntrinsicModule.Set, ("empty" | "isEmpty") -> false
    | IntrinsicModule.Option, ("some" | "none") -> false
    | IntrinsicModule.Seq, "empty" -> false
    | IntrinsicModule.Seq, "getEnumerator" -> false
    // String storage operations have separate owning source recipes.
    | IntrinsicModule.String, "concat2" -> false
    // Library schemes (design (c); Dimensional_Range_Design.md §5): compare-and-select and the
    // rounding functions decompose; truncate, sqrt, atan2 and the transcendentals are atomic.
    | IntrinsicModule.Math, ("abs" | "sign" | "min" | "max" | "clamp" | "floor" | "ceiling" | "round") -> true
    // Everything else
    | _ -> false

let private reifiesValue (info: IntrinsicInfo) =
    (info.Module = IntrinsicModule.String && info.Operation = "length") ||
    ((info.Module = IntrinsicModule.Option || info.Module = IntrinsicModule.Result || info.Module = IntrinsicModule.Seq) && shouldDecomposeIntrinsic info)

//-------------------------------------------------------------------------
// Pass 3: Saturation Fan-Out (Recipe Creation)
//-------------------------------------------------------------------------

/// Determine if a node needs Baker saturation (basic check for fan-out predicate).
/// Note: For Applications, we do a preliminary check here; createSaturationRecipe
/// will do the full check with graph access.
let private needsSaturationBasic (node: SemanticNode) : bool =
    match node.Kind with
    | SemanticKind.Match _ -> true
    | SemanticKind.UnionCase _ -> true  // DU construction needs lowering to DUConstruct
    | SemanticKind.Application _ -> true  // May or may not need decomposition, checked in recipe creation
    | SemanticKind.Intrinsic info when reifiesValue info -> true
    | SemanticKind.Lambda(_, _, captures, _, LambdaContext.RegularClosure)
        when List.isEmpty captures -> true  // Zero-capture lambda may need closure pair (checked in recipe)
    | SemanticKind.VarRef (_, Some _) -> true  // A named function in value position is elaborated (checked in recipe)
    | _ -> false

/// Apply the appropriate recipe for an HOF intrinsic
let private applyIntrinsicRecipe
    (graph: SemanticGraph)
    (source: SemanticNode)
    (ctx: Context)
    (info: IntrinsicInfo)
    (args: NodeId list)
    (returnType: NativeType)
    : Result option =

    match info.Module with
    | IntrinsicModule.List ->
        let listArgType =
            args
            |> List.tryLast
            |> Option.bind (fun argId -> SemanticGraph.tryGetNode argId graph)
            |> Option.map (fun n -> n.Type)
            |> Option.bind extractListElementType

        match listArgType with
        | Some elemType ->
            // Every auxiliary type is read from the checked graph; the recipe
            // defaults none of them.
            let argType index =
                args |> List.tryItem index
                |> Option.bind (fun argId -> SemanticGraph.tryGetNode argId graph)
                |> Option.map (fun n -> n.Type)
            let outputElemType =
                if info.Operation = "tryPick" then extractOptionInnerType returnType
                else extractListElementType returnType
            let stateType =
                match info.Operation with
                | "fold" -> argType 1
                | "sumBy" -> Some returnType
                | "minBy" ->
                    argType 0 |> Option.bind (fun projection ->
                        match Clef.Compiler.NativeTypedTree.UnionFind.applySubst projection with
                        | NativeType.TFun (_, key) -> Some key
                        | _ -> None)
                | "forall2" -> argType 1 |> Option.bind extractListElementType
                | _ -> None
            ListRecipes.tryDecompose ctx info.Operation args elemType outputElemType stateType
        | None -> None

    | IntrinsicModule.Map ->
        let mapArgType =
            args
            |> List.tryLast
            |> Option.bind (fun argId -> SemanticGraph.tryGetNode argId graph)
            |> Option.map (fun n -> n.Type)
            |> Option.bind extractMapTypes

        match mapArgType with
        | Some (keyType, valueType) ->
            MapRecipes.tryDecompose ctx info.Operation args keyType valueType
        | None -> None

    | IntrinsicModule.Set ->
        let setArgType =
            args
            |> List.tryLast
            |> Option.bind (fun argId -> SemanticGraph.tryGetNode argId graph)
            |> Option.map (fun n -> n.Type)
            |> Option.bind extractSetElementType

        match setArgType with
        | Some elemType ->
            SetRecipes.tryDecompose ctx info.Operation args elemType
        | None -> None

    | IntrinsicModule.Option when info.Operation = "fold" || info.Operation = "foldBack" ->
        let supplied = args |> List.choose (fun id ->
            SemanticGraph.tryGetNode id graph |> Option.map (fun node -> id, node.Type))
        if supplied.Length <> args.Length then None
        else OptionRecipes.tryDecomposeFold ctx info.Operation supplied returnType
                (enclosingFunctionName graph ctx.InspiringNode)

    | IntrinsicModule.Option ->
        // The operation boundary is declared, not inferred from an argument's
        // type or the complete TFun spine. A defaultValue fallback may itself
        // be an option, and arguments after its option apply its function result.
        let optionArgType =
            args
            |> (match info.Operation with
                | "get" -> List.tryHead
                | "defaultValue" | "defaultWith" | "orElse" | "orElseWith" | "iter" -> List.tryItem 1
                | _ -> List.tryLast)
            |> Option.bind (fun argId -> SemanticGraph.tryGetNode argId graph)
            |> Option.map (fun n -> n.Type)
            |> Option.bind extractOptionInnerType

        match optionArgType with
        | Some innerType ->
            let outputType = extractOptionInnerType returnType
            OptionRecipes.tryDecompose ctx info.Operation args innerType outputType
        | None ->
            match args with
            | [callbackId] ->
                SemanticGraph.tryGetNode callbackId graph |> Option.bind (fun callback ->
                    OptionRecipes.tryDecomposePartial ctx info.Operation callbackId callback.Type returnType
                        (enclosingFunctionName graph ctx.InspiringNode))
            | _ -> None

    | IntrinsicModule.Result ->
        let supplied = args |> List.choose (fun id ->
            SemanticGraph.tryGetNode id graph |> Option.map (fun node -> id, node.Type))
        if supplied.Length <> args.Length then None
        else ResultRecipes.tryDecompose ctx info.Operation supplied returnType
                (enclosingFunctionName graph ctx.InspiringNode)

    | IntrinsicModule.Seq ->
        let supplied = args |> List.choose (fun id ->
            SemanticGraph.tryGetNode id graph |> Option.map (fun node -> id, node.Type))
        let enclosing = enclosingFunctionName graph ctx.InspiringNode
        let partial =
            if supplied.Length <> args.Length then None
            else SeqRecipes.tryDecomposePartial source ctx info.Operation supplied returnType enclosing
        match partial with
        | Some result -> Some result
        | None ->
            let seqArgType =
                args
                |> List.tryLast
                |> Option.bind (fun argId -> SemanticGraph.tryGetNode argId graph)
                |> Option.map (fun n -> n.Type)
                |> Option.bind extractSeqElementType

            match seqArgType with
            | Some elemType ->
                let outputElemType =
                    if info.Operation = "tryPick" then extractOptionInnerType returnType
                    else extractSeqElementType returnType
                let argType index =
                    args |> List.tryItem index
                    |> Option.bind (fun id -> SemanticGraph.tryGetNode id graph)
                    |> Option.map _.Type
                // fold's state, or minBy/maxBy's projected key, read from the checked graph.
                let stateType =
                    match info.Operation with
                    | "fold" -> argType 1
                    | "minBy" | "maxBy" ->
                        argType 0 |> Option.bind (fun projection ->
                            match Clef.Compiler.NativeTypedTree.UnionFind.applySubst projection with
                            | NativeType.TFun (_, key) -> Some key
                            | _ -> None)
                    | _ -> None
                SeqRecipes.tryDecomposeAt source ctx info.Operation args elemType outputElemType stateType
                    (enclosingFunctionName graph ctx.InspiringNode)
            | None -> None

    | IntrinsicModule.Math ->
        // The library schemes decompose over the arguments' resolved types (the operand's
        // carrier and dimension type its literals) and the application's result type.
        let argTypes =
            args |> List.choose (fun argId -> SemanticGraph.tryGetNode argId graph |> Option.map (fun n -> n.Type))
        if List.length argTypes = List.length args then
            NumericRecipes.tryDecompose ctx info.Operation args argTypes returnType
        else None

    | _ -> None

/// Convert a Baker Result to a Nanopass Recipe
let private toRecipe (originalNodeId: NodeId) (source: string) (result: Result) : Recipe =
    {
        OriginalNodeId = originalNodeId
        NewNodes = result.NewNodes @ result.AuxFunctions
        ReplacementRootId = result.ResultNodeId
        ElaborationKind = ElaborationKind.Baker
        NewEdges = []; ElaborationSource = source
    }

let private toRecipeResult (originalNodeId: NodeId) (source: string) (edges: Hyperedge list) (result: Result) : RecipeCreationResult =
    match result.Failure with
    | Some reason ->
        CreationFailed (
            reason,
            Map.ofList [ "operation", source; "nodeId", string (NodeId.value originalNodeId) ])
    | None ->
        RecipeCreated { toRecipe originalNodeId source result with NewEdges = edges }

/// Create a saturation recipe for a node.
/// RecipeCreator signature: SemanticNode -> SemanticGraph -> RecipeCreationResult
let private createSaturationRecipe (node: SemanticNode) (graph: SemanticGraph) : RecipeCreationResult =
    match node.Kind with
    | SemanticKind.Intrinsic info when info.Module = IntrinsicModule.Seq && not node.IsReachable ->
        // Flattening retains obsolete partial-call heads for source history.
        // They are not bare value occurrences and must not synthesize deferred
        // sequence bodies whose cuts have no live delimiter.
        NotApplicable "Unreachable Seq intrinsic has no live value occurrence"
    | SemanticKind.Intrinsic info when reifiesValue info ->
        // A call head is consumed by its application's recipe. Only value occurrences
        // need reification; explicit TypeApp may put a TypeAnnotation between the two.
        let rec isHead candidate =
            candidate = node.Id ||
            match SemanticGraph.tryGetNode candidate graph with
            | Some { Kind = SemanticKind.TypeAnnotation (inner, _) } -> isHead inner
            | _ -> false
        let isApplied = graph.Nodes |> Map.exists (fun _ candidate ->
            candidate.IsReachable &&
            match candidate.Kind with
            | SemanticKind.Application (head, _) -> isHead head
            | _ -> false)
        if isApplied then NotApplicable "Library intrinsic is an application head"
        else
            let name = sprintf "%s.%s" (IntrinsicModule.describe info.Module) info.Operation
            let ctx = mkContext node.Range node.Type graph.Platform name node.Id
            let reify =
                match info.Module with
                | IntrinsicModule.Option -> OptionRecipes.tryReifyValue
                | IntrinsicModule.Result -> ResultRecipes.tryReifyValue
                | IntrinsicModule.String -> StringRecipes.tryReifyValue
                | _ -> SeqRecipes.tryReifyValue node
            match reify ctx info.Operation node.Type (enclosingFunctionName graph node.Id) with
            | Some result ->
                let result = if info.Module = IntrinsicModule.Seq then SeqRecipes.bindSourceOccurrence node result else result
                toRecipeResult node.Id name [] result
            | None ->
                CreationFailed (
                    sprintf "CCS source checking did not settle a callable instance for library value %s at node %d: its type %s has no reifiable function shape" name (NodeId.value node.Id) (formatType node.Type),
                    Map.ofList [ "operation", name; "nodeId", string (NodeId.value node.Id) ])
    | SemanticKind.Application (funcNodeId, argNodeIds) ->
        match SemanticGraph.tryGetNode funcNodeId graph with
        | Some funcNode ->
            // Unwrap TypeAnnotation for generic intrinsics (e.g., Array.zeroCreate<'T>)
            let unwrappedKind =
                match funcNode.Kind with
                | SemanticKind.TypeAnnotation (innerNodeId, _) ->
                    SemanticGraph.tryGetNode innerNodeId graph |> Option.map _.Kind
                | _ -> Some funcNode.Kind

            match unwrappedKind with
            | None ->
                CreationFailed (
                    sprintf "PSG settlement (BakerSaturation) did not settle the annotated callee of application %d: annotated node %d names a node missing from the graph" (NodeId.value node.Id) (NodeId.value funcNodeId),
                    Map.ofList [ "nodeId", string (NodeId.value node.Id); "funcId", string (NodeId.value funcNodeId) ])
            | Some unwrappedKind ->
            match unwrappedKind with
            | SemanticKind.Intrinsic info when info.Module = IntrinsicModule.Seq && not node.IsReachable ->
                // The live flattened call owns its supplied values. Retain an
                // obsolete partial application without materializing another
                // closure and sequence producer for an unexecuted frontier.
                NotApplicable "Unreachable Seq application has no live formation frontier"
            | SemanticKind.Intrinsic info when shouldDecomposeIntrinsic info ->
                let hofName = sprintf "%s.%s" (IntrinsicModule.describe info.Module) info.Operation
                let ctx = mkContext node.Range Types.unitType graph.Platform hofName node.Id

                match applyIntrinsicRecipe graph node ctx info argNodeIds node.Type with
                | Some result ->
                    let result = if info.Module = IntrinsicModule.Seq then SeqRecipes.bindSourceOccurrence node result else result
                    toRecipeResult node.Id hofName [] result
                | None ->
                    let argTypes =
                        argNodeIds
                        |> List.map (fun id -> SemanticGraph.tryGetNode id graph |> Option.map (fun n -> formatType n.Type) |> Option.defaultValue "<missing>")
                        |> String.concat "; "
                    CreationFailed (
                        sprintf "Baker %s recipe did not settle a decomposition for application %d at %s:%d:%d: no recipe accepts the settled operand types [%s] with result %s"
                            hofName (NodeId.value node.Id) node.Range.File node.Range.Start.Line node.Range.Start.Column
                            argTypes
                            (formatType node.Type),
                        Map.ofList [
                            "operation", hofName
                            "nodeId", string (NodeId.value node.Id)
                            "argCount", string (List.length argNodeIds)
                        ]
                    )
            | SemanticKind.Intrinsic info ->
                NotApplicable (sprintf "Intrinsic %s.%s does not need decomposition" (IntrinsicModule.describe info.Module) info.Operation)
            | _ ->
                NotApplicable "Function node is not an Intrinsic"
        | None ->
            CreationFailed (
                sprintf "Function node %d not found in graph" (NodeId.value funcNodeId),
                Map.ofList [("funcId", string (NodeId.value funcNodeId))]
            )

    | SemanticKind.Match (scrutineeId, cases) ->
        let ctx = mkContext node.Range node.Type graph.Platform "Match" node.Id
        // Every pattern uses the selected-scope source protocol. Alex never
        // chooses guard ordering or extracts payloads ahead of selection.
        let result, evidence = MatchRecipes.enrichMatchWithEvidence graph ctx scrutineeId cases node.Type
        toRecipeResult node.Id "Match" evidence result

    | SemanticKind.UnionCase (caseName, caseIndex, payload) ->
        // Transform UnionCase to DUConstruct (lowered form for Alex)
        // DUConstruct adds arenaHint parameter (None = stack allocation)
        //
        // ARCHITECTURAL NOTE (February 2026): No Bits coercion.
        // Each DU case stores its native type directly into the byte-level memref.
        // memref.reinterpret_cast in Alex handles typed access at the MLIR level.
        // The "homogeneous payload slot" concept is eliminated — float stays float,
        // int stays int. Type fidelity preserved through to hardware backends.
        let ctx = mkContext node.Range node.Type graph.Platform "UnionCase" node.Id

        let newKind = SemanticKind.DUConstruct (caseName, caseIndex, payload, None)
        let newNode =
            { Id = NodeId.fresh()
              Kind = newKind
              Range = node.Range
              Type = node.Type
              SRTPResolution = node.SRTPResolution
              ArenaAffinity = node.ArenaAffinity
              LayoutHint = node.LayoutHint
              Children = match payload with Some id -> [id] | None -> []
              Parent = None
              Metadata = node.Metadata
              IsReachable = true
              EmissionStrategy = node.EmissionStrategy
              ValueRange = None }
            |> markBaker "UnionCase" ctx.ExpansionId
        let result = mkResultNoShadow [newNode] newNode.Id []
        RecipeCreated (toRecipe node.Id "UnionCase" result)

    | SemanticKind.Lambda(params', body, captures, enclosing, context) when List.isEmpty captures ->
        // Anonymous function expressions are values in bindings, fields, branches and
        // returns as well as arguments. Named declarations remain direct functions.
        // When a lambda is passed as an argument, it needs closure pair construction
        // ({code_ptr, null_env}) even with zero captures, for uniform calling convention.
        //
        // This is a DMM decision: the compiler constructs the closure pair on behalf of
        // the developer. The developer writes `(fun x -> x * 2)` and the compiler
        // handles the value representation.
        let isInValuePosition =
            node.Metadata |> Map.tryFind ClosureMetadata.LambdaExpression = Some (MetadataValue.Bool true) ||
            match node.Parent with
            | Some parentId ->
                match SemanticGraph.tryGetNode parentId graph with
                | Some parentNode ->
                    match parentNode.Kind with
                    | SemanticKind.Application(_, args) ->
                        // Lambda is an argument to a function application
                        List.contains node.Id args
                    | _ -> false
                | None -> false
            | None -> false

        if isInValuePosition && not (isNativeCallbackArgument graph node) then
            let ctx = mkContext node.Range node.Type graph.Platform "Lambda" node.Id
            // Enrichment: create a new Lambda node identical to the original
            // but with ClosureMetadata marking it for closure pair construction.
            let enrichedNode =
                { Id = NodeId.fresh()
                  Kind = SemanticKind.Lambda(params', body, captures, enclosing, context)
                  Range = node.Range
                  Type = node.Type
                  SRTPResolution = node.SRTPResolution
                  ArenaAffinity = node.ArenaAffinity
                  LayoutHint = node.LayoutHint
                  Children = node.Children
                  Parent = None
                  Metadata =
                      node.Metadata
                      |> Map.add ClosureMetadata.RequiresClosurePair (MetadataValue.Bool true)
                  IsReachable = true
                  EmissionStrategy = node.EmissionStrategy
                  ValueRange = None }
                |> markBaker "Lambda" ctx.ExpansionId
            let result = mkResultNoShadow [enrichedNode] enrichedNode.Id []
            RecipeCreated (toRecipe node.Id "Lambda" result)
        else
            NotApplicable "Zero-capture lambda not in value position"

    | SemanticKind.VarRef (name, Some defId) ->
        // A named, capture-free declaration in value position needs a closure pair.
        // A reference to an existing function value already denotes a pair and must be
        // evaluated here, especially when it reads a mutable slot. Elaborating that
        // reference into a forwarding lambda would change snapshot semantics.
        // Capturing named declarations require a separate promotion plan.
        let definitionArity =
            match SemanticGraph.tryGetNode defId graph with
            | Some { Kind = SemanticKind.Binding (_, false, _, _); Children = lambdaId :: _ } ->
                match SemanticGraph.tryGetNode lambdaId graph with
                | Some ({ Kind = SemanticKind.Lambda (params', _, captures, _, _) } as lambda)
                    when List.isEmpty captures &&
                         Map.tryFind ClosureMetadata.LambdaExpression lambda.Metadata <> Some (MetadataValue.Bool true) &&
                         Map.tryFind ClosureMetadata.RequiresClosurePair lambda.Metadata <> Some (MetadataValue.Bool true) ->
                    Some params'.Length
                | _ -> None
            | _ -> None
        let inCallPosition =
            // Grouping and shallow explicit demand do not create another
            // callable activation. Preserve each wrapper and its frontier;
            // only suppress unnecessary eta reification of the named callee.
            let rec calleeUse seen (child: SemanticNode) =
                if Set.contains child.Id seen then false else
                let seen = Set.add child.Id seen
                match child.Parent with
                | None -> true // no parent: not a use
                | Some parentId ->
                    match SemanticGraph.tryGetNode parentId graph with
                    | Some { Kind = SemanticKind.Application(funcId, _) } -> funcId = child.Id
                    | Some ({ Kind = SemanticKind.TypeAnnotation(inner, declared) } as parent)
                        when inner = child.Id && parent.Children = [child.Id] &&
                             Clef.Compiler.NativeTypedTree.UnionFind.applySubst parent.Type = Clef.Compiler.NativeTypedTree.UnionFind.applySubst declared &&
                             Clef.Compiler.NativeTypedTree.UnionFind.applySubst declared = Clef.Compiler.NativeTypedTree.UnionFind.applySubst child.Type ->
                        calleeUse seen parent
                    | Some ({ Kind = SemanticKind.EagerExpr _ } as parent)
                        when Clef.Compiler.PSGSaturation.SemanticGraph.ExplicitDemand.operand graph parent.Id = Some child.Id ->
                        calleeUse seen parent
                    | _ -> false
            calleeUse Set.empty node
        // Spatial design fields refer to source declarations. Their owners
        // settle the exact Step/Compute identity and external ingress; these
        // references do not construct runtime closure values.
        let rec inSpatialModuleDeclaration (nodeId: NodeId) =
            match SemanticGraph.tryGetNode nodeId graph with
            | Some { Kind = SemanticKind.Binding (_, _, _, Some (DeclRoot.HardwareModule | DeclRoot.KernelModule)) } -> true
            | Some { Kind = SemanticKind.Binding _ } -> false
            | Some { Kind = SemanticKind.Lambda _ } -> false
            | Some { Parent = Some parentId } -> inSpatialModuleDeclaration parentId
            | _ -> false
        let rec resolved (ty: NativeType) =
            match ty with
            | NativeType.TVar tv ->
                match Clef.Compiler.NativeTypedTree.UnionFind.find tv with
                | _, Some bound -> resolved bound
                | _ -> ty
            | _ -> ty
        let rec signature count ty =
            if count = 0 then Some([], resolved ty) else
            match resolved ty with
            | NativeType.TFun(domain, result) ->
                signature (count - 1) result |> Option.map (fun (domains, remaining) -> domain :: domains, remaining)
            | _ -> None
        let nativeTarget = Clef.Compiler.Baker.Recipes.BoundaryDeclarations.target graph node.Id
        match nativeTarget, definitionArity with
        | Some(declaration, _), _ when inCallPosition && declaration.Id <> defId &&
                                      Clef.Compiler.Baker.Recipes.BoundaryDeclarations.isExternal declaration ->
            let ctx = mkContext node.Range node.Type graph.Platform "NativeDeclarationAlias" node.Id
            let declarationName = match declaration.Kind with SemanticKind.Binding(name, _, _, _) -> name | _ -> name
            let reference =
                { node with Id = NodeId.fresh(); Kind = SemanticKind.VarRef(declarationName, Some declaration.Id)
                            Parent = None; Children = []; ValueRange = None }
                |> markBaker "NativeDeclarationAlias" ctx.ExpansionId
            let result = mkResultNoShadow [reference] reference.Id []
            RecipeCreated(toRecipe node.Id "NativeDeclarationAlias" result)
        | _, None ->
            NotApplicable "Reference is not to a capture-free named function"
        | _, Some _ when inCallPosition || isNativeCallbackArgument graph node || isDirectNativeAlias graph node ->
            NotApplicable "Function reference in call position"
        | _, Some _ when node.Parent |> Option.map inSpatialModuleDeclaration |> Option.defaultValue false ->
            NotApplicable "Declaration field of a spatial module design"
        | _, Some arity ->
            match resolved node.Type, signature arity node.Type with
            | (NativeType.TFun _ as funcType), Some(domains, resultType) ->
                let ctx = mkContext node.Range funcType graph.Platform "FunctionValue" node.Id
                let mk (kind: SemanticKind) (ty: NativeType) (children: NodeId list) : SemanticNode =
                    { Id = NodeId.fresh()
                      Kind = kind
                      Range = node.Range
                      Type = ty
                      SRTPResolution = node.SRTPResolution
                      ArenaAffinity = node.ArenaAffinity
                      LayoutHint = node.LayoutHint
                      Children = children
                      Parent = None
                      Metadata = Map.empty
                      IsReachable = true
                      EmissionStrategy = node.EmissionStrategy
                      ValueRange = None }
                    |> markBaker "FunctionValue" ctx.ExpansionId
                // Reification preserves the declaration's real boundary. A
                // function-valued result stays a result, rather than becoming
                // extra wrapper parameters with earlier actual demand.
                let parameterNodes = domains |> List.mapi (fun i domainTy ->
                    let paramName = sprintf "_eta%d" i
                    paramName, domainTy, mk (SemanticKind.PatternBinding paramName) domainTy [])
                let lambdaParams = parameterNodes |> List.map (fun (paramName, domainTy, param) -> (paramName, domainTy, param.Id))
                let paramRefs =
                    parameterNodes |> List.map (fun (paramName, domainTy, param) -> mk (SemanticKind.VarRef (paramName, Some param.Id)) domainTy [])
                let funcRef = mk (SemanticKind.VarRef (name, Some defId)) funcType []
                let directArgs = paramRefs |> List.map _.Id
                let call = mk (SemanticKind.Application (funcRef.Id, directArgs)) resultType (funcRef.Id :: directArgs)
                let body = { call with EmissionStrategy = EmissionStrategy.SeparateFunction 0 }
                // The enclosing function's name, as the checker records it for a written lambda
                let rec enclosingName (nodeId: NodeId) =
                    match SemanticGraph.tryGetNode nodeId graph with
                    | Some { Kind = SemanticKind.Lambda _; Parent = Some bindingId } ->
                        match SemanticGraph.tryGetNode bindingId graph with
                        | Some { Kind = SemanticKind.Binding (bindingName, _, _, _) } -> Some bindingName
                        | _ -> None
                    | Some { Kind = SemanticKind.Lambda _ } -> None
                    | Some { Parent = Some parentId } -> enclosingName parentId
                    | _ -> None
                let enclosing = node.Parent |> Option.bind enclosingName
                let paramIds = lambdaParams |> List.map (fun (_, _, id) -> id)
                let lambda0 = mk (SemanticKind.Lambda (lambdaParams, body.Id, [], enclosing, LambdaContext.RegularClosure)) funcType (paramIds @ [body.Id])
                let lambda = { lambda0 with Metadata = lambda0.Metadata |> Map.add ClosureMetadata.RequiresClosurePair (MetadataValue.Bool true) }
                let paramBindings = parameterNodes |> List.map (fun (_, _, param) -> param)
                let result = mkResultNoShadow (paramBindings @ paramRefs @ [funcRef; body; lambda]) lambda.Id []
                RecipeCreated (toRecipe node.Id "FunctionValue" result)
            | _ ->
                CreationFailed (
                    sprintf "CCS source checking did not settle a function type of arity %d for value-position reference '%s' at node %d: found %s" arity name (NodeId.value node.Id) (formatType node.Type),
                    Map.ofList [ "nodeId", string (NodeId.value node.Id); "definition", string (NodeId.value defId) ])

    | _ ->
        NotApplicable "Node kind does not need saturation"

/// Run Pass 3: Saturation Fan-Out
/// Identifies nodes needing saturation and creates recipes in parallel.
let fanOut (graph: SemanticGraph) : RecipeSet =
    FanOut.fanOut "Saturation" (fun node -> node.IsReachable && needsSaturationBasic node) createSaturationRecipe graph

type private FormatIntegerRefusal =
    | NotFormatCallee
    | NoAdmittedRange

/// Collect the receiving graph's integer formatting recipes and their eligibility diagnostics.
let internal formatIntegerRecipes (graph: SemanticGraph) : RecipeSet =
    let classify (node: SemanticNode) (graph: SemanticGraph) =
        match node.Kind with
        | SemanticKind.Application(callee, [argument]) ->
            match graph.Nodes.TryFind callee with
            | Some { Kind = SemanticKind.Intrinsic { Module = IntrinsicModule.Format; Operation = "int" } } ->
                let ctx = mkContext node.Range node.Type graph.Platform "Format.int" node.Id
                match StringRecipes.tryFormatInteger ctx graph argument with
                | Some result -> Ok (toRecipeResult node.Id "Format.int" [] result)
                | None -> Error NoAdmittedRange
            | _ -> Error NotFormatCallee
        | _ -> Error NotFormatCallee
    let create node graph =
        match classify node graph with
        | Ok result -> result
        | Error NotFormatCallee -> NotApplicable "Not an integer formatting application."
        | Error NoAdmittedRange -> NotApplicable "Integer formatting has no admitted finite source range."
    FanOut.fanOut "Format.int" (fun node -> node.IsReachable && needsSaturationBasic node) create graph

/// Range-dependent string construction precedes string storage and borrow settlement.
let formatIntegers (graph: SemanticGraph) : SemanticGraph =
    let recipes = formatIntegerRecipes graph
    if recipes.Recipes.IsEmpty then graph else FoldIn.foldIn recipes graph

/// Selective rebuild keeps the complete graph available to recipes, while
/// admitting only invalidated source occurrences to recipe creation.
let fanOutScopes (scopes: Set<NodeId>) (graph: SemanticGraph) : RecipeSet =
    FanOut.fanOutAt scopes "Saturation" (fun node -> node.IsReachable && needsSaturationBasic node) createSaturationRecipe graph

//-------------------------------------------------------------------------
// Pass 4: Saturation Fold-In
//-------------------------------------------------------------------------

/// Run Pass 4: Saturation Fold-In
/// Builds fresh PSG with saturation structures applied.
/// Uses generic FoldIn - the recipes from Pass 3 drive the transformation.
let foldIn (recipeSet: RecipeSet) (graph: SemanticGraph) : SemanticGraph =
    FoldIn.foldIn recipeSet graph |> BranchOccurrences.normalize
