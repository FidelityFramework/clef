// Copyright (c) Microsoft Corporation.  All Rights Reserved.  See License.txt in the project root for license information.

/// Public API for Clef Compiler Service.
/// Provides native type checking for Composer consumption.
///
/// This module builds a unified SemanticGraph where:
/// - Types are attached during construction (not post-hoc)
/// - Module structure is preserved
/// - Source locations are properly tracked
/// - Hard prune is applied before returning
module Clef.Compiler.NativeService

open Clef.Compiler.Syntax
open Clef.Compiler.Text
open Clef.Compiler.NativeTypedTree.DimensionAlgebra
open Clef.Compiler.NativeTypedTree.MeasureEnvironment
open Clef.Compiler.NativeTypedTree.NativeTypes

open Clef.Compiler.PSGSaturation.SemanticGraph.Types
open Clef.Compiler.PSGSaturation.SemanticGraph.Core
open Clef.Compiler.PSGSaturation.SemanticGraph.NodeBuilder
open Clef.Compiler.PSGSaturation.SemanticGraph.Diagnostics
open Clef.Compiler.PSGSaturation.SemanticGraph.Reachability
module DepthAnalysis = Clef.Compiler.PSGSaturation.SemanticGraph.DepthAnalysis
module PlatformDeclaration = Clef.Compiler.PSGSaturation.SemanticGraph.PlatformDeclaration
module RangeAnalysis = Clef.Compiler.PSGSaturation.SemanticGraph.RangeAnalysis
module Placement = Clef.Compiler.PSGSaturation.SemanticGraph.Placement
module Curry = Clef.Compiler.PSGSaturation.SemanticGraph.Curry
module FunctionPointers = Clef.Compiler.PSGSaturation.SemanticGraph.FunctionPointers
module Escape = Clef.Compiler.PSGSaturation.SemanticGraph.Escape
module Meets = Clef.Compiler.PSGSaturation.SemanticGraph.Meets
module PlatformBindings = Clef.Compiler.PSGSaturation.SemanticGraph.PlatformBindings
module Roots = Clef.Compiler.PSGSaturation.SemanticGraph.Roots
open Clef.Compiler.NativeTypedTree.NameResolution
module NameResolution = Clef.Compiler.NativeTypedTree.NameResolution
open Clef.Compiler.NativeTypedTree.Expressions.Types

// Handler module aliases for qualified dispatch
module Literals = Clef.Compiler.NativeTypedTree.Expressions.Literals
module Identity = Clef.Compiler.NativeTypedTree.Expressions.Identity
module Applications = Clef.Compiler.NativeTypedTree.Expressions.Applications
module Bindings = Clef.Compiler.NativeTypedTree.Expressions.Bindings
module Collections = Clef.Compiler.NativeTypedTree.Expressions.Collections
module ControlFlow = Clef.Compiler.NativeTypedTree.Expressions.ControlFlow
module TypeOperations = Clef.Compiler.NativeTypedTree.Expressions.TypeOperations
module Patterns = Clef.Compiler.NativeTypedTree.Expressions.Patterns

// Infrastructure modules - use qualified names to avoid conflicts
module PhaseConfig = Clef.Compiler.NativeTypedTree.Infrastructure.PhaseConfig
module PhaseTypes = Clef.Compiler.NativeTypedTree.Infrastructure.PhaseTypes
module PhaseEmitter = Clef.Compiler.NativeTypedTree.Infrastructure.PhaseEmitter

// Nanopass modules - Four-pass elaboration pipeline (January 2026)
module Monomorphization = Clef.Compiler.Nanopass.Monomorphization
module IntrinsicElaboration = Clef.Compiler.Nanopass.IntrinsicElaboration
module BakerSaturation = Clef.Compiler.Nanopass.BakerSaturation
module RecipeSerialization = Clef.Compiler.Nanopass.Serialization
module ObligationElaboration = Clef.Compiler.Nanopass.ObligationElaboration
module NodeProofs = Clef.Compiler.Nanopass.NodeProofs
module ObligationDischarge = Clef.Compiler.Nanopass.ObligationDischarge

open Clef.Compiler.NativeTypedTree.UnionFind
open Clef.Compiler.NativeTypedTree.Unify
open Clef.Compiler.DiagnosticsLogger
open Clef.Compiler.Features
open Clef.Compiler.Lexhelp
open Clef.Compiler.UnicodeLexing
open Clef.Compiler.LexFilter
open Clef.Compiler.IO
open Clef.Compiler.Xml
open Clef.Compiler.SyntaxTrivia
open Internal.Utilities.Text.Lexing
open Internal.Utilities

//-------------------------------------------------------------------------
// Parsing
//-------------------------------------------------------------------------

/// Parse options for the parser
type ParseOptions = {
    /// Conditional compilation defines (e.g., ["DEBUG"; "TRACE"])
    Defines: string list
    /// Whether to use indentation-aware syntax (default: true)
    IndentationAware: bool
}

/// Default parse options
let defaultParseOptions = {
    Defines = []
    IndentationAware = true
}

/// Parse result containing either success or error
type ParseResult =
    | ParseSuccess of ParsedInput
    | ParseError of errors: string list

/// Convert ParsedImplFileFragment to SynModuleOrNamespace
let private fragmentToModuleOrNamespace (fragment: ParsedImplFileFragment) : SynModuleOrNamespace =
    match fragment with
    | ParsedImplFileFragment.AnonModule(decls, range) ->
        // Anonymous module - create a module with empty name
        SynModuleOrNamespace(
            [],  // longId - empty for anonymous
            false,  // isRecursive
            SynModuleOrNamespaceKind.AnonModule,
            decls,
            PreXmlDoc.Empty,
            [],  // attribs
            None,  // accessibility
            range,
            { LeadingKeyword = SynModuleOrNamespaceLeadingKeyword.None }
        )
    | ParsedImplFileFragment.NamedModule namedModule ->
        namedModule
    | ParsedImplFileFragment.NamespaceFragment(longId, isRecursive, kind, decls, xmlDoc, attributes, range, trivia) ->
        SynModuleOrNamespace(
            longId,
            isRecursive,
            kind,
            decls,
            xmlDoc,
            attributes,
            None,  // accessibility
            range,
            trivia
        )

/// Convert ParsedImplFile to ParsedImplFileInput
let private implFileToInput (fileName: string) (implFile: ParsedImplFile) : ParsedImplFileInput =
    let (ParsedImplFile(hashDirectives, fragments)) = implFile

    // Convert fragments to SynModuleOrNamespace list
    let contents = fragments |> List.map fragmentToModuleOrNamespace

    // Create qualified name from file name
    let baseName =
        match System.IO.Path.GetFileNameWithoutExtension(fileName) with
        | null -> failwith $"Cannot extract base name from file: {fileName}"
        | name -> name
    let qualifiedName = QualifiedNameOfFile(Ident(baseName, Range.range0))

    ParsedImplFileInput(
        fileName,
        false,  // isScript
        qualifiedName,
        hashDirectives,
        contents,
        (true, false),  // flags: (isLastCompiland, isExe)
        { ConditionalDirectives = []; WarnDirectives = []; CodeComments = [] },  // trivia
        Set.empty  // identifiers
    )

/// Parse F# source code from a string.
/// This is the entry point for testing the full pipeline from source to SemanticGraph.
///
/// Parameters:
///   source - The F# source code to parse
///   fileName - The file name to associate with the source (for error messages and ranges)
///   options - Parse options (defaults to defaultParseOptions)
///
/// Returns:
///   ParseResult - Either ParseSuccess with the ParsedInput, or ParseError with error messages
let parseString (source: string) (fileName: string) (options: ParseOptions) : ParseResult =
    Clef.Compiler.CheckExecution.synchronized (fun () ->
        try
            // Create the lexbuf from the source string
            let strictIndentation = if options.IndentationAware then Some true else None
            let lexbuf = StringAsLexbuf(false, LanguageVersion.Default, strictIndentation, source)

            // Set up position info with the file name
            resetLexbufPos fileName lexbuf

            // Create the diagnostics logger for capturing errors, and install it, with the Parse phase,
            // for the duration of the parse: the parser reports through the thread-installed logger
            // (ParseHelpers.reportParseErrorAt is `errorR`), not through the logger handed to the lexer,
            // so without this installation every parse error went to the discarding default logger and
            // a damaged tree reached the checker with no diagnostic (found 2026-09-04 by the dimensional
            // vetting harness: a syntax error surfaced downstream as "No declaration roots found in PSG").
            let diagnosticsLogger = CapturingDiagnosticsLogger("parseString")
            use _installedLogger = UseDiagnosticsLogger diagnosticsLogger
            use _installedPhase = UseBuildPhase BuildPhase.Parse

            // Create lexer arguments
            let resourceManager = LexResourceManager()
            let indentationSyntaxStatus = IndentationAwareSyntaxStatus(options.IndentationAware, warn = true)
            let lexargs = mkLexargs(
                options.Defines,
                indentationSyntaxStatus,
                resourceManager,
                [],  // ifdefStack
                diagnosticsLogger,
                PathMap.empty,  // pathMap
                true  // applyLineDirectives
            )

            // Create the raw lexer function
            // skipWhitespaceTokens = true (as in FCS) - critical for proper parsing
            let skipWhitespaceTokens = true
            let rawLexer (lexbuf: LexBuffer<char>) =
                Clef.Compiler.Lexer.token lexargs skipWhitespaceTokens lexbuf

            // Create the LexFilter for indentation-aware parsing
            let lexFilter = LexFilter(
                indentationSyntaxStatus,
                false,  // compilingFSharpCore
                rawLexer,
                lexbuf,
                false   // debug
            )

            // Create the token function for the parser
            let tokenFunc (_lexbuf: LexBuffer<char>) =
                lexFilter.GetToken()

            // Parse the implementation file
            let parsedImplFile = Clef.Compiler.Parser.implementationFile tokenFunc lexbuf

            // Convert to ParsedImplFileInput and wrap in ParsedInput
            let implFileInput = implFileToInput fileName parsedImplFile
            let parsedInput = ParsedInput.ImplFile implFileInput

            // Every error-severity diagnostic the parse logged is a parse failure. The message is
            // located where the exception carries a range; the parser family takes its CCS codes with
            // the step-4 mapping table (Dimensional_Vetting_Plan.md D3), so no code is minted here.
            // An inherited lexer or parser diagnostic keeps its F# number under the CCS prefix
            // (error-handling.md, the CCS code table): F# number 10 is CCS0010, 58 is CCS0058.
            let located (number: int) (m: range) (text: string) =
                sprintf "CCS%04d: %s(%d,%d): %s" number m.FileName m.StartLine (m.StartColumn + 1) text
            let rec render (exn: exn) =
                match exn with
                | DiagnosticWithText(number, text, m) -> located number m text
                | Clef.Compiler.ParseHelpers.IndentationProblem(text, m) -> located 58 m text
                | Clef.Compiler.ParseHelpers.SyntaxError(_, m) -> located 10 m "Syntax error: unexpected token"
                | WrappedError(inner, m) ->
                    match inner with
                    | DiagnosticWithText _ | Clef.Compiler.ParseHelpers.IndentationProblem _ | Clef.Compiler.ParseHelpers.SyntaxError _ -> render inner
                    | _ -> located 0 m inner.Message
                | _ -> exn.Message
            let errors =
                diagnosticsLogger.Diagnostics
                |> List.choose (fun diag ->
                    if diag.Severity = Clef.Compiler.Diagnostics.FSharpDiagnosticSeverity.Error then
                        Some (render diag.Exception)
                    else
                        None)

            if List.isEmpty errors then
                ParseSuccess parsedInput
            else
                ParseError errors

        with
        | ex ->
            ParseError [sprintf "Parse error: %s" ex.Message]
    )

/// Parse F# source code from a string using default options.
let parseStringWithDefaults (source: string) (fileName: string) : ParseResult =
    parseString source fileName defaultParseOptions

//-------------------------------------------------------------------------
// Check Options
//-------------------------------------------------------------------------

/// Options for project checking
type CheckOptions = {
    /// Conditional compilation defines (e.g., ["DEBUG"; "TRACE"])
    Defines: string list
}

/// Default check options
let defaultCheckOptions = {
    Defines = []
}

//-------------------------------------------------------------------------
// Diagnostic Helpers
//-------------------------------------------------------------------------

/// Convert unification errors to diagnostics. A measure failure carries its own code (design b.5:
/// CCS8040 with both sides rendered plus the residual, CCS8041 for no integer solution, the
/// CCS8048 family for an unrepresentable exponent); every other case carries its own CCS code (D3, error-handling.md's table) since
/// the D3 mapping table lands with CS-7.
let private errorsToDiagnostics (errors: UnificationError list) : Diagnostic list =
    errors |> List.map (fun e ->
        let range =
            match e with
            | TypeMismatch(_, _, r) -> r
            | InfiniteType(_, _, r) -> r
            | ArityMismatch(_, _, r) -> r
            | TupleLengthMismatch(_, _, r) -> r
            | TupleKindMismatch(_, _, r) -> r
            | ByrefKindMismatch(_, _, r) -> r
            | MeasureMismatch(_, _, _, r) -> r
            | NoIntegerSolution(_, _, _, r) -> r
            | MeasureExponentOutOfRange(_, _, r) -> r
            | NotNumeric(_, _, r) -> r
            | OperandKindMismatch(_, _, _, r) -> r
        let code =
            match e with
            | NotNumeric(op, _, _) when isConversionSource op -> DiagnosticCodes.CCS8002_ConversionSourceNotNumeric
            | NotNumeric _ | OperandKindMismatch _ -> DiagnosticCodes.CCS8000_NotNumeric
            | MeasureMismatch _ -> DiagnosticCodes.CCS8040_MeasureMismatch
            | NoIntegerSolution _ -> DiagnosticCodes.CCS8041_NoIntegerSolution
            | MeasureExponentOutOfRange _ -> DiagnosticCodes.CCS8048_RationalMeasureExponent
            | TypeMismatch _ -> DiagnosticCodes.CCS8003_TypeMismatch
            | InfiniteType _ -> DiagnosticCodes.CCS8005_InfiniteType
            | ArityMismatch _ -> DiagnosticCodes.CCS8004_ArityMismatch
            | TupleLengthMismatch _ | TupleKindMismatch _ -> DiagnosticCodes.CCS8006_TupleMismatch
            | ByrefKindMismatch _ -> DiagnosticCodes.CCS8007_ByrefKindMismatch
        {
            Severity = NativeDiagnosticSeverity.Error
            Code = code
            Message = formatError e
            Range = range
            RelatedNodes = []
            Reachability = ReachabilityContext.Unknown
        }
    )

/// Solve constraints and return diagnostics. Equality constraints first (they determine the
/// base types), then the deferred member constraints against the environment's record table.
let private solveAndGetDiagnostics (env: TypeEnv) (constraints: Constraint list) : Diagnostic list =
    let solveErrors =
        match solveConstraints constraints with
        | Solved | Deferred _ -> []
        | Failed errors -> errors
    let memberErrors, pending = dischargeMemberConstraints env constraints
    let render names ty =
        let representativeId tp = (find tp |> fst).Id
        let names =
            (names, collectDisplayedTypeParams ty)
            ||> List.fold (fun names tp ->
                if tp.Kind = TypeParamKind.Type && tp.HasInferredName then
                    let id = representativeId tp
                    if Map.containsKey id names then names
                    else Map.add id (anonymousTypeParamName tp.Kind (Map.count names)) names
                else names)
        let spelling (tp: TypeParam) =
            if tp.Kind = TypeParamKind.Type && tp.HasInferredName then
                Map.tryFind (representativeId tp) names |> Option.defaultValue tp.Name
            elif tp.Kind = TypeParamKind.Type && tp.Name.Length > 1 && tp.Name[0] = '\'' then
                "'" + PrettyNaming.NormalizeIdentifierBackticks tp.Name[1..]
            else tp.Name
        formatTypeWithParameterName spelling ty, names
    let memberDiagnostics =
        pending |> List.mapFold (fun names constraint' ->
            match constraint' with
            | Constraint.HasMember(receiver, name, result, range) when not (isGeneralizedMemberConstraint env constraint') ->
                match applySubst receiver with
                | NativeType.TError _ -> None, names
                | actual ->
                    let receiver, names = render names actual
                    let code, message, names =
                        match actual with
                        | NativeType.TVar _ ->
                            let result, names = render names (applySubst result)
                            DiagnosticCodes.CCS8711_UnsupportedConstraint,
                            $"Member constraint '{receiver}.{name}: {result}' remains unresolved; supply receiver context or retain it in an inline member scheme.", names
                        | _ ->
                            DiagnosticCodes.CCS8702_UndefinedField, $"Type '{receiver}' does not define member '{name}'.", names
                    Some {
                        Severity = NativeDiagnosticSeverity.Error
                        Code = code
                        Message = message
                        Range = range
                        RelatedNodes = []
                        Reachability = ReachabilityContext.Unknown
                    }, names
            | _ -> None, names) Map.empty
        |> fst |> List.choose id
    errorsToDiagnostics (solveErrors @ memberErrors) @ memberDiagnostics

//-------------------------------------------------------------------------
// Let-polymorphism for top-level functions
//-------------------------------------------------------------------------

/// Number of constraints already solved incrementally (constraints are prepended, so the
/// unsolved ones are the head of the list). Reset at the start of every check.
let mutable private solvedConstraintCount = 0

/// Solve the constraints accumulated since the last incremental solve. Unification is
/// order-independent for equality constraints, so solving early yields the same final
/// substitution as the batch solve at the end; diagnostics are reported by that final solve.
let private solveNewConstraints (env: TypeEnv) : unit =
    let all = !(env.Constraints)
    let total = List.length all
    let fresh = total - solvedConstraintCount
    if fresh > 0 then
        let newOnes = all |> List.take fresh
        solveConstraints newOnes |> ignore
        dischargeMemberConstraints env newOnes |> ignore
        solvedConstraintCount <- total

/// A binding node whose right-hand side is a function expression (its one child is a Lambda).
let private isFunctionBindingNode (builder: NodeBuilder) (node: SemanticNode) : bool =
    match node.Kind, node.Children with
    | SemanticKind.Binding _, [childId] ->
        match Map.tryFind childId builder.Nodes with
        | Some { Kind = SemanticKind.Lambda _ } -> true
        | _ -> false
    | _ -> false

/// The parent of every node, read from the children lists, which are complete by construction:
/// the `Parent` field is set only where a checker arm calls `SetParent`, and an expression node's
/// is usually still `None` here (the graph's links are completed by a later pass). Every walk up
/// the tree in this file reads this index.
let private parentIndex (nodes: Map<NodeId, SemanticNode>) : Map<NodeId, NodeId> =
    nodes
    |> Map.fold (fun index _ node ->
        node.Children |> List.fold (fun index child -> Map.add child node.Id index) index) Map.empty

/// Whether `ancestorId` is an ancestor of `node` in the graph.
let private hasAncestor (parents: Map<NodeId, NodeId>) (ancestorId: NodeId) (node: SemanticNode) : bool =
    let rec up (id: NodeId option) =
        match id with
        | None -> false
        | Some i when i = ancestorId -> true
        | Some i -> up (Map.tryFind i parents)
    up (Map.tryFind node.Id parents)

/// The ids of the measure variables (in numeric positions) and carrier variables free in a type.
let private freeMeasureAndCarrierIds (ty: NativeType) : Set<int> =
    let measures = freeMeasureVars ty |> List.map (fun v -> v.Id)
    let carriers = collectFreeTypeParams ty |> List.filter (fun tp -> tp.Kind = TypeParamKind.Carrier) |> List.map (fun tp -> tp.Id)
    Set.ofList (measures @ carriers)

/// The measure and carrier variables free in the environment at a top-level binding (design b.4
/// step 2), resolved through the stores: those of every other binding the checker has not
/// generalised, outside the binding's own subtree (its locals are its own). The resolvers are
/// functions and cannot be enumerated, so the bindings checked so far are read from the graph.
let private envFreeMeasureAndCarrierIds (builder: NodeBuilder) (binding: SemanticNode) : Set<int> =
    let parents = parentIndex builder.Nodes
    builder.Nodes
    |> Map.toSeq
    |> Seq.map snd
    |> Seq.filter (fun n ->
        match n.Kind with
        | SemanticKind.Binding _ -> n.Id <> binding.Id && not (hasAncestor parents binding.Id n)
        | _ -> false)
    |> Seq.map (fun n ->
        match applySubst n.Type with
        | NativeType.TForall _ -> Set.empty
        | ty -> freeMeasureAndCarrierIds ty)
    |> Set.unionMany

/// Generalize a top-level, non-recursive, non-inline, non-extern function binding whose type
/// still has free type, carrier or measure variables after solving the constraints so far
/// (design b.4). The Binding node and the environment carry the TForall scheme (each use
/// instantiates it freshly, see Identity); the Lambda keeps the monotype and is monomorphized
/// per instantiation later (carrier instantiations split bodies; measure-only ones do not, d.3).
let private generalizeTopLevelFunction (builder: NodeBuilder) (env: TypeEnv) (node: SemanticNode) (isInline: bool) : NativeType =
    let isFunctionBinding =
        match node.Kind with
        | SemanticKind.Binding (_, false, false, None) -> isFunctionBindingNode builder node
        | _ -> false
    let isExtern = node.Metadata.ContainsKey "FidelityExtern.Library"
    if isFunctionBinding && not isInline && not isExtern then
        solveNewConstraints env
        let resolved = applySubst node.Type
        // The environment is walked only when there is a measure or carrier variable to subtract.
        let envFree = if hasFreeMeasureOrCarrierVars resolved then envFreeMeasureAndCarrierIds builder node else Set.empty
        let captured = env.BindingTypes |> Map.toSeq |> Seq.map (snd >> applySubst >> freeTypeVars) |> Set.unionMany
        let envFree = Set.union envFree captured |> memberGeneralizationExclusions env false
        match generalizeType envFree resolved with
        | NativeType.TForall _ as scheme ->
            builder.SetType(node.Id, scheme)
            scheme
        | _ -> node.Type
    else
        node.Type

//-------------------------------------------------------------------------
// The residual check at non-generalisable bindings (design b.4, c.1; CCS8047, CCS8001)
//-------------------------------------------------------------------------

/// The variables a binding's type may leave open because an enclosing binding quantifies them:
/// the parameters of every enclosing scheme, and the free measure and carrier variables of every
/// enclosing function binding the checker did not generalise (a recursive or nested function,
/// generalisable by the spec and monomorphic here by this checker's gap). `None` under an
/// `inline` function: its body is re-checked at every expansion site, so its variables are
/// quantified by expansion and nothing under it is reported.
let private quantifiedByEnclosing (builder: NodeBuilder) (parents: Map<NodeId, NodeId>) (node: SemanticNode) : Set<int> option =
    let rec up (id: NodeId option) (acc: Set<int>) : Set<int> option =
        match id |> Option.bind (fun i -> Map.tryFind i builder.Nodes) with
        | None -> Some acc
        | Some parent when parent.Metadata.ContainsKey "Inline" -> None
        | Some parent ->
            let acc =
                match parent.Kind, applySubst parent.Type with
                | SemanticKind.Binding _, NativeType.TForall(typars, _) ->
                    typars |> List.fold (fun s tp -> Set.add tp.Id s) acc
                | SemanticKind.Binding _, ty when isFunctionBindingNode builder parent ->
                    Set.union acc (freeMeasureAndCarrierIds ty)
                | _ -> acc
            up (Map.tryFind parent.Id parents) acc
    up (Map.tryFind node.Id parents) Set.empty

/// After every constraint of the program is solved: a value binding (a binding whose right-hand
/// side is not a function expression, the spec's non-generalisable case as this checker draws
/// it) whose resolved type still mentions a measure variable no enclosing scheme quantifies is
/// CCS8047; one that still mentions a carrier variable, or the `+` dispatch variable, is
/// CCS8001. Never defaulted (design b.4, c.1). One diagnostic per code per binding, at the
/// binding's range. Function bindings are not checked here: a generalised one carries its
/// scheme, and a recursive or nested one is generalisable by the spec. A binding whose range
/// already carries an error (`reported`) is not checked, and the variables its type leaves open
/// are not reported at any other binding either: a variable left open by a failed unification
/// is that failure's, not a second one.
let private residualDiagnostics (builder: NodeBuilder) (reported: Diagnostic list) : Diagnostic list =
    let alreadyFailed (node: SemanticNode) =
        reported
        |> List.exists (fun d ->
            d.Severity = NativeDiagnosticSeverity.Error
            && d.Range.File = node.Range.File
            && d.Range.Start.Line >= node.Range.Start.Line
            && d.Range.Start.Line <= node.Range.End.Line)
    let openVariableIds (ty: NativeType) : Set<int> =
        let dispatch = collectFreeTypeParams ty |> List.filter (fun tp -> (operandOf tp).IsSome) |> List.map (fun tp -> tp.Id)
        Set.union (freeMeasureAndCarrierIds ty) (Set.ofList dispatch)
    let tainted =
        builder.Nodes
        |> Map.toSeq
        |> Seq.map snd
        |> Seq.filter (fun n -> match n.Kind with SemanticKind.Binding _ -> alreadyFailed n | _ -> false)
        |> Seq.map (fun n -> openVariableIds (applySubst n.Type))
        |> Set.unionMany
    let diagnostic (code: string) (message: string) (node: SemanticNode) : Diagnostic =
        { Severity = NativeDiagnosticSeverity.Error
          Code = code
          Message = message
          Range = node.Range
          RelatedNodes = []
          Reachability = ReachabilityContext.Unknown }
    let parents = parentIndex builder.Nodes
    // A variable is reported once, at the first binding in node order whose type leaves it open;
    // a later binding that inherits the same open variable (`let _ = v`) is that report's.
    let (_, diagnostics) =
        builder.Nodes
        |> Map.toList
        |> List.fold (fun (reportedIds: Set<int>, acc: Diagnostic list) (_, node) ->
            match node.Kind with
            | SemanticKind.Binding(name, _, _, _)
                when not (isFunctionBindingNode builder node)
                     && not (node.Metadata.ContainsKey "FidelityExtern.Library")
                     && not (alreadyFailed node) ->
                match applySubst node.Type with
                | NativeType.TForall _ -> (reportedIds, acc)
                | ty ->
                    match quantifiedByEnclosing builder parents node with
                    | None -> (reportedIds, acc)
                    | Some quantified ->
                        let excused (id: int) = Set.contains id quantified || Set.contains id tainted || Set.contains id reportedIds
                        let measures = freeMeasureVars ty |> List.filter (fun v -> not (excused v.Id))
                        let operands =
                            collectFreeTypeParams ty
                            |> List.filter (fun tp ->
                                not (excused tp.Id)
                                && (tp.Kind = TypeParamKind.Carrier || (operandOf tp).IsSome))
                        let here =
                            [ match measures with
                              | _ :: _ ->
                                  yield diagnostic DiagnosticCodes.CCS8047_UnresolvedMeasure
                                            $"The measure of '{name}' could not be resolved and this binding is not generalisable; annotate it" node
                              | [] -> ()
                              match operands with
                              | tp :: _ ->
                                  let op = operandOf tp |> Option.defaultValue "(unknown)"
                                  yield diagnostic DiagnosticCodes.CCS8001_OperandKindUndetermined
                                            $"The kind of the operands of '{op}' cannot be determined at this binding; annotate an operand" node
                              | [] -> () ]
                        let nowReported =
                            (measures |> List.map (fun v -> v.Id)) @ (operands |> List.map (fun tp -> tp.Id))
                            |> List.fold (fun s id -> Set.add id s) reportedIds
                        (nowReported, List.rev here @ acc)
            | _ -> (reportedIds, acc)) (Set.empty, [])
    List.rev diagnostics

//-------------------------------------------------------------------------
// Entry Point Detection
//-------------------------------------------------------------------------

/// Determine declaration roots from checked nodes.
/// Declaration roots are bindings that are either:
/// - Named "main" (implies DeclRoot.EntryPoint), or
/// - Have [<EntryPoint>] attribute (DeclRoot.EntryPoint), or
/// - Have [<HardwareModule>] attribute (DeclRoot.HardwareModule)
let private findDeclarationRoots (libraryOutput: bool) (libraryExports: Set<NodeId>) (allNodes: Map<NodeId, SemanticNode>) (topLevelNodes: SemanticNode list) : (NodeId * DeclRoot) list * Set<NodeId> =
    // Helper to get DeclRoot for a binding node
    let getBindingDeclRoot (node: SemanticNode option) =
        match node with
        | Some memberNode ->
            match memberNode.Kind with
            | SemanticKind.Binding(name, _, _, declRoot) ->
                match declRoot with
                | Some DeclRoot.LibraryExport -> None
                | Some root -> Some (memberNode.Id, root)
                | None when not libraryOutput && name = "main" -> Some (memberNode.Id, DeclRoot.EntryPoint)
                | None -> None
            | _ -> None
        | None -> None

    // Helper to look up a node by ID
    let tryGetNode (nodeId: NodeId) =
        Map.tryFind nodeId allNodes

    // Find declaration roots: individual root bindings within modules or at top level
    let selected =
        topLevelNodes
        |> List.map (fun node ->
            match node.Kind with
            | SemanticKind.ModuleDef (_, memberIds) ->
                let bindings = memberIds |> List.choose (tryGetNode >> getBindingDeclRoot)
                bindings, bindings |> List.map fst
            | _ ->
                match getBindingDeclRoot (Some node) with
                | Some root -> [root], [fst root]
                | None -> [], []
        )

    // Binding slots retain explicit concrete annotations. Export eligibility is
    // checked separately; one declaration may contribute both purposes.
    let roots =
        (selected |> List.collect fst) @ (libraryExports |> Set.toList |> List.map (fun id -> id, DeclRoot.LibraryExport))
        |> List.distinct
    // Record every selected root binding (including inferred generic main before
    // startup supplies its argument, and library exports) without widening roots
    // to their enclosing ModuleDef.
    let declarations = selected |> List.collect snd |> Set.ofList |> Set.union libraryExports
    roots, declarations

//-------------------------------------------------------------------------
// Graph Building Helpers
//-------------------------------------------------------------------------

/// Truncate SemanticKind to avoid huge output
let private truncateKind (s: string) =
    if s.Length > 200 then s.[..197] + "..."
    else s

/// Helper to emit a phase if enabled
let private emitPhaseIfEnabled (phase: PhaseTypes.PhaseId) (graph: SemanticGraph) (diagnostics: Diagnostic list) : unit =
    if not (PhaseConfig.shouldEmitPhase phase.Number) then ()
    else
        let (reachable, _unreachable) =
            if phase.Number >= 4 then getReachabilityStats graph
            else (Map.count graph.Nodes, 0)
        let view = PhaseEmitter.selectGraphView (PhaseConfig.getConfig()).GraphMode graph
        
        let nodeOutputs =
            view.Nodes
            |> Map.toList
            |> List.map (fun (id, node) ->
                let kindStr = node.Kind |> sprintf "%A" |> truncateKind
                let typeStr = node.Type |> sprintf "%A"
                let parentId = node.Parent |> Option.map NodeId.value
                let emissionStr =
                    match node.EmissionStrategy with
                    | EmissionStrategy.Inline -> None  // Default, don't clutter output
                    | EmissionStrategy.SeparateFunction n -> Some (sprintf "SeparateFunction(%d)" n)
                    | EmissionStrategy.MainPrologue -> Some "MainPrologue"
                // Extract elaboration info from metadata (unified scheme)
                // Check new keys first, fall back to legacy Baker keys for transition
                let elaborationKind =
                    match Map.tryFind ElaborationMetadata.Kind node.Metadata with
                    | Some (MetadataValue.String kind) -> Some kind
                    | _ ->
                        // Legacy Baker key fallback
                        match Map.tryFind "BakerExpanded" node.Metadata with
                        | Some (MetadataValue.Bool true) -> Some "Baker"
                        | _ -> None
                let elaborationFor =
                    match Map.tryFind ElaborationMetadata.For node.Metadata with
                    | Some (MetadataValue.String forConstruct) -> Some forConstruct
                    | _ ->
                        // Legacy Baker key fallback
                        match Map.tryFind "ExpandedFrom" node.Metadata with
                        | Some (MetadataValue.String name) -> Some name
                        | _ -> None
                let elaborationId =
                    match Map.tryFind ElaborationMetadata.Id node.Metadata with
                    | Some (MetadataValue.Int id) -> Some id
                    | _ ->
                        // Legacy Baker key fallback
                        match Map.tryFind "ExpansionId" node.Metadata with
                        | Some (MetadataValue.Int id) -> Some id
                        | _ -> None
                { PhaseTypes.PhaseNodeOutput.Id = NodeId.value id
                  PhaseTypes.PhaseNodeOutput.Kind = kindStr
                  PhaseTypes.PhaseNodeOutput.Type = typeStr
                  PhaseTypes.PhaseNodeOutput.IsReachable = node.IsReachable
                  PhaseTypes.PhaseNodeOutput.Children = node.Children |> List.map NodeId.value
                  PhaseTypes.PhaseNodeOutput.Parent = parentId
                  PhaseTypes.PhaseNodeOutput.Range = Some (sprintf "%s:%d:%d" node.Range.File node.Range.Start.Line node.Range.Start.Column)
                  PhaseTypes.PhaseNodeOutput.SRTPResolution = node.SRTPResolution |> Option.map (sprintf "%A")
                  PhaseTypes.PhaseNodeOutput.Body = None
                  PhaseTypes.PhaseNodeOutput.EmissionStrategy = emissionStr
                  // The analysed range, once RangeAnalysis has run (CS-10)
                  PhaseTypes.PhaseNodeOutput.ValueRange = node.ValueRange |> Option.map ValueRange.render
                  // Elaboration fields (unified - source-based nodes have None)
                  PhaseTypes.PhaseNodeOutput.ElaborationKind = elaborationKind
                  PhaseTypes.PhaseNodeOutput.ElaborationFor = elaborationFor
                  PhaseTypes.PhaseNodeOutput.ElaborationId = elaborationId
                  PhaseTypes.PhaseNodeOutput.Specialization = PhaseEmitter.specializationSnapshot node })
        
        let summary =
            if phase.Number >= 4 then
                PhaseTypes.createSummaryWithReachability phase (Map.count graph.Nodes) reachable (List.length graph.DeclarationRoots) 0L
            else
                PhaseTypes.createSummary phase (Map.count graph.Nodes) (List.length graph.DeclarationRoots) 0L
        
        let diagStrings = diagnostics |> List.map (fun d -> d.Message)
        let errorCount = diagnostics |> List.filter (fun d -> d.Severity = NativeDiagnosticSeverity.Error) |> List.length
        let summaryWithDiags = summary |> PhaseTypes.withDiagnostics (List.length diagnostics) errorCount
        
        let output : PhaseTypes.PhaseOutput = {
            Summary = summaryWithDiags
            View = view.Metadata
            Nodes = nodeOutputs
            EntryPoints = graph.DeclarationRoots |> List.map (fun (id, _) -> NodeId.value id)
            Diagnostics = diagStrings
            Edges =
                view.Edges |> List.map (fun e ->
                    { PhaseTypes.PhaseEdgeOutput.Sources = e.Sources |> List.map NodeId.value
                      Target = NodeId.value e.Target
                      Class = sprintf "%A" e.Class
                      Role = sprintf "%A" e.Role
                      Ordinal = e.Ordinal })
        }
        
        PhaseEmitter.emitPhase output

/// Record on every Application node whose function is a use of a generalised binding the instance
/// of the scheme at that use, as the node's own annotation (design b.4 step 4): hover shows the
/// instance while the binding keeps its scheme. Read from the resolved node map, before
/// monomorphisation repoints the use sites.
let private annotateInstantiations (nodes: Map<NodeId, SemanticNode>) : Map<NodeId, SemanticNode> =
    nodes
    |> Map.map (fun _ node ->
        match node.Kind with
        | SemanticKind.Application(fn, _) ->
            match Map.tryFind fn nodes with
            | Some { Kind = SemanticKind.VarRef(_, Some def); Type = instance } ->
                match Map.tryFind def nodes with
                | Some { Type = NativeType.TForall _ } ->
                    { node with Metadata = Map.add SchemeMetadata.Instantiation (MetadataValue.Type instance) node.Metadata }
                | _ -> node
            | _ -> node
        | _ -> node)

//-------------------------------------------------------------------------
// The saturation residual (sequence CS-8; design 0.4, b.4, (h) 13; I2)
//-------------------------------------------------------------------------

/// The one place types leave the stores is `buildResult`, where every node's type is resolved
/// through the substitution, the measure store and the carrier store (`applySubst`). This is the
/// assertion at that boundary: a node whose resolved type still mentions a measure or carrier
/// variable that no enclosing scheme quantifies is CCS8047, at the node, naming the binding that
/// encloses it, once per binding. Nothing is defaulted to `1`, and the node map that leaves the
/// boundary is the immutable input to monomorphisation and every nanopass (I2). The binding-level
/// residual check above reports a value binding's own type; this one reaches the nodes under a
/// binding whose own type is closed, the `0.0<_> + 1.0<_>` inside a result that is not measured.
/// A binding already reported, by that check or by a failed unification at its range, is not
/// reported again; a function binding's own variables are its subtree's to use (the checker's
/// generalisation gap, as the binding-level check draws it); a node under an `inline` function
/// is quantified by expansion.
let private saturationResidual (builder: NodeBuilder) (resolved: Map<NodeId, SemanticNode>) (reported: Diagnostic list) : Diagnostic list =
    let failedAt (node: SemanticNode) =
        reported
        |> List.exists (fun d ->
            d.Severity = NativeDiagnosticSeverity.Error
            && d.Range.File = node.Range.File
            && d.Range.Start.Line >= node.Range.Start.Line
            && d.Range.Start.Line <= node.Range.End.Line)
    let parents = parentIndex resolved
    let rec enclosingBinding (node: SemanticNode) : SemanticNode option =
        match node.Kind with
        | SemanticKind.Binding _ -> Some node
        | _ ->
            match Map.tryFind node.Id parents |> Option.bind (fun i -> Map.tryFind i resolved) with
            | Some parent -> enclosingBinding parent
            | None -> None
    // The open variables of every binding that already failed are that failure's, not a second one.
    let tainted =
        resolved
        |> Map.toSeq
        |> Seq.map snd
        |> Seq.filter (fun n -> match n.Kind with SemanticKind.Binding _ -> failedAt n | _ -> false)
        |> Seq.map (fun n -> freeMeasureAndCarrierIds n.Type)
        |> Set.unionMany
    let (_, diagnostics) =
        resolved
        |> Map.toList
        |> List.map snd
        |> List.fold (fun (reportedBindings: Set<NodeId>, acc: Diagnostic list) node ->
            let isFunction = (match node.Kind with SemanticKind.Binding _ -> isFunctionBindingNode builder node | _ -> false)
            let residual =
                if isFunction then Set.empty
                else
                    match freeMeasureAndCarrierIds node.Type with
                    | open' when Set.isEmpty open' -> Set.empty
                    | open' ->
                        match quantifiedByEnclosing builder parents node with
                        | None -> Set.empty
                        | Some quantified -> Set.difference (Set.difference open' quantified) tainted
            if Set.isEmpty residual then (reportedBindings, acc)
            else
                match enclosingBinding node with
                | Some binding when not (Set.contains binding.Id reportedBindings) && not (failedAt binding) ->
                    let name = (match binding.Kind with SemanticKind.Binding(n, _, _, _) -> n | _ -> "(binding)")
                    let diagnostic =
                        { Severity = NativeDiagnosticSeverity.Error
                          Code = DiagnosticCodes.CCS8047_UnresolvedMeasure
                          Message = $"The measure of a value in '{name}' could not be resolved at saturation and no enclosing scheme quantifies it; annotate it"
                          Range = node.Range
                          RelatedNodes = [ binding.Id ]
                          Reachability = ReachabilityContext.Unknown }
                    (Set.add binding.Id reportedBindings, diagnostic :: acc)
                | _ -> (reportedBindings, acc)) (Set.empty, [])
    List.rev diagnostics

//-------------------------------------------------------------------------
// Quotations have no run-time value (D9)
//-------------------------------------------------------------------------

/// A quotation is compile-time data: the compiler reads it (a platform description, a binding
/// descriptor, a predicate) and executed code cannot hold, pass or evaluate it. Every quotation
/// reachable from the entry point is CCS8066: a module-level one at each reachable reference to
/// the binding that holds it, a local or expression-position one at the quotation itself. Read
/// from the saturated graph, after reachability, so that a declaration nothing executes is never
/// reported.
let private quotationDiagnostics (graph: SemanticGraph) : Diagnostic list =
    let nodes = graph.Nodes
    let parents = parentIndex nodes
    /// The binding a quotation is the value of, through an annotation, when it is module-level.
    let moduleLevelOwner (quote: SemanticNode) : NodeId option =
        let rec up (id: NodeId) =
            match Map.tryFind id parents |> Option.bind (fun p -> Map.tryFind p nodes) with
            | Some ({ Kind = SemanticKind.TypeAnnotation _ } : SemanticNode as p) -> up p.Id
            | Some ({ Kind = SemanticKind.Binding _ } : SemanticNode as b) ->
                match Map.tryFind b.Id parents |> Option.bind (fun p -> Map.tryFind p nodes) with
                | Some ({ Kind = SemanticKind.ModuleDef _ } : SemanticNode) -> Some b.Id
                | _ -> None
            | _ -> None
        up quote.Id
    let diagnostic (node: SemanticNode) : Diagnostic =
        { Severity = NativeDiagnosticSeverity.Error
          Code = DiagnosticCodes.CCS8066_QuotationHasNoRuntimeValue
          Message = "A quotation has no run-time value: it is read by the compiler at compile time and cannot be referenced from executed code"
          Range = node.Range
          RelatedNodes = [ node.Id ]
          Reachability = ReachabilityContext.Reachable }
    let reachableQuotes =
        nodes |> Map.toList |> List.map snd |> List.filter (fun n -> n.IsReachable && (match n.Kind with SemanticKind.Quote _ -> true | _ -> false))
    let owned, standing = reachableQuotes |> List.partition (fun q -> (moduleLevelOwner q).IsSome)
    let ownedBindings = owned |> List.choose moduleLevelOwner |> Set.ofList
    /// A reference made from inside another quotation is compile-time structure (a descriptor
    /// citing a descriptor), not executed code.
    let rec insideQuotation (id: NodeId) =
        match Map.tryFind id parents |> Option.bind (fun p -> Map.tryFind p nodes) with
        | Some ({ Kind = SemanticKind.Quote _ } : SemanticNode) -> true
        | Some p -> insideQuotation p.Id
        | None -> false
    let atReferences =
        nodes
        |> Map.toList
        |> List.choose (fun (_, n) ->
            match n.Kind with
            | SemanticKind.VarRef (_, Some bindingId) when n.IsReachable && Set.contains bindingId ownedBindings && not (insideQuotation n.Id) -> Some (diagnostic n)
            | _ -> None)
    atReferences @ (standing |> List.map diagnostic)

//-------------------------------------------------------------------------
// `+` on strings is concat (design c.3, D5; sequence CS-9)
//-------------------------------------------------------------------------

/// `+` is one intrinsic whose typing dispatches on the kind of its operands: the operand variable
/// binds to a numeric type or to string in the unifier (`fireOperandDispatch`), and the unifier
/// has no node to rewrite. This is the one place the dispatch reaches the graph: at the store
/// boundary, over the resolved node map after monomorphisation (so a generalised `x + y` used at
/// strings is rewritten in its string clone), every application of `op_Addition` whose resolved
/// type is string has its function node carry the `String.concat2` intrinsic that Alex witnesses
/// atomically. Composer transcribes; it never decides which `+` this is. A `+` whose type is still
/// a variable here is the CCS8001 the binding-level check reports, never rewritten.
let private dispatchStringAddition (nodes: Map<NodeId, SemanticNode>) : Map<NodeId, SemanticNode> =
    let concat2 =
        { Module = IntrinsicModule.String; Operation = "concat2"; Category = IntrinsicCategory.StringOp; FullName = "String.concat2" }
    let isAddition (fn: NodeId) =
        match Map.tryFind fn nodes with
        | Some { Kind = SemanticKind.Intrinsic info } -> info.Module = IntrinsicModule.Operators && info.Operation = "op_Addition"
        | _ -> false
    let stringAdditions =
        nodes
        |> Map.toSeq
        |> Seq.choose (fun (_, node) ->
            match node.Kind with
            | SemanticKind.Application (fn, _) when isStringType node.Type && isAddition fn -> Some fn
            | _ -> None)
        |> Set.ofSeq
    if Set.isEmpty stringAdditions then nodes
    else
        nodes
        |> Map.map (fun id node ->
            if Set.contains id stringAdditions then { node with Kind = SemanticKind.Intrinsic concat2 } else node)

/// A source-reference check before monomorphisation or pruning. Project ownership
/// comes from .fidproj; dependency exports and library APIs are not unused locals.
let private unusedBindingDiagnostics (ownedSources: Set<string>) (graph: SemanticGraph) (diagnostics: Diagnostic list) =
    let rec functionType = function
        | NativeType.TFun _ -> true
        | NativeType.TForall(_, body) -> functionType body
        | _ -> false
    let hasEntry = graph.Nodes.Values |> Seq.exists (fun node ->
        match node.Kind with
        | SemanticKind.Binding(name, _, _, root) -> name = "main" || root.IsSome
        | _ -> false)
    if Set.isEmpty ownedSources || not hasEntry then []
    else
        let within (outer: SourceRange) (inner: SourceRange) =
            outer.File = inner.File
            && (outer.Start.Line, outer.Start.Column) <= (inner.Start.Line, inner.Start.Column)
            && (inner.End.Line, inner.End.Column) <= (outer.End.Line, outer.End.Column)
        let qualified = buildQualifiedBindingIndex graph
        let references =
            graph.Nodes.Values
            |> Seq.choose (fun node ->
                let target =
                    match node.Kind with
                    | SemanticKind.VarRef(_, Some target) -> Some target
                    | _ -> getStringLiteralBindingRef node qualified
                target |> Option.map (fun target -> target, node.Range))
            |> Seq.groupBy fst
            |> Seq.map (fun (target, uses) -> target, uses |> Seq.map snd |> Seq.toList)
            |> Map.ofSeq
        graph.Nodes.Values |> Seq.choose (fun node ->
            match node.Kind, Map.tryFind "SourceBinding.NameRange" node.Metadata, Map.tryFind "SourceBinding.FullRange" node.Metadata with
            | SemanticKind.Binding(name, false, _, None), Some (MetadataValue.SourceRange nameRange), Some (MetadataValue.SourceRange fullRange)
                when name <> "main" && not (name.StartsWith("_", System.StringComparison.Ordinal))
                     && Set.contains nameRange.File ownedSources
                     && (functionType node.Type || Map.tryFind "SourceBinding.Local" node.Metadata = Some (MetadataValue.Bool true))
                     && not (Map.containsKey "FidelityExtern.Library" node.Metadata) ->
                let used = Map.tryFind node.Id references |> Option.defaultValue [] |> List.exists (fun useRange -> not (within fullRange useRange))
                let failed = diagnostics |> List.exists (fun diagnostic -> diagnostic.Severity = NativeDiagnosticSeverity.Error && within fullRange diagnostic.Range)
                if used || failed then None
                else Some {
                    Severity = NativeDiagnosticSeverity.Warning
                    Code = DiagnosticCodes.CCS8500_UnusedBinding
                    Message =
                        if functionType node.Type then sprintf "The function '%s' is not referenced in this executable project." name
                        else sprintf "The local value '%s' is not referenced." name
                    Range = nameRange
                    RelatedNodes = [node.Id]
                    Reachability = ReachabilityContext.Unknown
                }
            | _ -> None)
        // Inline expansion can revisit the same source let. Its original
        // identifier receives one diagnostic, regardless of expansion count.
        |> Seq.distinctBy (fun diagnostic -> diagnostic.Range)
        |> Seq.toList

[<RequireQualifiedAccess>]
type CheckPhase =
    | ProgramStorage
    | MemoryAndBoundarySettlement
    | FinalGraphReadiness
    | ObligationPublication
    | CheckedWitnessPreparation

/// Only a stage's own Result distinguishes Accepted from Refused.
[<RequireQualifiedAccess>]
type CheckPhaseOutcome =
    | Completed
    | Accepted
    | Refused

/// Host diagnostics for one check. An interrupted stage has no completion.
[<RequireQualifiedAccess>]
type CheckPhaseEvent =
    | PhaseStarted of CheckPhase
    | PhaseCompleted of CheckPhase * CheckPhaseOutcome

module Observation = Clef.Compiler.ObservationPort
module RangeScopes = Clef.Compiler.PSGSaturation.SemanticGraph.Segmentation

type internal RangeCheck =
    { Prior: RangeScopes.AcceptedRangeScope option
      Record: RangeScopes.AcceptedRangeScope option -> unit }

/// Build a CheckResult from builder state and diagnostics
/// platformContext: Optional platform context for freestanding builds (enables entry point elaboration)
let private buildResult (phaseSink: (CheckPhaseEvent -> unit) option) (observations: Observation.ObservationPort option) (rangeCheck: RangeCheck option) (builder: NodeBuilder) (topLevelNodes: SemanticNode list) (modulePaths: Map<ModulePath, NodeId list>) (diagnostics: Diagnostic list) (platformContext: PlatformContext option) (ownedSources: Set<string>) (libraryOutput: bool) (libraryExports: Set<NodeId>) : CheckResult =
    // The driver reports what it settled. It keeps no clock, reads no host
    // variable and writes to no console: every observation goes through the
    // optional port the Zone B host adapter supplied (`ProjectChecker.containObservationPort`
    // owns exception containment at the host edge; clef #204). When `observations`
    // is `None`, payload counters are not evaluated.
    let reportLazy build = Observation.emitOptional observations build
    let report observation = reportLazy (fun () -> observation)
    let phaseName = function
        | CheckPhase.ProgramStorage -> "program-storage"
        | CheckPhase.MemoryAndBoundarySettlement -> "memory-and-boundary-settlement"
        | CheckPhase.FinalGraphReadiness -> "final-graph-readiness"
        | CheckPhase.ObligationPublication -> "obligation-publication"
        | CheckPhase.CheckedWitnessPreparation -> "checked-witness-preparation"
    let tracePhase name = reportLazy (fun () -> Observation.CompilerObservation.Pass name)
    let startPhase phase =
        match phaseSink with
        | Some emit -> emit (CheckPhaseEvent.PhaseStarted phase)
        | None -> ()
        reportLazy (fun () -> Observation.CompilerObservation.Phase (phaseName phase))
    let completePhase phase outcome =
        match phaseSink with
        | Some emit -> emit (CheckPhaseEvent.PhaseCompleted (phase, outcome))
        | None -> ()
        reportLazy (fun () -> Observation.CompilerObservation.Pass (phaseName phase))
    let reportProjection owner computeRows =
        reportLazy (fun () -> Observation.CompilerObservation.ProjectionComputed (owner, computeRows ()))
    let outcomeOf = function
        | Result.Ok _ -> CheckPhaseOutcome.Accepted
        | Result.Error _ -> CheckPhaseOutcome.Refused
    tracePhase "source-input"
    let declRoots, retainedDeclarations =
        findDeclarationRoots libraryOutput libraryExports builder.Nodes topLevelNodes

    // CRITICAL: Apply type substitutions to resolve type variables after constraint solving.
    // During type checking, nodes are created with fresh type variables that get unified
    // with concrete types. The substitutions are stored in UnionFind but not automatically
    // applied to node types. Resolve them throughout node metadata as well, without choosing
    // representations or retiring type structure consumed by later stages.
    let resolvedNodes =
        builder.Nodes
        |> Map.map (fun _id node -> SemanticGraph.mapNodeTypes applySubst node)
        // An application of a generalised binding records its instance (design b.4 step 4).
        |> annotateInstantiations
        |> Clef.Compiler.Baker.Ingredients.Obligations.annotateSourceClaims
    // The saturation residual (CS-8): asserted here, where types have left the stores and before
    // the map is copied per instantiation; from here the node map is immutable (I2).
    let residual = saturationResidual builder resolvedNodes diagnostics
    let sourceNodes = resolvedNodes
    // Applied specialization has historical source/clone correspondence before
    // ordinary saturation starts; seed those derivations in initial F.
    let specialization =
        Monomorphization.runWithEvidencePreserving retainedDeclarations resolvedNodes
    let resolvedNodes =
        specialization.Nodes
        // `+` resolved at the string kind carries the concat intrinsic (design c.3, D5).
        |> dispatchStringAddition

    let graph = {
        Nodes = resolvedNodes
        DeclarationRoots = declRoots
        Modules = modulePaths
        // Types extracted lazily from witnessed TypeDef nodes (codata pattern)
        Types = SemanticGraph.mkTypesIndex resolvedNodes
        // Platform context - set by project checker for freestanding builds
        // This must be set BEFORE entry point elaboration runs in the nanopass pipeline
        Platform = platformContext
        // Module classifications computed lazily from EmissionStrategy
        ModuleClassifications = SemanticGraph.mkModuleClassifications resolvedNodes
        // Per-field record ranges: written by RangeAnalysis at saturation (CS-10)
        FieldRanges = lazy Map.empty
        ElementRanges = lazy Map.empty
        Layouts = lazy Map.empty
        StaticStringPool = None
        LiteralStorage = Map.empty
        Escaping = lazy Map.empty
        Codata = lazy Codata.empty
        Edges = specialization.Derivations
        WitnessProvenance = None
        SequenceRangeProvenance = None
        RangeContextFacts = None
    }

    // Compute source diagnostics before generated activation changes ownership.
    let unusedBindings = unusedBindingDiagnostics ownedSources { graph with Nodes = sourceNodes } (diagnostics @ residual)
    let boundaryTypeDiagnostics = Clef.Compiler.PSGSaturation.SemanticGraph.BoundaryValues.typeDiagnostics graph

    // Artifact 01 is PSG₀ after reachability, emitted below. Writing a second
    // pre-reachability graph to the same path formats every library node and
    // immediately discards that output, even when pruned artifacts are selected.

    // Declared closed adapters become ordinary module entries before either
    // pruning or Baker can discard their source template or factory body.
    let graph, closedCallbackDiagnostics = Clef.Compiler.Nanopass.ClosedCallbacks.expand graph

    // Preserve ordered eager effects before the first reachability cut. The
    // generated startup is distinct from the callable source entry; module
    // membership remains a declaration relation, not an execution parent.
    // Raw diagnostics also include unreachable declaration bodies; their
    // effective severity is settled only after this execution structure makes
    // reachability truthful. Source errors do not erase the partial graph, and
    // the later source-admission gate still prevents native realization.
    let graph, programInitializationDiagnostics =
        let roots = topLevelNodes |> List.map _.Id
        if libraryOutput then graph, []
        elif ownedSources.IsEmpty then Clef.Compiler.Nanopass.ProgramInitialization.normalize roots graph
        else Clef.Compiler.Nanopass.ProgramInitialization.normalizeOwned ownedSources roots graph

    // Phase 4: Reachability analysis
    let markedGraph, markedScope =
        if PhaseConfig.useSoftDeleteReachability() then markUnreachableWithScope graph
        else pruneUnreachableWithScope graph

    // Extern bodies are declarations rather than executable initializers, and
    // closed callback factories have already been replaced by proved entries.
    let boundaryValueDiagnostics = Clef.Compiler.PSGSaturation.SemanticGraph.BoundaryValues.diagnostics markedGraph

    // Settle constant exclusions before a branch can earn a literal obligation.
    let reachableGraph, reached = Clef.Compiler.Nanopass.DeadBodies.normalizeReachedWith RecipeSerialization.emitDeadBodyRecipes (markedGraph, markedScope)
    let reachableGraph = NodeProofs.create reachableGraph reached
    let reachableGraph = Clef.Compiler.Nanopass.ProgramInitializationOrder.birth reachableGraph
    emitPhaseIfEnabled PhaseTypes.PhaseId.Reachability reachableGraph diagnostics

    //=========================================================================
    // Four-Pass Elaboration Pipeline (January 2026)
    // See: docs/PSG_Elaboration_Fold_Architecture.md
    //
    // PSG₀ (reachableGraph) → Pass 1 → Intrinsic Recipes → Pass 2 → PSG₁
    //                       → Pass 3 → Saturation Recipes → Pass 4 → PSG₂
    //=========================================================================

    // Pass 1: Intrinsic Fan-Out - Create intrinsic elaboration recipes
    let intrinsicRecipes = IntrinsicElaboration.fanOutReached reached reachableGraph
    RecipeSerialization.emitIntrinsicRecipes intrinsicRecipes  // Artifact 02
    RecipeSerialization.emitIntrinsicDiagnostics intrinsicRecipes.Diagnostics  // Artifact 02a

    // Pass 2: Intrinsic Fold-In - Build PSG₁ with intrinsic elaborations
    let psg1, bakerSites = IntrinsicElaboration.foldInReached reached intrinsicRecipes reachableGraph
    if PhaseConfig.shouldEmit() then
        emitPhaseIfEnabled PhaseTypes.PhaseId.BakerModuleInit psg1 diagnostics  // Artifact 03

    // The true hosted/freestanding startup was already constructed before
    // reachability. A second wrapper would duplicate initialization ownership.
    let psg1WithDeclRoots = psg1

    // Pass 3: Saturation Fan-Out - Create Baker decomposition recipes
    let saturationRecipes = BakerSaturation.fanOutScopes bakerSites psg1WithDeclRoots
    RecipeSerialization.emitSaturationRecipes saturationRecipes  // Artifact 04
    RecipeSerialization.emitSaturationDiagnostics saturationRecipes.Diagnostics  // Artifact 04a

    // Pass 4: Saturation Fold-In - Build PSG₂ with decomposed structures
    let foldedGraph = BakerSaturation.foldIn saturationRecipes psg1WithDeclRoots

    // Pass 4.5: Recompute Reachability After Fold-In
    // Baker fold-in replaces Application nodes with decomposed sub-trees.
    // Original intrinsic function nodes (e.g., String.concat2 intrinsic) may become
    // orphaned - they have parent pointers but are not in any children lists.
    // Recompute reachability to mark these orphans as unreachable.
    let finalGraph =
        if PhaseConfig.useSoftDeleteReachability() then
            markUnreachable foldedGraph
        else
            pruneUnreachable foldedGraph

    // Reified function values retain their actual parameter boundaries. Stage
    // proven overapplications through the same recipe/fold-in machinery before
    // range and placement inspect the calls and their returned function values.
    let finalGraph = Clef.Compiler.Nanopass.CallableApplications.normalize finalGraph
    // Synthetic parameter groups are one source invocation, not independent
    // retained closures. Normalize their execution ownership before capture,
    // demand, range and placement consume that boundary.
    let finalGraph, sourceCurry = Curry.normalize finalGraph
    // Ordinary local snapshots read at a source-proved first demand. The
    // complete family rewrite precedes capture conversion and range analysis.
    let finalGraph = Clef.Compiler.Nanopass.BindingDemand.normalize finalGraph
    // A scoped region without a source release receives a constructed release
    // on every exit path of its owning scope before capture and range settlement.
    let finalGraph = Clef.Compiler.Nanopass.RegionReleaseConstruction.normalize finalGraph
    // Known non-escaping named functions carry admitted immutable captures as
    // explicit parameters. Mutable capture storage remains a separate contract.
    let finalGraph = Clef.Compiler.Nanopass.ClosureElaboration.normalize finalGraph
    let finalGraph = Clef.Compiler.Nanopass.ClosureEnvironmentElaboration.normalize finalGraph
    let finalGraph = Clef.Compiler.Nanopass.CallableDispatchElaboration.normalize finalGraph
    // Explicit lazy values own their source guard/store/publication algorithm.
    // Normalize before ranges inspect the thunk result and guarded cache reads.
    let finalGraph = Clef.Compiler.Nanopass.LazyElaboration.normalize finalGraph

    // Source and recipe-produced suspension sites retain their exact delimiter
    // after the preceding identity rewrites. Ownership is not segmentation,
    // branch feasibility, state numbering or a settled frame representation.
    let finalGraph = Clef.Compiler.Nanopass.SequenceConsumption.normalize finalGraph
    let finalGraph, sequenceOwnershipDiagnostics = Clef.Compiler.Nanopass.SequenceOwnership.normalize finalGraph
    let finalGraph = Clef.Compiler.Nanopass.SequenceDelegation.normalize finalGraph
    let finalGraph, delegatedOwnershipDiagnostics = Clef.Compiler.Nanopass.SequenceOwnership.normalize finalGraph
    // An admitted current read depends jointly on the successful pull and all
    // possible owner payloads. Range saturation consumes these source relations.
    let finalGraph = Clef.Compiler.Nanopass.SequenceElements.normalize finalGraph
    // Iterator invocation effects remain linked to their exact possible source
    // bodies. The effect/range fixed points consume these dependencies jointly.
    let finalGraph = Clef.Compiler.Nanopass.SequenceEffects.normalize finalGraph
    // Recurrence admission consumes current local demand/order evidence. These
    // relations precede numeric analysis; they do not establish final segments,
    // dominance or continuation frames. Later structural rewrites refresh them.
    let finalGraph = Clef.Compiler.Nanopass.SequenceEvaluation.normalize finalGraph
    let finalGraph = Clef.Compiler.Nanopass.EagerDemand.normalize finalGraph

    //=========================================================================
    // Pass 5: Obligation Elaboration -- the declared platform, cross-compiled
    // into this graph, cross-applied with the saturated program. The Baker
    // obligation recipes add obligations to V and F here (C-01 14.5), and they
    // are discharged from F at design time (06a/06b). The storage, view and
    // sentinel proofs of a literal are node-level and were created at the
    // first marking (NodeProofs); this pass adds the residence of each literal
    // the pool places. Runs after final reachability: the layout obligation
    // ranges over the complete reachable literal set. Obligation nodes are off
    // the emission spine; the witness never sees them (PHG paper 2.4).
    //=========================================================================
    let finalGraph = Clef.Compiler.Nanopass.OrdinaryDemand.normalize finalGraph
    let finalGraph = ObligationElaboration.foldIn (ObligationElaboration.elaborate finalGraph) finalGraph

    //=========================================================================
    // The declared platform fills the context (plan D8, L-13): the graph is
    // complete, the description compiled into it is read once, and its width
    // dimensions and representations become the context Composer reads. Every
    // reachable sealed site is then checked against that declaration (CCS8203,
    // CCS8204). This is the one place the context's Dimensions are written.
    //=========================================================================
    let platformContext = PlatformDeclaration.fill platformContext finalGraph
    let finalGraph = { finalGraph with Platform = platformContext }
    let finalGraph, kernelIngressDiagnostics = Clef.Compiler.Nanopass.KernelDeclarations.normalize finalGraph
    let finalGraph = Clef.Compiler.Nanopass.StringComparisons.normalize finalGraph
    let finalGraph = Clef.Compiler.Nanopass.StringBorrows.normalize finalGraph
    let finalGraph = Clef.Compiler.Nanopass.MemoryAccessElaboration.normalize finalGraph
    let finalGraph = Clef.Compiler.Nanopass.SequenceEvaluation.normalize finalGraph
    let finalGraph = Clef.Compiler.Nanopass.EagerDemand.normalize finalGraph
    let finalGraph = Clef.Compiler.Nanopass.OrdinaryDemand.normalize finalGraph

    //=========================================================================
    // The range pass (CS-10, Dimensional_Range_Design.md §1): every reachable
    // integer carries its analysed range as a coeffect beside its type, every
    // record type its per-field ranges, and an unobservable range is CCS8011.
    // Runs on every substrate over the complete graph, after the declared
    // platform has filled the context (its representations are the widening
    // thresholds) and before the declaration is checked.
    //=========================================================================
    let checkedRangeScope =
        rangeCheck |> Option.bind (fun _ ->
            if libraryOutput then None else RangeScopes.tryCheckedRangeScope finalGraph)
    let rangePoint =
        match checkedRangeScope, rangeCheck |> Option.bind _.Prior with
        | Some (current, incidence), Some prior ->
            match RangeScopes.tryRangeNarrowingPoint prior current incidence finalGraph with
            | Ok point -> point
            | Result.Error RangeScopes.RangeScopeRefusal.MissingForwardReference ->
                tracePhase "range-scope-missing-forward-reference"
                None
        | _ -> None
    let finalGraph, rangeDiagnostics =
        match rangePoint with
        | Some prior ->
            let settled, reused = RangeAnalysis.runWithNarrowingPoint prior platformContext finalGraph
            if reused then tracePhase "range-narrowing-point-reused"
            settled
        | None -> RangeAnalysis.run platformContext finalGraph
    tracePhase "ranges"
    let formatted = BakerSaturation.formatIntegers finalGraph
    let finalGraph, rangeDiagnostics, literalProofDiagnostics =
        if obj.ReferenceEquals(finalGraph, formatted) then finalGraph, rangeDiagnostics, []
        else
            let newNodes = formatted.Nodes.Keys |> Seq.filter (fun id -> not (finalGraph.Nodes.ContainsKey id)) |> Seq.toList
            let formatted = Clef.Compiler.PSGSaturation.SemanticGraph.Reachability.markUnreachable formatted
            let formatted, proofDiagnostics =
                match NodeProofs.tryExtend formatted newNodes with
                | Result.Ok current -> current, []
                | Result.Error failure ->
                    formatted, Clef.Compiler.PSGSaturation.SemanticGraph.WitnessEmission.diagnostics formatted [failure]
            let formatted = Clef.Compiler.Nanopass.SequenceEvaluation.normalize formatted
            let formatted = Clef.Compiler.Nanopass.EagerDemand.normalize formatted
            let formatted = Clef.Compiler.Nanopass.OrdinaryDemand.normalize formatted
            let formatted = Clef.Compiler.Nanopass.StringBorrows.normalize formatted
            let checkedGraph, diagnostics = RangeAnalysis.run platformContext formatted
            checkedGraph, diagnostics, proofDiagnostics
    let byteGraph, stringByteDiagnostics = Clef.Compiler.Nanopass.StringByteStorage.normalize finalGraph
    // New copy loops and their read/write dependencies participate in the same
    // range fixed point. Replace preliminary diagnostics and invalidated tables;
    // resident byte-read evidence supplies the exact input enclosure.
    let finalGraph, rangeDiagnostics =
        if obj.ReferenceEquals(finalGraph, byteGraph) then finalGraph, rangeDiagnostics
        else
            let byteGraph = Clef.Compiler.Nanopass.SequenceEvaluation.normalize byteGraph
            let byteGraph = Clef.Compiler.Nanopass.EagerDemand.normalize byteGraph
            let byteGraph = Clef.Compiler.Nanopass.OrdinaryDemand.normalize byteGraph
            RangeAnalysis.run platformContext byteGraph

    let arrayGraph = Clef.Compiler.Nanopass.ArrayConstruction.normalize finalGraph
    let finalGraph, rangeDiagnostics =
        if obj.ReferenceEquals(finalGraph,arrayGraph) && obj.ReferenceEquals(finalGraph,byteGraph) then finalGraph,rangeDiagnostics
        else
            let arrayGraph = Clef.Compiler.Nanopass.MemoryAccessElaboration.normalize arrayGraph
            let arrayGraph = Clef.Compiler.Nanopass.SequenceEvaluation.normalize arrayGraph
            let arrayGraph = Clef.Compiler.Nanopass.EagerDemand.normalize arrayGraph
            let arrayGraph = Clef.Compiler.Nanopass.OrdinaryDemand.normalize arrayGraph
            // Snapshot/copy formation supplies new source descriptor identities.
            // Renew the existing borrow owner before ranges consume those rows;
            // the late boundary owner still requires exact current evidence.
            let arrayGraph = Clef.Compiler.Nanopass.StringBorrows.normalize arrayGraph
            RangeAnalysis.run platformContext arrayGraph

    //=========================================================================
    // Placement (CS-11 slice 0, Dimensional_Range_Design.md ruling 2): every
    // reachable record, union, tuple, option and Result type takes its settled
    // layout from its fields' selections and the declared Pointer width, and
    // the graph carries it (Layouts). Composer reads it and computes no size.
    //=========================================================================
    let finalGraph = Placement.settle platformContext finalGraph
    let finalGraph, staticLayoutDiagnostics = Clef.Compiler.PSGSaturation.SemanticGraph.StaticStringLayout.settle finalGraph
    let settledObligations, realLiteralDiagnostics = ObligationElaboration.elaborateSettled finalGraph
    let finalGraph = ObligationElaboration.foldIn settledObligations finalGraph

    //=========================================================================
    // Emission codata (CCS_Architecture.md, the coeffect table): the curried
    // chains normalised, and every fact Composer's witnesses read settled on the
    // graph: the escape of each allocating site, the partial applications, the
    // meets, the closure environments, the platform call sites and the pins, the
    // declaration roots' lambdas. Composer reads Codata and computes none of it.
    //=========================================================================
    let curry = Curry.refresh sourceCurry.AbsorbedLambdas finalGraph
    tracePhase "curry"
    // Local evaluation contracts cite the final body/operand identities after
    // structural normalization. They do not yet establish suspension segments,
    // dominance or a frame that Alex could witness.
    let finalGraph = Clef.Compiler.Nanopass.SequenceEvaluation.normalize finalGraph
    let finalGraph = Clef.Compiler.Nanopass.EagerDemand.normalize finalGraph
    // Source admission precedes native continuation construction. Tag the
    // source graph before representation rewrites retire its evaluation spine.
    // Strategy: Build a (file, line) → IsReachable index from the graph.
    // If ANY node at a diagnostic's source line is reachable, the diagnostic is Reachable.
    // If ALL nodes at that line are unreachable, the diagnostic is Unreachable.
    // If no nodes found (e.g., empty range), conservative Unknown.
    let reachableLines =
        finalGraph.Nodes
        |> Map.values
        |> Seq.filter (fun node -> node.Range.File <> "" && node.IsReachable)
        |> Seq.collect (fun node ->
            seq { for line in node.Range.Start.Line .. node.Range.End.Line do
                    yield (node.Range.File, line) })
        |> Set.ofSeq

    let sourceInvariants = sourceNodes.Values |> Seq.choose (fun node ->
        if node.Metadata.TryFind "SourceDiagnostic.GlobalInvariant" = Some(MetadataValue.Bool true) then Some node.Id else None) |> Set.ofSeq
    let tagReachability (d: Diagnostic) =
        if d.Code = DiagnosticCodes.CCS8096_ClosedCallbackDeclaration || d.RelatedNodes |> List.exists sourceInvariants.Contains then
            { d with Reachability = ReachabilityContext.Unknown }
        elif d.Range.File = "" then { d with Reachability = ReachabilityContext.Unknown }
        else
            let lineRange = d.Range.Start.Line
            if Set.contains (d.Range.File, lineRange) reachableLines then
                { d with Reachability = ReachabilityContext.Reachable }
            else
                { d with Reachability = ReachabilityContext.Unreachable }

    let taggedDiagnostics = (diagnostics @ residual) |> List.map tagReachability

    let finalGraph, bindingDemandDiagnostics = Clef.Compiler.Nanopass.BindingDemand.settle finalGraph

    // A selected source declaration and its static/encoding storage must be
    // valid before physical preparation consumes their authority. A refused
    // byte-storage plan supplies no snapshot for witness preparation to consume.
    // Keep the final declaration
    // check below: later settlement can introduce additional carrier sites.
    // An unselected catalogue remains ordinary target-free editor source.
    let selectedDeclarationAdmitted =
        if finalGraph.Platform.IsNone then true
        else
            let platformReading = Clef.Compiler.PSGSaturation.SemanticGraph.PlatformResolution.read finalGraph
            reportProjection Observation.ProjectionOwner.PlatformReading (fun () -> List.length platformReading.Findings)
            reportProjection Observation.ProjectionOwner.PlatformDescriptors (fun () -> Observation.platformDescriptorRows platformReading.Platform)
            platformReading.Findings.IsEmpty
    let sourceAdmitted =
        selectedDeclarationAdmitted &&
        ((taggedDiagnostics @ boundaryTypeDiagnostics @ boundaryValueDiagnostics @ programInitializationDiagnostics @ kernelIngressDiagnostics @ bindingDemandDiagnostics @ staticLayoutDiagnostics @ literalProofDiagnostics @ stringByteDiagnostics)
         |> List.exists (fun diagnostic -> Diagnostic.effectiveSeverity diagnostic = NativeDiagnosticSeverity.Error)
         |> not)
    let finalGraph, programStorageDiagnostics = Clef.Compiler.Nanopass.ProgramInitialization.settleValueAuthority sourceAdmitted finalGraph
    let sourceAdmitted = sourceAdmitted && programStorageDiagnostics.IsEmpty
    // Export retention has no physical commitment. A concrete root, including
    // one alongside retained roots, still takes the strict whole-graph path.
    let physicalAdmitted =
        sourceAdmitted
        && (not libraryOutput
            || (finalGraph.DeclarationRoots
                |> List.exists (snd >> ((<>) DeclRoot.LibraryExport))))
    let finalGraph, curry, environmentFactoryResults =
        if physicalAdmitted && finalGraph.Platform.IsSome then
            Clef.Compiler.Nanopass.EnvironmentFactoryResults.prepareWithAccounts finalGraph curry
        else finalGraph, curry, Map.empty
    let finalGraph, curry =
        if physicalAdmitted && finalGraph.Platform.IsSome then
            Clef.Compiler.Nanopass.LazyFactoryResults.prepare finalGraph curry
        else finalGraph, curry
    // Destinations describe where results will be formed. Prepare both families
    // before proving residence, so no preliminary missing-lifetime diagnostic
    // survives after its owning relationship has been supplied.
    let preparedSequences =
        Clef.Compiler.Nanopass.SequenceRuntime.prepareWhenSourceAdmitted physicalAdmitted finalGraph curry
    tracePhase "sequence-preparation"
    let finalGraph = preparedSequences.Graph
    let finalGraph, environments = Clef.Compiler.Nanopass.ClosureEnvironmentSettlement.settlePreparedWhenSourceAdmitted physicalAdmitted
                                    preparedSequences.Destinations preparedSequences.FactoryCalls finalGraph
    tracePhase "environment-settlement"
    let finalGraph, sequences =
        Clef.Compiler.Nanopass.SequenceRuntime.normalizePreparedWhenSourceAdmitted
            physicalAdmitted
            { preparedSequences with
                Graph = finalGraph
            }
    tracePhase "sequence-settlement"
    let curry = sequences.Curry
    // Representation nanopasses can clone or retire marked occurrences. Demand
    // belongs to the current marker/operand/frontier incidence, not the earlier
    // node identities or the mere presence of a previous projection. Settle it
    // before lazy storage proofs: retained string backing records the current
    // demand premises which determine the immutable program allocation.
    let finalGraph = Clef.Compiler.Nanopass.EagerDemand.normalize finalGraph
    // Source logical arguments remain intact. A closed unused-formal proof
    // supplies the physical omission convention before callable projection.
    let finalGraph = Clef.Compiler.Nanopass.OrdinaryDemand.normalize finalGraph
    let finalGraph, premiseDiagnostics = Clef.Compiler.Nanopass.PremiseEstablishment.normalize finalGraph
    let finalGraph, lazies =
        Clef.Compiler.Nanopass.LazyRuntime.settleWhenSourceAdmitted physicalAdmitted finalGraph
    let finalGraph, asyncAndRegions =
        Clef.Compiler.Nanopass.AsyncAndRegionSettlement.settleWhenSourceAdmitted physicalAdmitted finalGraph
    // Frame realization adds and redirects value occurrences in each deferred
    // callable. Demand belongs to the current occurrence incidence, as it does
    // after sequence realization above.
    let finalGraph =
        if asyncAndRegions.Formations.IsEmpty && asyncAndRegions.Origins.IsEmpty then finalGraph
        else
            finalGraph
            |> Clef.Compiler.Nanopass.EagerDemand.normalize
            |> Clef.Compiler.Nanopass.OrdinaryDemand.normalize
    // An async frame is addressed through its allocation, binding and
    // references, the same way a sequence frame is addressed through its formal.
    let continuationFrames =
        asyncAndRegions.Frames |> Map.fold (fun acc k v -> Map.add k v acc) sequences.Frames
    let continuationOrigins =
        asyncAndRegions.Origins |> Map.fold (fun acc k v -> Map.add k v acc) sequences.Origins
    let finalGraph, initializationOrderDiagnostics, programInitializationOrders =
        Clef.Compiler.Nanopass.ProgramInitializationOrder.settleWithAccounts finalGraph
    let finalGraph, bindingDemandDiagnostics = Clef.Compiler.Nanopass.BindingDemand.settle finalGraph
    tracePhase "lazy-settlement"
    let mmio, mmioDiagnostics = Clef.Compiler.PSGSaturation.SemanticGraph.DeviceAccess.settle (diagnostics @ residual @ rangeDiagnostics) finalGraph
    let environmentOrigins = Clef.Compiler.PSGSaturation.SemanticGraph.ClosureEnvironments.origins finalGraph
    let knownCallables = Clef.Compiler.PSGSaturation.SemanticGraph.ClosureEnvironments.knownCallables finalGraph
    let callableCarriers, callableCarrierResiduals =
        if physicalAdmitted && finalGraph.Platform.IsSome then
            Clef.Compiler.PSGSaturation.SemanticGraph.CallableCarriers.settle
                { Layouts = environments.Layouts; Origins = environmentOrigins; Known = knownCallables
                  Contracts = finalGraph.Codata.Value.CallableContracts } finalGraph
        else Map.empty, []
    let carrierDiagnostics (graph: SemanticGraph) (residuals: Clef.Compiler.PSGSaturation.SemanticGraph.CallableCarriers.Residual list) =
        residuals |> List.map (fun pending ->
            { Severity = NativeDiagnosticSeverity.Error; Code = "CCS8403"
              Message = "Callable boundary requires further settlement: " + pending.Reason
              Range = graph.Nodes[pending.Occurrence].Range; RelatedNodes = [pending.Occurrence]
              Reachability = ReachabilityContext.Reachable })
    let callableCarrierDiagnostics = carrierDiagnostics finalGraph callableCarrierResiduals
    tracePhase "callable-carriers"
    let mutableCallables =
        Clef.Compiler.PSGSaturation.SemanticGraph.MutableCallableStorage.settle
          Clef.Compiler.PSGSaturation.SemanticGraph.CallableCarriers.sourceType
          Clef.Compiler.PSGSaturation.SemanticGraph.CallableCarriers.valueShape
          Clef.Compiler.PSGSaturation.SemanticGraph.RangeAnalysis.selectedConvention callableCarriers environments.Layouts finalGraph
    let mutableCellResidenceDiagnostics =
        let residuals =
            if physicalAdmitted && finalGraph.Platform.IsSome then mutableCallables.Residuals
            else []
        Escape.mutableCellActivationFailures finalGraph residuals
        |> List.map (fun (binding, site, access) ->
            let name =
                match finalGraph.Nodes[binding].Kind with
                | SemanticKind.Binding(name, _, _, _) -> name
                | _ -> "<unknown>"
            let message =
                match access with
                | Escape.MutableCellActivationFailure.Read -> sprintf "Local mutable callable cell '%s' has a read that escapes its enclosing activation." name
                | Escape.MutableCellActivationFailure.Write -> sprintf "Local mutable callable cell '%s' has a write that escapes its enclosing activation." name
                | Escape.MutableCellActivationFailure.Unsettled reason -> sprintf "Local mutable callable cell '%s' requires further settlement: %s" name reason
            { Severity = NativeDiagnosticSeverity.Error; Code = "CCS8403"
              Message = message
              Range = finalGraph.Nodes[site].Range; RelatedNodes = [binding; site] |> List.distinct
              Reachability = ReachabilityContext.Reachable })
    let callableFlows, callableFlowResiduals =
        Clef.Compiler.PSGSaturation.SemanticGraph.CallableFlows.settle
            { Carriers = callableCarriers; Joins = mutableCallables.Joins; Layouts = environments.Layouts
              SequenceFlows = sequences.Flows; SequenceFamilies = sequences.Families } finalGraph
    let flowDiagnostics (graph: SemanticGraph) (residuals: Clef.Compiler.PSGSaturation.SemanticGraph.CallableFlows.Residual list) =
        residuals |> List.map (fun pending ->
            { Severity = NativeDiagnosticSeverity.Error; Code = "CCS8403"
              Message = "Callable value flow requires further settlement: " + pending.Reason
              Range = graph.Nodes[pending.Occurrence].Range; RelatedNodes = [pending.Occurrence]
              Reachability = ReachabilityContext.Reachable })
    let callableFlowDiagnostics = flowDiagnostics finalGraph callableFlowResiduals
    tracePhase "callable-flows"
    let allocationResidences =
        Escape.analyze finalGraph
        |> fun facts -> environments.Residences |> Map.fold (fun facts id residence -> Map.add id residence facts) facts
        |> fun facts -> sequences.Residences |> Map.fold (fun facts id residence -> Map.add id residence facts) facts
        |> fun facts -> asyncAndRegions.Residences |> Map.fold (fun facts id residence -> Map.add id residence facts) facts
        |> fun facts -> lazies.Residences |> Map.fold (fun facts id residence -> Map.add id residence facts) facts
        |> fun facts ->
            Escape.mutableCellResidences finalGraph mutableCallables.Storage
            |> Map.fold (fun facts id residence -> Map.add id residence facts) facts
    // Materialize absence/demand consequences while CCS owns the graph. The
    // emission traversal must not invoke a use census or inference through a
    // lazily evaluated codata member.
    let ordinaryDemand = Clef.Compiler.PSGSaturation.SemanticGraph.OrdinaryDemand.project finalGraph
    tracePhase "ordinary-demand"
    let finalGraph =
        let settled = finalGraph
        { finalGraph with
            Codata = lazy {
                Escapes = allocationResidences
                Curry = curry
                Meets = Meets.continuations continuationFrames continuationOrigins sequences.Storage sequences.Initializers settled
                        |> Map.fold (fun facts id meets -> Map.add id (meets @ (Map.tryFind id facts |> Option.defaultValue [])) facts) (Meets.derive platformContext settled curry)
                        |> fun facts -> Meets.deviceAccess platformContext settled mmio
                                        |> Map.fold (fun facts id meets -> Map.add id (meets @ (Map.tryFind id facts |> Option.defaultValue [])) facts) facts
                        |> fun facts -> Meets.environments environments.Layouts environmentOrigins settled
                                        |> Map.fold (fun facts id meets -> Map.add id (meets @ (Map.tryFind id facts |> Option.defaultValue [])) facts) facts
                        |> fun facts -> Meets.lazies lazies.Layouts lazies.Origins settled
                                        |> Map.fold (fun facts id meets -> Map.add id (meets @ (Map.tryFind id facts |> Option.defaultValue [])) facts) facts
                        |> fun facts -> Meets.asyncActivations asyncAndRegions.Formations asyncAndRegions.Activations settled
                                        |> Map.fold (fun facts id meets -> Map.add id (meets @ (Map.tryFind id facts |> Option.defaultValue [])) facts) facts
                ReturnMeets = Meets.returns platformContext settled
                Closures = Placement.closures platformContext settled
                EnvironmentLayouts = environments.Layouts
                EnvironmentDestinations = environments.Destinations
                EnvironmentOrigins = environmentOrigins
                EnvironmentReservations = environments.ReservationAccounts
                EnvironmentResidences = environments.ResidenceAccounts
                EnvironmentFactoryResults = environmentFactoryResults
                ProgramInitializationOrders = programInitializationOrders
                LazyLayouts = lazies.Layouts
                LazyOrigins = lazies.Origins
                LazyDestinations = lazies.Destinations
                KnownCallables = knownCallables
                CallableCarriers = callableCarriers
                CallableContracts = settled.Codata.Value.CallableContracts
                CallableAggregateSlots = settled.Codata.Value.CallableAggregateSlots
                CallableAggregateValues = settled.Codata.Value.CallableAggregateValues
                CallableAggregateDependencies = settled.Codata.Value.CallableAggregateDependencies
                CallableJoins = mutableCallables.Joins
                CallableFlows = callableFlows
                CallableBranches = CallableBranchAuthority.empty
                MutableCallableStorage = mutableCallables.Storage
                OrdinaryDemand = ordinaryDemand
                WitnessEmission = None
                WitnessSegmentation = None
                WitnessLiveScope = None
                WitnessPreparedRows = None
                WitnessLiveRows = None
                WitnessPublishedRows = None
                ProofDispatch = None
                SSAAssignment = None
                ContinuationFrames = continuationFrames
                SequenceOrigins = continuationOrigins
                SequenceFlows = sequences.Flows
                SequenceFamilies = sequences.Families
                SequenceTemplateCopies = sequences.TemplateCopies
                ContinuationStorage = sequences.Storage
                ContinuationRegions = sequences.Regions
                AsyncFormations = asyncAndRegions.Formations
                AsyncActivations = asyncAndRegions.Activations
                AsyncSuspensions = asyncAndRegions.Suspensions
                AsyncOrchestrations = asyncAndRegions.Orchestrations
                RegionAllocations = asyncAndRegions.RegionAllocations
                RegionCallPassings = asyncAndRegions.RegionCallPassings
                RegionCopyEndpoints = asyncAndRegions.RegionCopyEndpoints
                SequenceInitializers = sequences.Initializers
                SequenceDestinations = sequences.Destinations
                SequenceCurrentReads = sequences.CurrentReads
                Pins = PlatformBindings.pins settled
                DeclarationRootLambdas = Roots.declarationRootLambdas settled
                FunctionPointers = Map.empty
                Mmio = mmio
                ProgramStorage = ProgramStorageInventory.empty } }

    // A join introduces child invocations and result deliveries after the
    // preliminary numeric pass. Renew the existing borrow/range owners at
    // this explicit source rewrite boundary before final publication.
    let finalGraph, rangeDiagnostics, premiseDiagnostics =
        if asyncAndRegions.Orchestrations.IsEmpty then finalGraph, rangeDiagnostics, premiseDiagnostics
        else
            let renewed = Clef.Compiler.Nanopass.StringBorrows.normalize finalGraph
            let renewed, ranges = RangeAnalysis.run platformContext renewed
            let renewed, premises = Clef.Compiler.Nanopass.PremiseEstablishment.normalize renewed
            renewed, ranges, premiseDiagnostics @ premises

    // Boundary calls need the settled range/meet domain, and must contribute
    // their joint obligations before ledger emission and passive publication.
    let finalGraph = Clef.Compiler.Nanopass.NumericSettlement.normalize finalGraph
    reportProjection Observation.ProjectionOwner.Numeric (fun () -> Observation.numericRows finalGraph)
    let finalGraph = Clef.Compiler.Nanopass.AsyncAndRegionSettlement.settleResultStorage finalGraph
    // Representation rewriting is complete. Receiving conventions now read
    // actual scalar representations. Aggregate storage is settled before the
    // memory/spatial/boundary owners consume its extent.
    let finalGraph, callableCarrierDiagnostics, callableFlowDiagnostics =
        if not physicalAdmitted || finalGraph.Platform.IsNone then
            finalGraph, callableCarrierDiagnostics, callableFlowDiagnostics
        else
            let refined, carrierResiduals, flowResiduals =
                Clef.Compiler.Nanopass.CallableBranchSettlement.normalize finalGraph
            refined, carrierDiagnostics refined carrierResiduals, flowDiagnostics refined flowResiduals
    let finalGraph, aggregateResiduals =
        if not physicalAdmitted || finalGraph.Platform.IsNone then finalGraph, []
        else Clef.Compiler.Nanopass.CallableAggregateSettlement.normalize finalGraph
    // The aggregate owner may complete a union after initial meet derivation.
    let finalGraph = Meets.renewUnionTagReads platformContext finalGraph
    startPhase CheckPhase.ProgramStorage
    // Inventory consumes the aggregate owner's final physical extents.
    let programInventory = Clef.Compiler.PSGSaturation.SemanticGraph.ProgramStorage.settle finalGraph
    tracePhase "program-storage-settled"
    let finalGraph =
        let facts = finalGraph.Codata.Value
        { finalGraph with Codata = Clef.Compiler.PSGSaturation.SemanticGraph.Core.SemanticGraph.materializedCodata { facts with ProgramStorage = programInventory } }
    // Deferred Codata is measured in the stage where existing code forces it.
    completePhase CheckPhase.ProgramStorage CheckPhaseOutcome.Completed
    startPhase CheckPhase.MemoryAndBoundarySettlement
    let finalGraph = Clef.Compiler.Nanopass.BoundarySettlement.establishRegionImports finalGraph
    let finalGraph = Clef.Compiler.Nanopass.MemorySettlement.normalize finalGraph
    reportProjection Observation.ProjectionOwner.Memory (fun () -> Observation.memoryRows finalGraph)
    let finalGraph = Clef.Compiler.Nanopass.SpatialSettlement.normalize finalGraph
    reportProjection Observation.ProjectionOwner.Spatial (fun () -> Observation.spatialRows finalGraph)
    if observations.IsSome then
        let hardwareModules, kernelModules = Observation.rootCensus finalGraph
        report (Observation.CompilerObservation.RootCensus (hardwareModules, kernelModules))
    let finalGraph = Clef.Compiler.Nanopass.BoundarySettlement.normalize finalGraph
    reportProjection Observation.ProjectionOwner.Boundary (fun () -> Observation.boundaryRows finalGraph)
    completePhase CheckPhase.MemoryAndBoundarySettlement CheckPhaseOutcome.Completed
    startPhase CheckPhase.FinalGraphReadiness
    // Native entry plans consume the boundary owner's admitted declaration,
    // ABI and loading rows. Settle once after those rows exist, before witness
    // scope preparation; earlier ordinary representation owners do not read them.
    let functionPointers, functionPointerDiagnostics = FunctionPointers.settle finalGraph
    let finalGraph =
        let facts = finalGraph.Codata.Value
        { finalGraph with Codata = Clef.Compiler.PSGSaturation.SemanticGraph.Core.SemanticGraph.materializedCodata { facts with FunctionPointers = functionPointers } }
    let finalGraph, aggregateAccountResiduals =
        if not physicalAdmitted || finalGraph.Platform.IsNone then finalGraph, []
        else Clef.Compiler.Nanopass.CallableAggregateSettlement.renewAccounts finalGraph
    let finalGraph = Clef.Compiler.Nanopass.SSAAssignment.normalize finalGraph
    let storagePremiseDiagnostics = Clef.Compiler.PSGSaturation.SemanticGraph.StaticStringLayout.premiseGuard finalGraph
    completePhase CheckPhase.FinalGraphReadiness CheckPhaseOutcome.Completed
    startPhase CheckPhase.ObligationPublication
    let obligationCompleteness =
        Clef.Compiler.PSGSaturation.SemanticGraph.NumericPublication.completeness finalGraph
    let obligationInventory =
        if obligationCompleteness.IsEmpty && storagePremiseDiagnostics.IsEmpty then
            Result.Ok(ObligationDischarge.ofGraph finalGraph)
        else
            Result.Error((obligationCompleteness |> List.map _.Reason) @ (storagePremiseDiagnostics |> List.map _.Message))
    ObligationDischarge.emit obligationInventory
    completePhase CheckPhase.ObligationPublication (outcomeOf obligationInventory)
    tracePhase "obligations"

    // Publication retains the exact prepared input roots, including collection
    // membership. Replacing a root requires new source publication; an exact
    // copy of the same roots retains its transport provenance.
    let finalGraph, witnessEmissionDiagnostics =
        // Target-free typechecking is a valid source/editor result. Physical
        // publication uses the same readiness boundary as callable settlement;
        // it must neither demand a target from that source query nor admit it
        // to an emitter without declared physical facts.
        if not physicalAdmitted || finalGraph.Platform.IsNone then finalGraph, []
        else
            startPhase CheckPhase.CheckedWitnessPreparation
            let preparation = Clef.Compiler.PSGSaturation.SemanticGraph.WitnessEmission.prepareWithObservation observations finalGraph
            completePhase CheckPhase.CheckedWitnessPreparation (outcomeOf preparation)
            match preparation with
            | Result.Ok admitted -> admitted, []
            | Result.Error failures ->
                finalGraph, Clef.Compiler.PSGSaturation.SemanticGraph.WitnessEmission.diagnostics finalGraph failures

    let witnessEmissionDiagnostics =
        witnessEmissionDiagnostics
        @ (obligationCompleteness
           @ Clef.Compiler.PSGSaturation.SemanticGraph.WitnessEmission.exportedInterfaceFailures finalGraph
           |> Clef.Compiler.PSGSaturation.SemanticGraph.WitnessEmission.diagnostics finalGraph)
        |> List.distinct

    let aggregateDiagnostics =
        let demanded =
            finalGraph.Codata.Value.WitnessLiveScope
            |> Option.map (fun scope -> scope.Occurrences |> Map.keys |> Set.ofSeq)
        let deferred =
            Clef.Compiler.PSGSaturation.SemanticGraph.OrdinaryDemand.projectValidated finalGraph
            |> Result.toOption |> Option.map _.DeferredOnly |> Option.defaultValue Set.empty
        aggregateResiduals @ aggregateAccountResiduals |> List.distinct |> List.choose (fun pending ->
            finalGraph.Nodes.TryFind pending.Occurrence |> Option.bind (fun node ->
                let required = demanded |> Option.map (Set.contains node.Id) |> Option.defaultValue node.IsReachable
                if not required || deferred.Contains node.Id then None else
                Some { Severity = NativeDiagnosticSeverity.Error; Code = pending.Code
                       Message = pending.Reason; Range = node.Range; RelatedNodes = [node.Id]
                       Reachability = ReachabilityContext.Reachable }))

    let declarationDiagnostics = PlatformDeclaration.check platformContext finalGraph
    tracePhase "witness-publication"
    let quotationErrors = quotationDiagnostics finalGraph

    // Phase 5: Emit final result
    emitPhaseIfEnabled PhaseTypes.PhaseId.Final finalGraph diagnostics

    // Emit ClefExpr view (expression-centric representation)
    PhaseEmitter.emitExpressionView finalGraph
    PhaseEmitter.emitExpressionText finalGraph

    // Layer 1: Combinational depth analysis (FPGA-only structural heuristic)
    // Walks the final PSG bottom-up, counting weighted operation depth.
    // Reports paths exceeding threshold as Info diagnostics.
    let depthDiagnostics = DepthAnalysis.analyze platformContext finalGraph
    rangeCheck |> Option.iter (fun request ->
        request.Record (checkedRangeScope |> Option.bind (fun (scope, _) -> RangeScopes.admitRangeScope scope finalGraph)))

    {
        Graph = finalGraph
        Diagnostics = taggedDiagnostics @ boundaryTypeDiagnostics @ boundaryValueDiagnostics @ programInitializationDiagnostics @ initializationOrderDiagnostics @ bindingDemandDiagnostics @ kernelIngressDiagnostics @ programStorageDiagnostics @ environments.Diagnostics @ sequences.Diagnostics @ premiseDiagnostics @ lazies.Diagnostics @ asyncAndRegions.Diagnostics @ callableCarrierDiagnostics @ callableFlowDiagnostics @ mutableCellResidenceDiagnostics @ aggregateDiagnostics @ witnessEmissionDiagnostics @ storagePremiseDiagnostics @ rangeDiagnostics @ literalProofDiagnostics @ stringByteDiagnostics @ staticLayoutDiagnostics @ realLiteralDiagnostics @ declarationDiagnostics @ quotationErrors @ depthDiagnostics @ unusedBindings @ functionPointerDiagnostics @ mmioDiagnostics @ closedCallbackDiagnostics @ (sequenceOwnershipDiagnostics @ delegatedOwnershipDiagnostics |> List.distinct)
        PlatformContext = platformContext
    }

//-------------------------------------------------------------------------
// Type Checking: Expression Level
//-------------------------------------------------------------------------

/// Check a single expression and return a semantic node.
/// This is the low-level API for testing the type checker.
//-------------------------------------------------------------------------
// Expression Dispatch: Routes SynExpr to handler modules
// This is a PURE ROUTING function with ZERO type logic.
// All type checking logic lives in the handler modules.
//-------------------------------------------------------------------------

/// Check a pattern and return bindings
let rec private checkPattern (env: TypeEnv) (pat: SynPat) (expectedTy: NativeType) (range: SourceRange) : Pattern * (string * NativeType) list =
    Patterns.checkPattern env pat expectedTy range

/// Check a match clause with scrutinee ID for record pattern field extraction
and private checkMatchClause (env: TypeEnv) (builder: NodeBuilder) (scrutineeId: NodeId) (scrutineeTy: NativeType) (resultTy: NativeType) (clause: SynMatchClause) : MatchCase =
    checkMatchClause' checkExpr checkPattern env builder scrutineeId scrutineeTy resultTy clause

/// Internal match clause checker
and private checkMatchClause' (checkExpr: CheckExprFn) (checkPattern: TypeEnv -> SynPat -> NativeType -> SourceRange -> Pattern * (string * NativeType) list) (env: TypeEnv) (builder: NodeBuilder) (scrutineeId: NodeId) (scrutineeTy: NativeType) (resultTy: NativeType) (clause: SynMatchClause) : MatchCase =
    Bindings.checkMatchClause checkExpr checkPattern env builder scrutineeId scrutineeTy resultTy clause

/// Main expression checker. Routes SynExpr to appropriate handlers.
/// This is a pure dispatcher - all type logic lives in handler modules.
and private checkExpr (env: TypeEnv) (builder: NodeBuilder) (syn: SynExpr) : SemanticNode =
    let range = rangeToSourceRange syn.Range
    let unsupported message =
        addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct syn.Range message env
        builder.Create(SemanticKind.Error message, NativeType.TError message, range)

    match syn with
    //---------------------------------------------------------------------
    // Literals
    //---------------------------------------------------------------------
    | SynExpr.Const(constant, _) ->
        Literals.warnSuffix syn.Range constant env
        match Literals.checkConst env constant with
        | Result.Ok (ty, litVal) ->
            let node = builder.Create(SemanticKind.Literal litVal, ty, range)
            match Literals.realLiteralMetadata constant with
            | Some metadata -> builder.SetMetadata(node.Id, "Numeric.RealLiteral", metadata)
            | None -> node
        | Result.Error failure ->
            // CCS8018 (plan L-3) or a measure failure (design a.4): an error node, not a type.
            Literals.addConstFailure syn.Range failure env
            let msg = Literals.constFailureMessage failure
            builder.Create(SemanticKind.Error msg, NativeType.TError msg, range)

    //---------------------------------------------------------------------
    // Parenthesized expressions (transparent)
    //---------------------------------------------------------------------
    | SynExpr.Paren(innerExpr, _, _, _) ->
        checkExpr env builder innerExpr

    //---------------------------------------------------------------------
    // Variable references (includes intrinsic dispatch)
    //---------------------------------------------------------------------
    | SynExpr.Ident(ident) ->
        Identity.resolveIdentifier [ident.idText] env builder range ident.idRange

    | SynExpr.LongIdent(_, longDotId, _, _) ->
        let parts = longDotId.LongIdent |> List.map (fun id -> id.idText)
        Identity.resolveIdentifier parts env builder range syn.Range

    //---------------------------------------------------------------------
    // Type annotations
    //---------------------------------------------------------------------
    | SynExpr.Typed(innerExpr, synType, _) ->
        TypeOperations.checkTyped checkExpr env builder innerExpr synType range

    //---------------------------------------------------------------------
    // Tuples
    //---------------------------------------------------------------------
    | SynExpr.Tuple(isStruct, exprs, _, _) ->
        Collections.checkTuple checkExpr env builder isStruct exprs range

    //---------------------------------------------------------------------
    // F# 6 dotless indexer syntax: expr[index]
    //---------------------------------------------------------------------
    | SynExpr.App(_, _, objExpr, SynExpr.ArrayOrListComputed(false, indexExpr, _), _) ->
        Collections.checkDotlessIndexGet checkExpr env builder objExpr indexExpr range

    //---------------------------------------------------------------------
    // Sequence expression: seq { ... } and Async expression: async { ... }
    //---------------------------------------------------------------------
    | SynExpr.App(_, _, SynExpr.Ident(ident), SynExpr.ComputationExpr(_, compExpr, _), _)
        when ident.idText = "seq" && (tryLookupBinding ident.idText env).IsNone ->
        Collections.checkSeq checkExpr Applications.computeCaptures env builder compExpr range
    | SynExpr.App(_, _, SynExpr.Ident(ident), SynExpr.ComputationExpr(_, compExpr, _), _)
        when ident.idText = "async" && (tryLookupBinding ident.idText env).IsNone ->
        Collections.checkAsync checkExpr Applications.computeCaptures env builder compExpr range

    //---------------------------------------------------------------------
    // Function application
    //---------------------------------------------------------------------
    // `a || b` and `a && b` are the conditionals F# defines them as (`if a then true else b`,
    // `if a then b else false`): the right operand is evaluated only when the left one does not
    // decide. Lowering them as an eager `ori`/`andi` over both operands runs the right operand
    // unconditionally (a guarded division faults), so they are desugared here, before checking.
    | SynExpr.App(_, false, SynExpr.App(_, true, (SynExpr.Ident opIdent | SynExpr.LongIdent(_, SynLongIdent([opIdent], _, _), _, _)), leftExpr, _), rightExpr, appRange)
        when opIdent.idText = "op_BooleanOr" || opIdent.idText = "op_BooleanAnd" ->
        let boolConst (b: bool) = SynExpr.Const(SynConst.Bool b, appRange)
        let (thenExpr, elseExpr) =
            if opIdent.idText = "op_BooleanOr" then (boolConst true, rightExpr)
            else (rightExpr, boolConst false)
        let trivia : SynExprIfThenElseTrivia =
            { IfKeyword = appRange; IsElif = false; ThenKeyword = appRange; ElseKeyword = None; IfToThenRange = appRange }
        checkExpr env builder (SynExpr.IfThenElse(leftExpr, thenExpr, Some elseExpr, DebugPointAtBinding.NoneAtInvisible, false, appRange, trivia))

    | SynExpr.App(_, _isInfix, funcExpr, argExpr, _) ->
        Applications.checkApp checkExpr env builder funcExpr argExpr syn.Range range

    //---------------------------------------------------------------------
    // Lambda expressions
    //---------------------------------------------------------------------
    | SynExpr.Lambda(_, inLambdaSeq, args, bodyExpr, _, _, _) ->
        Applications.checkLambda checkExpr Bindings.extractLambdaParams env builder inLambdaSeq args bodyExpr range

    //---------------------------------------------------------------------
    // Let bindings
    //---------------------------------------------------------------------
    | SynExpr.LetOrUse(letOrUse) ->
        Bindings.checkLetOrUse checkExpr env builder letOrUse range

    //---------------------------------------------------------------------
    // Sequential expressions
    //---------------------------------------------------------------------
    | SynExpr.Sequential(_, _, expr1, expr2, _, _) ->
        ControlFlow.checkSequential checkExpr env builder expr1 expr2 range

    //---------------------------------------------------------------------
    // If-then-else
    //---------------------------------------------------------------------
    | SynExpr.IfThenElse(condExpr, thenExpr, elseExprOpt, _, _, _, _) ->
        ControlFlow.checkIfThenElse checkExpr env builder condExpr thenExpr elseExprOpt range

    //---------------------------------------------------------------------
    // While loops
    //---------------------------------------------------------------------
    | SynExpr.While(_, guardExpr, bodyExpr, _) ->
        ControlFlow.checkWhile checkExpr env builder guardExpr bodyExpr range

    //---------------------------------------------------------------------
    // For loops
    //---------------------------------------------------------------------
    | SynExpr.For(_, _, ident, _, startExpr, direction, endExpr, bodyExpr, _) ->
        ControlFlow.checkFor checkExpr env builder ident startExpr direction endExpr bodyExpr range

    //---------------------------------------------------------------------
    // Match expressions
    //---------------------------------------------------------------------
    | SynExpr.Match(_, scrutinee, clauses, _, _) ->
        ControlFlow.checkMatch checkExpr checkMatchClause env builder scrutinee clauses range

    //---------------------------------------------------------------------
    // Record expressions
    //---------------------------------------------------------------------
    | SynExpr.Record(_, copyInfo, fields, recordRange) ->
        Collections.checkRecord checkExpr env builder copyInfo fields recordRange range

    //---------------------------------------------------------------------
    // Array/list expressions
    //---------------------------------------------------------------------
    | SynExpr.ArrayOrList(isArray, exprs, _) ->
        Collections.checkArrayOrList checkExpr env builder isArray exprs range

    //---------------------------------------------------------------------
    // Try-with expressions
    //---------------------------------------------------------------------
    | SynExpr.TryWith(tryExpr, withCases, _, _, _, _) ->
        ControlFlow.checkTryWith checkExpr checkMatchClause env builder tryExpr withCases range

    //---------------------------------------------------------------------
    // Try-finally expressions
    //---------------------------------------------------------------------
    | SynExpr.TryFinally(tryExpr, finallyExpr, _, _, _, _) ->
        ControlFlow.checkTryFinally checkExpr env builder tryExpr finallyExpr range

    //---------------------------------------------------------------------
    // Field access
    //---------------------------------------------------------------------
    | SynExpr.DotGet(expr, _, longDotId, _) ->
        Collections.checkDotGet checkExpr env builder expr longDotId range

    //---------------------------------------------------------------------
    // Assignment - F# 6 dotless indexer set: expr[index] <- value
    //---------------------------------------------------------------------
    | SynExpr.Set(SynExpr.App(_, _, objExpr, SynExpr.ArrayOrListComputed(false, indexExpr, _), _), valueExpr, _) ->
        Collections.checkDotlessIndexSet checkExpr env builder objExpr indexExpr valueExpr range

    //---------------------------------------------------------------------
    // Assignment - General case
    //---------------------------------------------------------------------
    | SynExpr.Set(targetExpr, valueExpr, _) ->
        Bindings.checkSet checkExpr env builder targetExpr valueExpr range

    //---------------------------------------------------------------------
    // Do expressions
    //---------------------------------------------------------------------
    | SynExpr.Do(expr, _) ->
        checkExpr env builder expr

    //---------------------------------------------------------------------
    // Null - REJECTED in Clef (CCS8010)
    //---------------------------------------------------------------------
    | SynExpr.Null r ->
        addNullError r env
        builder.Create(
            SemanticKind.Error "null is not supported in native F#",
            NativeType.TError "null not supported",
            rangeToSourceRange r)

    //---------------------------------------------------------------------
    // Quote expressions
    //---------------------------------------------------------------------
    | SynExpr.Quote(_, isRaw, quotedExpr, _, _) ->
        TypeOperations.checkQuote checkExpr env builder isRaw quotedExpr range

    //---------------------------------------------------------------------
    // Interpolated strings
    //---------------------------------------------------------------------
    | SynExpr.InterpolatedString(contents, _synStringKind, synRange) ->
        Literals.checkInterpolatedString checkExpr env builder contents synRange range

    //---------------------------------------------------------------------
    // AddressOf: &expr or &&expr
    //---------------------------------------------------------------------
    | SynExpr.AddressOf(isByref, innerExpr, _, _) ->
        TypeOperations.checkAddressOf checkExpr env builder isByref innerExpr range

    //---------------------------------------------------------------------
    // TypeApp: expr<type1, type2, ...>
    //---------------------------------------------------------------------
    | SynExpr.TypeApp(funcExpr, _, typeArgs, _, _, _, _) ->
        Applications.checkTypeApp checkExpr env builder funcExpr typeArgs syn.Range range

    //---------------------------------------------------------------------
    // ForEach: for x in collection do body
    //---------------------------------------------------------------------
    | SynExpr.ForEach(_, _, _, _, pat, enumExpr, bodyExpr, _) ->
        ControlFlow.checkForEach checkExpr env builder pat enumExpr bodyExpr range

    //---------------------------------------------------------------------
    // TraitCall: SRTP member invocation
    //---------------------------------------------------------------------
    | SynExpr.TraitCall(supportTys, memberSig, argExpr, _) ->
        Applications.checkTraitCall checkExpr env builder supportTys memberSig argExpr range

    //---------------------------------------------------------------------
    // Upcast: expr :> type
    //---------------------------------------------------------------------
    | SynExpr.Upcast(innerExpr, targetType, _) ->
        TypeOperations.checkUpcast checkExpr env builder innerExpr targetType range

    //---------------------------------------------------------------------
    // InferredUpcast: upcast expr
    //---------------------------------------------------------------------
    | SynExpr.InferredUpcast(innerExpr, _) ->
        TypeOperations.checkInferredUpcast checkExpr env builder innerExpr range

    //---------------------------------------------------------------------
    // Downcast: expr :?> type
    //---------------------------------------------------------------------
    | SynExpr.Downcast(innerExpr, targetType, _) ->
        TypeOperations.checkDowncast checkExpr env builder innerExpr targetType range

    //---------------------------------------------------------------------
    // InferredDowncast: downcast expr
    //---------------------------------------------------------------------
    | SynExpr.InferredDowncast(innerExpr, _) ->
        TypeOperations.checkInferredDowncast checkExpr env builder innerExpr range

    //---------------------------------------------------------------------
    // TypeTest: expr :? type
    //---------------------------------------------------------------------
    | SynExpr.TypeTest(innerExpr, targetType, _) ->
        TypeOperations.checkTypeTest checkExpr env builder innerExpr targetType range

    //---------------------------------------------------------------------
    // DotIndexedGet: expr.[index]
    //---------------------------------------------------------------------
    | SynExpr.DotIndexedGet(objExpr, indexArgs, _, _) ->
        Collections.checkDotIndexedGet checkExpr env builder objExpr indexArgs range

    //---------------------------------------------------------------------
    // DotIndexedSet: expr.[index] <- value
    //---------------------------------------------------------------------
    | SynExpr.DotIndexedSet(objExpr, indexArgs, valueExpr, _, _, _) ->
        Collections.checkDotIndexedSet checkExpr env builder objExpr indexArgs valueExpr range

    //---------------------------------------------------------------------
    // DotSet: expr.field <- value
    //---------------------------------------------------------------------
    | SynExpr.DotSet(objExpr, SynLongIdent(longId, _, _), valueExpr, _) ->
        Bindings.checkDotSet checkExpr env builder objExpr longId valueExpr range

    //---------------------------------------------------------------------
    // LongIdentSet: Module.value <- expr
    //---------------------------------------------------------------------
    | SynExpr.LongIdentSet(SynLongIdent(longId, _, _), valueExpr, _) ->
        Bindings.checkLongIdentSet checkExpr env builder longId valueExpr range

    //---------------------------------------------------------------------
    // Lazy: lazy expr
    //---------------------------------------------------------------------
    | SynExpr.Lazy(innerExpr, _) ->
        Collections.checkLazy checkExpr Applications.computeCaptures env builder innerExpr range

    | SynExpr.Eager(innerExpr, _) ->
        let operand = checkExpr env builder innerExpr
        builder.Create(SemanticKind.EagerExpr operand.Id, operand.Type, range, children = [operand.Id])

    //---------------------------------------------------------------------
    // Assert: assert expr
    //---------------------------------------------------------------------
    | SynExpr.Assert(condExpr, _) ->
        ControlFlow.checkAssert checkExpr env builder condExpr range

    //---------------------------------------------------------------------
    // New: new Type(args)
    //---------------------------------------------------------------------
    | SynExpr.New(_, synType, argExpr, _) ->
        Applications.checkNew checkExpr env builder synType argExpr range

    //---------------------------------------------------------------------
    // ObjExpr: { new Interface with ... }
    //---------------------------------------------------------------------
    | SynExpr.ObjExpr(objType, argOption, _, bindings, members, extraImpls, _, _) ->
        Applications.checkObjExpr checkExpr env builder objType argOption bindings members extraImpls range

    //---------------------------------------------------------------------
    // AnonRecd: {| field = value |}
    //---------------------------------------------------------------------
    | SynExpr.AnonRecd(isStruct, copyInfo, recordFields, _, _trivia) ->
        Collections.checkAnonRecd checkExpr env builder isStruct copyInfo recordFields range

    //---------------------------------------------------------------------
    // MatchLambda: function | pat -> expr
    //---------------------------------------------------------------------
    | SynExpr.MatchLambda(_isExnMatch, _keywordRange, clauses, _matchSeqPoint, _) ->
        Collections.checkMatchLambda checkExpr checkMatchClause env builder clauses range

    //---------------------------------------------------------------------
    // ArrayOrListComputed: [| for x in xs -> f x |] or [ for x in xs -> f x ]
    //---------------------------------------------------------------------
    | SynExpr.ArrayOrListComputed(isArray, compExpr, _) ->
        Collections.checkArrayOrListComputed checkExpr env builder isArray compExpr range

    //---------------------------------------------------------------------
    // ComputationExpr: seq { ... } or other { ... }
    //---------------------------------------------------------------------
    | SynExpr.ComputationExpr(hasSeqBuilder, compExpr, _) ->
        if hasSeqBuilder then
            Collections.checkSeq checkExpr Applications.computeCaptures env builder compExpr range
        else
            unsupported "This computation expression has no admitted native builder semantics"

    //---------------------------------------------------------------------
    // YieldOrReturn: yield expr or return expr
    //---------------------------------------------------------------------
    | SynExpr.YieldOrReturn((isYield, _isReturn), expr, _, _trivia) ->
        if isYield then
            Collections.checkYield checkExpr env builder expr range
        else
            Collections.checkReturn checkExpr env builder expr range

    //---------------------------------------------------------------------
    // YieldOrReturnFrom: yield! expr or return! expr
    //---------------------------------------------------------------------
    | SynExpr.YieldOrReturnFrom((isYield, _isReturn), expr, _, _trivia) ->
        if isYield then
            Collections.checkYieldBang checkExpr env builder expr range
        else
            Collections.checkReturnBang checkExpr env builder expr range

    //---------------------------------------------------------------------
    // DoBang: do! expr
    //---------------------------------------------------------------------
    | SynExpr.DoBang(expr, _, _trivia) ->
        Collections.checkDoBang checkExpr env builder expr range

    //---------------------------------------------------------------------
    // MatchBang: match! expr with ...
    //---------------------------------------------------------------------
    | SynExpr.MatchBang _ ->
        unsupported "The 'match!' form has no admitted native bind or suspension semantics"

    //---------------------------------------------------------------------
    // WhileBang: while! expr do body
    //---------------------------------------------------------------------
    | SynExpr.WhileBang _ ->
        unsupported "The 'while!' form has no admitted native bind or suspension semantics"

    //---------------------------------------------------------------------
    // ImplicitZero: implicit unit in computation expressions
    //---------------------------------------------------------------------
    | SynExpr.ImplicitZero _ ->
        builder.Create(
            SemanticKind.Literal NativeLiteral.Unit,
            Types.unitType,
            range)

    //---------------------------------------------------------------------
    // SequentialOrImplicitYield: expr1; expr2 in comp expr
    //---------------------------------------------------------------------
    | SynExpr.SequentialOrImplicitYield(_, expr1, expr2, _, _) ->
        let node1 = checkExpr env builder expr1
        let node2 = checkExpr env builder expr2
        builder.Create(
            SemanticKind.Sequential [node1.Id; node2.Id],
            node2.Type,
            range,
            children = [node1.Id; node2.Id])

    //---------------------------------------------------------------------
    // Fixed: fixed expr — C-marshaling vocabulary (GC pinning); no GC here,
    // no pointer surface. Grammar is inherited unforked; the construct errors.
    //---------------------------------------------------------------------
    | SynExpr.Fixed _ ->
        unsupported "CCS source checking did not settle an elaboration for this 'fixed' expression: pinning has no native graph form."

    //---------------------------------------------------------------------
    // Dynamic: expr?name (dynamic member access)
    //---------------------------------------------------------------------
    | SynExpr.Dynamic _ ->
        // Never encoded as an application of the receiver to the member name.
        unsupported "CCS source checking did not settle an elaboration for this dynamic member access '?': dynamic lookup has no native graph form."

    //---------------------------------------------------------------------
    // DotLambda: _.Property (shorthand lambda)
    //---------------------------------------------------------------------
    | SynExpr.DotLambda _ ->
        // The member path was checked as a free expression, never as an access on the
        // lambda's argument; that elaboration read an unrelated binding of the same name.
        unsupported "CCS source checking did not settle an elaboration for this shorthand lambda '_.member': write 'fun x -> x.member'."

    //---------------------------------------------------------------------
    // DotNamedIndexedPropertySet: obj.Prop[idx] <- value
    //---------------------------------------------------------------------
    | SynExpr.DotNamedIndexedPropertySet(objExpr, SynLongIdent(longId, _, _), indexExpr, valueExpr, _) ->
        Bindings.checkDotNamedIndexedPropertySet checkExpr env builder objExpr longId indexExpr valueExpr range

    //---------------------------------------------------------------------
    // NamedIndexedPropertySet: Prop(idx) <- value
    //---------------------------------------------------------------------
    | SynExpr.NamedIndexedPropertySet(SynLongIdent(longId, _, _), _, _, _) ->
        let propName = longId |> List.map (fun id -> id.idText) |> String.concat "."
        unsupported $"CCS source checking did not settle a receiver for this indexed property set '{propName}(i) <- v': an indexed property has no native graph form."

    //---------------------------------------------------------------------
    // Typar: 'a (type parameter in expression position)
    //---------------------------------------------------------------------
    | SynExpr.Typar(SynTypar(ident, _, _), _) ->
        unsupported $"CCS source checking did not settle a value for type parameter '{ident.idText}' in expression position: a type parameter is not a value."

    //---------------------------------------------------------------------
    // IndexRange: expr.[start..finish]
    //---------------------------------------------------------------------
    | SynExpr.IndexRange _ ->
        unsupported "CCS source checking did not settle an elaboration for this range expression 'a..b': a range outside a counted for loop has no native graph form."

    //---------------------------------------------------------------------
    // IndexFromEnd: ^expr (index from end)
    //---------------------------------------------------------------------
    | SynExpr.IndexFromEnd _ ->
        // Never encoded as a zero-argument application of the offset typed as int.
        unsupported "CCS source checking did not settle an elaboration for this from-end index '^i': from-end indexing has no native graph form."

    //---------------------------------------------------------------------
    // JoinIn: join ... in ... (query syntax)
    //---------------------------------------------------------------------
    | SynExpr.JoinIn _ ->
        unsupported "CCS source checking did not settle an elaboration for this query 'join ... in': query syntax has no native graph form."

    //---------------------------------------------------------------------
    // DebugPoint: debugging information (transparent)
    //---------------------------------------------------------------------
    | SynExpr.DebugPoint(_, _, innerExpr) ->
        checkExpr env builder innerExpr

    //---------------------------------------------------------------------
    // ArbitraryAfterError: parse recovery node
    //---------------------------------------------------------------------
    | SynExpr.ArbitraryAfterError(_, _) ->
        builder.Create(
            SemanticKind.Error "Parse error recovery node",
            NativeType.TError "parse error",
            range)

    //---------------------------------------------------------------------
    // FromParseError: parse error wrapper
    //---------------------------------------------------------------------
    | SynExpr.FromParseError(innerExpr, _) ->
        let innerNode = checkExpr env builder innerExpr
        builder.Create(
            SemanticKind.Error "Expression contains parse error",
            innerNode.Type,
            range,
            children = [innerNode.Id])

    //---------------------------------------------------------------------
    // DiscardAfterMissingQualificationAfterDot: A. (incomplete dot access)
    //---------------------------------------------------------------------
    | SynExpr.DiscardAfterMissingQualificationAfterDot(innerExpr, _, _) ->
        let innerNode = checkExpr env builder innerExpr
        builder.Create(
            SemanticKind.Error "Incomplete member access (missing qualifier after dot)",
            freshTypeVar range,
            range,
            children = [innerNode.Id])

    //---------------------------------------------------------------------
    // LibraryOnlyILAssembly: inline IL (FSharp.Core internal)
    //---------------------------------------------------------------------
    | SynExpr.LibraryOnlyILAssembly _ ->
        unsupported "CCS source checking did not settle an elaboration for this inline IL: IL assembly has no native graph form."

    //---------------------------------------------------------------------
    // LibraryOnlyStaticOptimization: static optimization (FSharp.Core internal)
    //---------------------------------------------------------------------
    | SynExpr.LibraryOnlyStaticOptimization _ ->
        unsupported "CCS source checking did not settle an elaboration for this static optimization: it has no native graph form."

    //---------------------------------------------------------------------
    // LibraryOnlyUnionCaseFieldGet: internal union field access
    //---------------------------------------------------------------------
    | SynExpr.LibraryOnlyUnionCaseFieldGet _ ->
        unsupported "CCS source checking did not settle an elaboration for this library-only union case field get: it has no native graph form."

    //---------------------------------------------------------------------
    // LibraryOnlyUnionCaseFieldSet: internal union field set
    //---------------------------------------------------------------------
    | SynExpr.LibraryOnlyUnionCaseFieldSet _ ->
        unsupported "CCS source checking did not settle an elaboration for this library-only union case field set: it has no native graph form."

//-------------------------------------------------------------------------
// Type Checking: Module Level
//-------------------------------------------------------------------------

/// Context for module checking - tracks current module path
type private ModuleContext = {
    Path: ModulePath
    IsRecursive: bool
    IsPublic: bool
    LibrarySources: Set<string>
    LibraryExports: Set<NodeId> ref
    DeclarationIdentities: Map<SourceRange, string> option
    SourceEpoch: System.Guid
}

let private sourceModuleContext librarySources identities = {
    Path = []; IsRecursive = false; IsPublic = true
    LibrarySources = librarySources; LibraryExports = ref Set.empty
    DeclarationIdentities = identities; SourceEpoch = System.Guid.NewGuid()
}

/// Attach declaration provenance while the checked source binding and its
/// identifier still coincide. Source coordinates are lookup keys, never identity.
let private recordModuleDeclaration (ctx: ModuleContext) (env: TypeEnv) (builder: NodeBuilder) (binding: SynBinding) (checkedBinding: Bindings.CheckedBinding) =
    let (SynBinding(_, _, isInline, _, attrs, _, _, _, _, _, _, _, _)) = binding
    let namedNodes =
        match checkedBinding.Declares with
        | Bindings.Declared.Name name -> [name, checkedBinding.Node]
        | Bindings.Declared.Components nodes -> nodes
        | Bindings.Declared.Nothing -> []
    for name, nameRange, visible in Bindings.sourceBindingNames binding do
        match namedNodes |> List.tryFind (fun (declaredName, _) -> declaredName = name) with
        | None -> () // A refused binding has no admitted declaration.
        | Some (_, node) ->
            let identity =
                match ctx.DeclarationIdentities with
                | Some identities ->
                    identities |> Map.tryFind nameRange
                    |> Option.defaultWith (fun () -> invalidOp "Checked declaration is absent from the complete source identity observation.")
                | None ->
                    let sourceUnit = System.IO.Path.GetFullPath(nameRange.File).Replace('\\', '/')
                    Clef.Compiler.Baker.Ingredients.Obligations.declarationIdentity ctx.SourceEpoch 0L sourceUnit (ctx.Path @ [name])
            builder.SetMetadata(node.Id, "Source.DeclarationIncarnation", MetadataValue.String identity) |> ignore
            if Set.contains nameRange.File ctx.LibrarySources && hasEntryPointAttribute attrs then
                addDiagnostic {
                    Severity = NativeDiagnosticSeverity.Error
                    Code = DiagnosticCodes.CCS8417_LibraryEntryPointConflict
                    Message = "An explicit EntryPoint declaration is not permitted in library output."
                    Range = nameRange
                    RelatedNodes = [node.Id]
                    Reachability = ReachabilityContext.Unknown
                } env
            if ctx.IsPublic && visible && Set.contains nameRange.File ctx.LibrarySources
               && not isInline && not (hasLiteralAttribute attrs)
               && (extractFidelityExternAttribute attrs).IsNone then
                ctx.LibraryExports.Value <- Set.add node.Id ctx.LibraryExports.Value

/// Check if a type definition has the [<Measure>] attribute
let private hasMeasureAttribute (attrs: SynAttributes) : bool =
    attrs |> List.exists (fun attrList ->
        attrList.Attributes |> List.exists (fun attr ->
            match attr.TypeName.LongIdent with
            | [id] -> id.idText = "Measure" || id.idText = "MeasureAttribute"
            | _ -> false
        )
    )

/// Register the `[<Measure>] type` declarations of one group into the measure environment
/// (design a.3; sequence CS-4). A primitive is a declaration with no representation; an
/// abbreviation's right-hand side is read through the one translator (`dimensionOfSyntax`, as
/// `MeasureSyntax.Type`) against the environment as it stands, in the order
/// `MeasureEnv.registerGroup` derives from the names each body references (`measureReferences`).
/// Every failure is reported at its own declaration: registration returns the first failure and
/// registers nothing, so the declaration the failure lies in is set aside and the rest register,
/// until the group registers or no declaration remains. A declaration with a type
/// representation (a union, a record, `class end`) is not a measure: CCS8045 at the declaration.
/// No type node is produced: a measure lives in the environment, not in the graph.
let private registerMeasureDeclarations (ctx: ModuleContext) (env: TypeEnv) (measureDefns: SynTypeDefn list) : TypeEnv =
    let declOf (typeDef: SynTypeDefn) : Result<MeasureDecl<SynType>, MeasureFailure> =
        let (SynTypeDefn(SynComponentInfo(_, typars, _, longId, _, _, _, _), typeRepr, _, _, typeRange, _)) = typeDef
        let name = longId |> List.map (fun id -> id.idText) |> String.concat "."
        let parameters =
            match typars with
            | Some decls -> decls.TyparDecls |> List.map (fun (SynTyparDecl(_, SynTypar(id, _, _), _, _)) -> id.idText)
            | None -> []
        let body =
            match typeRepr with
            | SynTypeDefnRepr.Simple(SynTypeDefnSimpleRepr.None _, _) -> Ok None
            | SynTypeDefnRepr.Simple(SynTypeDefnSimpleRepr.TypeAbbrev(_, rhs, _), _) -> Ok (Some rhs)
            | _ -> Result.Error (MeasureFailure.SortMismatch(name, typeRange))
        body
        |> Result.map (fun body ->
            { Measure = ({ Name = name; Module = ctx.Path } : BaseMeasure)
              Parameters = parameters
              Body = body
              Range = typeRange })
    let decls, malformed =
        measureDefns
        |> List.fold
            (fun (decls, failures) typeDef ->
                match declOf typeDef with
                | Ok decl -> (decl :: decls, failures)
                | Result.Error failure -> (decls, failure :: failures))
            ([], [])
        |> fun (decls, failures) -> (List.rev decls, List.rev failures)
    malformed |> List.iter (fun failure -> addMeasureFailure failure env)
    let references (body: SynType) = measureReferences (MeasureSyntax.Type body)
    let translate (measures: MeasureEnv) (body: SynType) =
        translateDimension { env with Measures = measures } (MeasureSyntax.Type body)
    let rec register (pending: MeasureDecl<SynType> list) (measures: MeasureEnv) : MeasureEnv =
        match pending with
        | [] -> measures
        | _ ->
            match MeasureEnv.registerGroup references translate pending measures with
            | Ok registered -> registered
            | Result.Error failure ->
                addMeasureFailure failure env
                let _, _, at = describeMeasureFailure failure
                let failed, rest = pending |> List.partition (fun decl -> Range.rangeContainsRange decl.Range at)
                match failed with
                | [] -> measures   // the failure lies in no pending declaration: reported; nothing more registers
                | _ -> register rest measures
    { env with Measures = register decls env.Measures }

/// Check if a type definition has the [<RequireQualifiedAccess>] attribute
/// Per clef-lang-spec: When true, field labels are NOT added to FieldLabels table
let private hasRequireQualifiedAccessAttribute (attrs: SynAttributes) : bool =
    attrs |> List.exists (fun attrList ->
        attrList.Attributes |> List.exists (fun attr ->
            match attr.TypeName.LongIdent with
            | [id] -> id.idText = "RequireQualifiedAccess" || id.idText = "RequireQualifiedAccessAttribute"
            | _ -> false
        )
    )

let private checkModuleAttributes (attrs: SynAttributes) (at: range) (env: TypeEnv) =
    let hasAutoOpen =
        attrs |> List.exists (fun group -> group.Attributes |> List.exists (fun attr ->
            attr.TypeName.LongIdent |> List.tryLast
            |> Option.exists (fun id -> id.idText = "AutoOpen" || id.idText = "AutoOpenAttribute")))
    if hasAutoOpen then
        addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct at
            "Clef does not support AutoOpen. Import the module explicitly with 'open'." env

//-------------------------------------------------------------------------
// Same-module callable dependency discovery (clef #211).
// Namespaces and Modules (spec, normative): mutual references between values
// within a module are resolved by CCS's syntactic dependency analysis, not by
// recursion keywords. A declaration group is settled by the checked callable
// group when its members form a genuine cycle in that relation - a mutual pair,
// or a binding whose own name is the callee of a call in its right side. Every
// other binding keeps its ordinary sequential settlement.
//-------------------------------------------------------------------------

/// The right side of a source binding, read syntactically.
let private bindingRhs (binding: SynBinding) : SynExpr =
    let (SynBinding(_, _, _, _, _, _, _, _, _, rhs, _, _, _)) = binding
    rhs

/// A pattern both introduces local names and reads constructor or literal heads.
let rec private patternNames (pattern: SynPat) : string list * string list list =
    let collect patterns =
        patterns |> List.fold (fun (names, heads) child ->
            let introduced, referenced = patternNames child
            names @ introduced, heads @ referenced) ([], [])
    let fieldPatterns fields = fields |> List.map (fun (NamePatPairField(pat = pat)) -> pat)
    match pattern with
    | SynPat.Named(SynIdent(ident, _), _, _, _) -> [ident.idText], []
    | SynPat.LongIdent(SynLongIdent(idents, _, _), _, _, argPats, _, _) ->
        match Patterns.patternHeadReference idents argPats with
        | None -> idents |> List.map (fun ident -> ident.idText), []
        | Some head ->
            let names, heads =
                match argPats with
                | SynArgPats.Pats pats -> collect pats
                | SynArgPats.NamePatPairs(fields, _, _) -> collect (fieldPatterns fields)
            names, head :: heads
    | SynPat.Tuple(_, patterns, _, _) | SynPat.ArrayOrList(_, patterns, _) | SynPat.Ands(patterns, _) -> collect patterns
    | SynPat.Paren(inner, _) | SynPat.Typed(inner, _, _) | SynPat.Attrib(inner, _, _) -> patternNames inner
    | SynPat.Or(lhs, rhs, _, _) | SynPat.ListCons(lhs, rhs, _, _) | SynPat.As(lhs, rhs, _) -> collect [lhs; rhs]
    | SynPat.Record(fields, _) -> collect (fieldPatterns fields)
    | SynPat.OptionalVal(ident, _) -> [ident.idText], []
    | _ -> [], []

type private BindingReference =
    | ExpressionName of string list
    | PatternHead of string list

let rec private simplePatNames (pats: SynSimplePat) : string list =
    match pats with
    | SynSimplePat.Id(ident, _, _, _, _, _) -> [ident.idText]
    | SynSimplePat.Typed(inner, _, _) -> simplePatNames inner
    | SynSimplePat.Attrib(inner, _, _) -> simplePatNames inner

/// Names the head pattern's own parameters bind. They are closer binders than the
/// declaration group, so a formal named like a sibling never becomes a group edge.
let private bindingPatternUses (binding: SynBinding) =
    let (SynBinding(_, _, _, _, _, _, _, headPat, _, _, _, _, _)) = binding
    match headPat with
    | SynPat.LongIdent(_, _, _, argPats, _, _) ->
        let names, references = argPats.Patterns |> List.map patternNames |> List.unzip
        List.concat names, List.concat references
    | _ -> [], snd (patternNames headPat)

let private patternTargets bound heads =
    heads |> List.choose (function
        | [name] when Set.contains name bound -> None
        | head -> Some (PatternHead head)) |> Set.ofList

/// Bare names a right side calls. Only a name in a callee position is a callable
/// dependency; a name bound by a closer binder is not a reference to the sibling.
/// Forms the traversal does not read contribute no callable edge, so such a
/// binding keeps its sequential settlement rather than being grouped on a guess.
let rec private moduleBindingReferences includeValues (bound: Set<string>) (expr: SynExpr) : Set<BindingReference> =
    let bareName (ident: Ident) =
        if Set.contains ident.idText bound then Set.empty else Set.singleton (ExpressionName [ident.idText])
    let rec calleeHead callee =
        match callee with
        | SynExpr.Ident ident -> bareName ident
        | SynExpr.LongIdent(longDotId = path) ->
            match path.LongIdent with
            | [ident] -> bareName ident
            | _ -> Set.empty
        | SynExpr.Paren(expr = inner) | SynExpr.TypeApp(expr = inner) -> calleeHead inner
        | SynExpr.App(funcExpr = inner) -> calleeHead inner
        | _ -> Set.empty
    let visit inner = moduleBindingReferences includeValues bound inner
    let visitWith innerBound inner = moduleBindingReferences includeValues innerBound inner
    let valuePath path =
        match path with
        | [] -> Set.empty
        | [ident] -> bareName ident
        | first :: _ when not (Set.contains first.idText bound) ->
            path |> List.map (fun (ident: Ident) -> ident.idText) |> ExpressionName |> Set.singleton
        | _ -> Set.empty
    let union = Set.union
    let patternPrerequisites bound heads =
        if includeValues then patternTargets bound heads else Set.empty
    let clauseTargets (SynMatchClause(pat = pat; whenExpr = guard; resultExpr = result)) =
        let names, heads = patternNames pat
        let clauseBound = bound |> Set.union (Set.ofList names)
        let guardTargets = match guard with Some g -> visitWith clauseBound g | None -> Set.empty
        patternPrerequisites bound heads |> union guardTargets |> union (visitWith clauseBound result)
    match expr with
    | SynExpr.Ident ident when includeValues -> bareName ident
    | SynExpr.LongIdent(longDotId = path) when includeValues -> valuePath path.LongIdent
    | SynExpr.Paren(expr = inner) | SynExpr.TypeApp(expr = inner) -> visit inner
    | SynExpr.App(funcExpr = callee; argExpr = argument) ->
        calleeHead callee |> union (visit callee) |> union (visit argument)
    | SynExpr.Lambda(args = args; body = body) ->
        match args with
        | SynSimplePats.SimplePats(pats = pats) ->
            visitWith (bound |> Set.union (pats |> List.collect simplePatNames |> Set.ofList)) body
    | SynExpr.LetOrUse(letOrUse) ->
        let declare scope binding =
            Bindings.sourceBindingNames binding
            |> List.fold (fun visible (name, _, _) -> Set.add name visible) scope
        let bodyScope = List.fold declare bound letOrUse.Bindings
        let rhsScope = if letOrUse.IsRecursive then bodyScope else bound
        let bindingTargets =
            letOrUse.Bindings |> List.fold (fun targets binding ->
                let formals, heads = bindingPatternUses binding
                targets
                |> union (patternPrerequisites rhsScope heads)
                |> union (visitWith (Set.union rhsScope (Set.ofList formals)) (bindingRhs binding))) Set.empty
        union bindingTargets (visitWith bodyScope letOrUse.Body)
    | SynExpr.Match(expr = scrutinee; clauses = clauses) ->
        clauses |> List.fold (fun acc clause -> union acc (clauseTargets clause)) (visit scrutinee)
    | SynExpr.MatchLambda(matchClauses = clauses) ->
        clauses |> List.fold (fun acc clause -> union acc (clauseTargets clause)) Set.empty
    | SynExpr.TryWith(tryExpr = tryExpr; withCases = cases) ->
        visit tryExpr |> union (cases |> List.fold (fun acc clause -> union acc (clauseTargets clause)) Set.empty)
    | SynExpr.TryFinally(tryExpr = tryExpr; finallyExpr = finallyExpr) ->
        union (visit tryExpr) (visit finallyExpr)
    | SynExpr.IfThenElse(ifExpr = ifExpr; thenExpr = thenExpr; elseExpr = elseExpr) ->
        [ ifExpr; thenExpr ] |> List.fold (fun acc e -> union acc (visit e)) Set.empty
        |> (fun acc -> match elseExpr with Some e -> union acc (visit e) | None -> acc)
    | SynExpr.Sequential(expr1 = first; expr2 = second) ->
        union (visit first) (visit second)
    | SynExpr.Tuple(exprs = exprs) | SynExpr.ArrayOrList(exprs = exprs) ->
        exprs |> List.fold (fun acc e -> union acc (visit e)) Set.empty
    | SynExpr.ArrayOrListComputed(expr = body) -> visit body
    | SynExpr.Record(baseInfo = baseInfo; copyInfo = copy; recordFields = fields) ->
        let sourced =
            match baseInfo, copy with
            | Some (_, e, _, _, _), _ | _, Some (e, _) -> visit e
            | _ -> Set.empty
        fields |> List.fold (fun acc (SynExprRecordField(expr = e)) ->
            match e with Some inner -> union acc (visit inner) | None -> acc) sourced
    | SynExpr.AnonRecd(copyInfo = copy; recordFields = fields) ->
        let sourced = match copy with Some (e, _) -> visit e | None -> Set.empty
        fields |> List.fold (fun acc (_, _, e) -> union acc (visit e)) sourced
    | SynExpr.InterpolatedString(parts, _, _) ->
        parts |> List.fold (fun acc part ->
            match part with
            | SynInterpolatedStringPart.FillExpr(inner, _) -> union acc (visit inner)
            | _ -> acc) Set.empty
    | SynExpr.While(whileExpr = guard; doExpr = body) -> union (visit guard) (visit body)
    | SynExpr.For(ident = loopIdent; identBody = fromExpr; toBody = toExpr; doBody = bodyExpr) ->
        let loopBound = bound |> Set.union (Set.ofList [loopIdent.idText])
        union (visit fromExpr) (union (visit toExpr) (visitWith loopBound bodyExpr))
    | SynExpr.ForEach(pat = elementPat; enumExpr = enumExpr; bodyExpr = bodyExpr) ->
        let names, heads = patternNames elementPat
        patternPrerequisites bound heads |> union (visit enumExpr)
        |> union (visitWith (bound |> Set.union (Set.ofList names)) bodyExpr)
    | SynExpr.ComputationExpr(expr = body) | SynExpr.Lazy(expr = body) | SynExpr.Eager(expr = body)
    | SynExpr.Typed(expr = body) | SynExpr.Do(expr = body) | SynExpr.Assert(expr = body) -> visit body
    | SynExpr.IndexRange(expr1 = first; expr2 = second) ->
        [ first; second ] |> List.fold (fun acc e -> match e with Some inner -> union acc (visit inner) | None -> acc) Set.empty
    | SynExpr.IndexFromEnd(body, _) -> visit body
    | SynExpr.DotGet(body, _, _, _) -> visit body
    | SynExpr.DotIndexedGet(body, indices, _, _) ->
        union (visit body) (visit indices)
    | SynExpr.DotIndexedSet(body, indices, value, _, _, _)
    | SynExpr.DotNamedIndexedPropertySet(body, _, indices, value, _) ->
        union (visit body) (union (visit indices) (visit value))
    | SynExpr.Set(target, value, _) | SynExpr.DotSet(target, _, value, _) ->
        union (visit target) (visit value)
    | SynExpr.LongIdentSet(SynLongIdent(path, _, _), value, _) ->
        union (if includeValues then valuePath path else Set.empty) (visit value)
    | SynExpr.Quote(_, _, inner, _, _) | SynExpr.AddressOf(_, inner, _, _)
    | SynExpr.InferredUpcast(inner, _) | SynExpr.InferredDowncast(inner, _)
    | SynExpr.YieldOrReturn(_, inner, _, _) | SynExpr.YieldOrReturnFrom(_, inner, _, _)
    | SynExpr.DoBang(inner, _, _) | SynExpr.DebugPoint(_, _, inner)
    | SynExpr.FromParseError(inner, _) | SynExpr.DiscardAfterMissingQualificationAfterDot(inner, _, _) -> visit inner
    | SynExpr.SequentialOrImplicitYield(_, first, second, _, _) -> union (visit first) (visit second)
    | SynExpr.TraitCall(_, _, inner, _) -> visit inner
    | SynExpr.New(_, _, body, _) | SynExpr.Downcast(body, _, _) | SynExpr.Upcast(body, _, _) | SynExpr.TypeTest(body, _, _) -> visit body
    | _ -> Set.empty

/// Maximal mutually reachable components of a syntactic relation (Kosaraju).
let private stronglyConnectedComponents (vertexCount: int) (adjacency: int -> int list) : int list list =
    let vertices = [0 .. vertexCount - 1]
    let reverse =
        vertices |> List.fold (fun incoming source ->
            adjacency source |> List.fold (fun edges target ->
                edges |> Map.change target (fun sources -> Some (source :: Option.defaultValue [] sources))) incoming) Map.empty

    let rec finish (visited, order) vertex =
        if Set.contains vertex visited then visited, order
        else
            let visited, order = adjacency vertex |> List.fold finish (Set.add vertex visited, order)
            visited, vertex :: order
    let _, finishOrder = vertices |> List.fold finish (Set.empty, [])

    let rec collect (assigned, group) = function
        | [] -> assigned, group
        | vertex :: rest when Set.contains vertex assigned -> collect (assigned, group) rest
        | vertex :: rest ->
            let predecessors = Map.tryFind vertex reverse |> Option.defaultValue []
            collect (Set.add vertex assigned, vertex :: group) (predecessors @ rest)
    // finish already prepends a vertex after its descendants, giving decreasing finish order.
    let _, groups =
        finishOrder |> List.fold (fun (assigned, groups) vertex ->
            if Set.contains vertex assigned then assigned, groups
            else
                let assigned, group = collect (assigned, []) [vertex]
                assigned, group :: groups) (Set.empty, [])
    List.rev groups

/// A declaration settles as a callable group member only when it declares exactly
/// one name and is itself callable; a tuple or discard head has no group identity
/// and a mutable cell is not a callable settlement member.
let private isCallableGroupMember (binding: SynBinding) : bool =
    let (SynBinding(_, _, _, isMutable, _, _, _, headPat, _, rhs, _, _, _)) = binding
    if isMutable then false
    else
        match Bindings.sourceBindingNames binding with
        | [_, _, _] ->
            match headPat with
            | SynPat.LongIdent(_, _, _, argPats, _, _) -> argPats.Patterns |> List.length > 0
            | _ -> match rhs with SynExpr.Lambda _ -> true | _ -> false
        | _ -> false

/// Earlier peers occupy their ordinary lexical slot. A forward or self edge
/// requires that the written bare call has no ordinary resolution.
let private implicitPeerVisible (initial: TypeEnv) memberOrdinal peerOrdinal name =
    if peerOrdinal < memberOrdinal then not (Identity.isReservedBareUse name)
    else Identity.canConsiderForwardBarePeer name initial

/// Checked components of one lexical run of ordinary declarations. A name with
/// multiple declarations or an already visible binding does not justify a forward edge.
let private callableComponents peerVisible (bindings: SynBinding array) : int list list =
    let slots =
        bindings |> Array.mapi (fun index binding ->
            Bindings.sourceBindingNames binding |> List.map (fun (name, _, _) -> name, index))
        |> Array.toList |> List.concat |> List.groupBy fst |> Map.ofList
    let eligible = bindings |> Array.map isCallableGroupMember
    let adjacency =
        bindings |> Array.mapi (fun index binding ->
            if eligible.[index] then
                moduleBindingReferences false (Set.ofList (fst (bindingPatternUses binding))) (bindingRhs binding)
                |> Seq.choose (function
                    | ExpressionName [name] ->
                        match Map.tryFind name slots with
                        | Some [(_, target)] when eligible.[target] && peerVisible index target name -> Some target
                        | _ -> None
                    | _ -> None)
                |> Seq.toList
            else [])
    stronglyConnectedComponents bindings.Length (fun index -> adjacency.[index])
    |> List.filter (function
        | [only] -> List.contains only adjacency.[only]
        | group -> List.length group > 1)
    |> List.map List.sort

let private moduleBindingNames (ctx: ModuleContext) simpleName =
    match ctx.Path with
    | [] -> [simpleName]  // No module path - just the simple name
    | path ->
        // Compute all suffix paths from the module path
        let rec allSuffixes = function
            | [] -> [[]]
            | x :: xs -> (x :: xs) :: allSuffixes xs
        path
        |> allSuffixes
        |> List.map (fun modPath ->
            match modPath with
            | [] -> simpleName
            | _ -> (modPath |> String.concat ".") + "." + simpleName)

// Enter what a checked module binding declares, under every module-path suffix. The
// binding node's own name carries `nameType` (its generalized scheme); tuple components
// are ordinary module values at their own Binding nodes; a discard declares nothing.
let private declareModuleBinding ctx (checkedBinding: Bindings.CheckedBinding) (nameType: NativeType) env =
    let node = checkedBinding.Node
    match checkedBinding.Declares with
    | Bindings.Declared.Nothing -> env
    | Bindings.Declared.Components components ->
        components |> List.fold (fun env (name, (declared: SemanticNode)) ->
            moduleBindingNames ctx name |> List.fold (fun env qname ->
                addBinding qname declared.Type checkedBinding.IsMutable (Some declared.Id) true env) env) env
    | Bindings.Declared.Name name ->
        moduleBindingNames ctx name |> List.fold (fun env qname ->
            match checkedBinding.InlineBody, checkedBinding.Literal with
            | Some inlineBody, _ -> addInlineBinding qname nameType (Some node.Id) inlineBody env
            | None, Some litVal -> addLiteralBinding qname nameType (Some node.Id) litVal env
            | None, None -> addBinding qname nameType checkedBinding.IsMutable (Some node.Id) true env) env


type private RecursiveModuleBinding =
    { Source: SynBinding
      Head: Bindings.BindingHead
      Placeholder: NativeType
      Range: SourceRange
      Node: SemanticNode }

let private reserveRecursiveModuleBinding (env: TypeEnv) (builder: NodeBuilder) groupRange binding =
    let head = Bindings.getRecursiveBindingHead env binding
    let (SynBinding(_, _, _, isMutable, attrs, _, _, _, _, _, bindingRange, _, _)) = binding
    let memberRange = groupRange |> Option.defaultWith (fun () -> rangeToSourceRange bindingRange)
    let placeholder = freshTypeVar memberRange
    let root =
        if hasEntryPointAttribute attrs then Some DeclRoot.EntryPoint
        elif hasHardwareModuleAttribute attrs then Some DeclRoot.HardwareModule
        elif hasKernelModuleAttribute attrs then Some DeclRoot.KernelModule
        else None
    let node = builder.Create(
        SemanticKind.Binding(Bindings.bindingNodeName head, isMutable, true, root),
        placeholder, memberRange, children = [])
    { Source = binding; Head = head; Placeholder = placeholder; Range = memberRange; Node = node }

/// Peer placeholders are local to an SCC member's RHS. The ordinary declaration
/// fold still introduces names at their original source positions.
let private checkRecursiveModuleBinding (env: TypeEnv) builder ctx implicitOrdinal peers memberBinding =
    let rhsEnv =
        peers |> List.fold (fun current (ordinal, peer) ->
            match peer.Head with
            | Bindings.BindingHead.Named name ->
                match implicitOrdinal with
                | Some sourceOrdinal when ordinal >= sourceOrdinal ->
                    let canonicalName = String.concat "." (ctx.Path @ [name])
                    [name; canonicalName] |> List.distinct |> List.fold (fun scope spelling ->
                        addImplicitPeerBinding spelling peer.Placeholder peer.Node.Id scope) current
                | _ ->
                    moduleBindingNames ctx name |> List.fold (fun scope qualifiedName ->
                        addBinding qualifiedName peer.Placeholder false (Some peer.Node.Id) true scope) current
            | _ -> current) env
    let checkedBinding =
        Bindings.checkBinding checkExpr rhsEnv builder memberBinding.Source memberBinding.Head (Some memberBinding.Node)
    Bindings.recordSourceBinding false builder memberBinding.Source checkedBinding.Node
        (checkedBinding.InlineBody.IsSome || checkedBinding.Literal.IsSome)
    recordModuleDeclaration ctx env builder memberBinding.Source checkedBinding
    addConstraint (Constraint.Equals(memberBinding.Placeholder, checkedBinding.Node.Type, memberBinding.Range)) env
    checkedBinding

let private generalizeRecursiveModuleBinding captureEnv builder (binding: Bindings.CheckedBinding) =
    let node = Bindings.generalizeRecursiveBinding captureEnv builder binding.Node
    { binding with Node = node; Literal = None; IsMutable = false }, node.Type

let private checkOrdinaryModuleBinding (env: TypeEnv) builder ctx binding =
    let checkedBinding = Bindings.checkBinding checkExpr env builder binding (Bindings.getBindingHead env binding) None
    let node = checkedBinding.Node
    Bindings.recordSourceBinding false builder binding node
        (checkedBinding.InlineBody.IsSome || checkedBinding.Literal.IsSome)
    recordModuleDeclaration ctx env builder binding checkedBinding
    let scheme = generalizeTopLevelFunction builder env node checkedBinding.InlineBody.IsSome
    checkedBinding, scheme

let private declareCheckedBindings ctx env bindings =
    bindings |> List.fold (fun current (binding, scheme) -> declareModuleBinding ctx binding scheme current) env

let private checkedBindingNodes (bindings: (Bindings.CheckedBinding * NativeType) list) =
    bindings |> List.map (fun (binding, _) -> binding.Node)

/// Resolve ordinary prerequisites at the source ordinal using the same precedence
/// as the checked identifier or pattern. The initial environment can satisfy a
/// lookup without adding an edge to another declaration in this run.
let private moduleBindingPrerequisites (ctx: ModuleContext) (env: TypeEnv) (bindings: SynBinding array) =
    let slots =
        bindings |> Array.mapi (fun index binding ->
            Bindings.sourceBindingNames binding |> List.collect (fun (name, _, _) ->
                moduleBindingNames ctx name |> List.map (fun alias -> alias, index)))
        |> Array.toList |> List.concat |> List.groupBy fst |> Map.ofList
    let before ordinal name =
        Map.tryFind name slots
        |> Option.bind (List.tryFindBack (fun (_, index) -> index < ordinal))
        |> Option.map snd
    let isLiteral =
        bindings |> Array.map (fun (SynBinding(_, _, _, _, attrs, _, _, _, _, _, _, _, _)) ->
            hasLiteralAttribute attrs)
    bindings |> Array.mapi (fun ordinal binding ->
        let lookup name =
            let findOrdinary candidate =
                match before ordinal candidate with
                | Some index -> Some (Some index, isLiteral.[index])
                | None ->
                    env.Resolution.BaseResolver candidate
                    |> Option.map (fun resolved -> None, resolved.NativeLiteral.IsSome)
            NameResolution.resolveFrom findOrdinary name env.Resolution
        let formals, heads = bindingPatternUses binding
        moduleBindingReferences true (Set.ofList formals) (bindingRhs binding)
        |> Set.union (patternTargets Set.empty heads)
        |> Seq.choose (fun reference ->
            let parts = match reference with ExpressionName parts | PatternHead parts -> parts
            match lookup (String.concat "." parts), reference with
            | Some (index, _), _ -> index
            | None, PatternHead _ -> None
            | None, ExpressionName _ ->
                NameResolution.tryResolveReceiver (fun prefix -> lookup prefix |> Option.filter (snd >> not)) parts
                |> Option.bind (fun ((index, _), _, _) -> index))
        |> Set.ofSeq)

/// Place each callable component after its external prerequisites and before
/// ordinary consumers, keeping unconstrained jobs in source order.
let private moduleBindingOrder (jobs: int list array) (prerequisites: Set<int> array) =
    let jobOf =
        jobs |> Array.indexed |> Array.toList |> List.collect (fun (job, ordinals) ->
            ordinals |> List.map (fun ordinal -> ordinal, job)) |> Map.ofList
    let dependencies =
        jobs |> Array.mapi (fun job ordinals ->
            ordinals |> List.map (fun ordinal -> prerequisites.[ordinal]) |> Set.unionMany
            |> Set.map (fun ordinal -> jobOf.[ordinal]) |> Set.remove job)
    let rec visit active (visited, ordered) job =
        if Set.contains job active then None
        elif Set.contains job visited then Some (visited, ordered)
        else
            let active = Set.add job active
            dependencies.[job]
            |> Set.fold (fun progress prerequisite -> progress |> Option.bind (fun state -> visit active state prerequisite)) (Some (visited, ordered))
            |> Option.map (fun (settled, result) -> Set.add job settled, job :: result)
    [0 .. jobs.Length - 1]
    |> List.fold (fun progress job -> progress |> Option.bind (fun state -> visit Set.empty state job)) (Some (Set.empty, []))
    |> Option.map (fun (_, ordered) -> List.rev ordered |> List.map (fun job -> jobs.[job]))

/// Check a single module declaration, returning updated environment and nodes
/// Environment threading is critical so that later declarations can see earlier bindings
let rec private checkModuleDecl (env: TypeEnv) (builder: NodeBuilder) (ctx: ModuleContext)
    (decl: SynModuleDecl) : TypeEnv * SemanticNode list =
    match decl with
    | SynModuleDecl.Let(isRec, bindings, bindingRange, _) ->
        if isRec then
            let groupRange = Some (rangeToSourceRange bindingRange)
            let reserved = List.map (reserveRecursiveModuleBinding env builder groupRange) bindings
            let peers = List.indexed reserved
            let bindingResult = reserved |> List.map (checkRecursiveModuleBinding env builder ctx None peers)
            let settled = List.map (generalizeRecursiveModuleBinding env builder) bindingResult
            declareCheckedBindings ctx env settled, checkedBindingNodes settled
        else
            let finalEnv, nodes =
                bindings |> List.fold (fun (current, nodes) binding ->
                    let bindingResult, scheme = checkOrdinaryModuleBinding current builder ctx binding
                    declareModuleBinding ctx bindingResult scheme current, bindingResult.Node :: nodes) (env, [])
            finalEnv, List.rev nodes

    | SynModuleDecl.Expr(expr, _) ->
        // Module-level expression (e.g., do expr)
        (env, [checkExpr env builder expr])

    | SynModuleDecl.Types(typeDefns, _) ->
        // Type definitions - process each and potentially update environment

        // Keep lexical shorthand inside this declaration scope. Only canonical paths escape
        // its boundary; retain the existing primary TypeCon name used by graph consumers.
        let typeNameSuffixesOf (simpleTypeName: string) : string list =
            let localNames =
                match ctx.Path with
                | [] | [_] -> [simpleTypeName]
                | _ :: rest ->
                    let rec allSuffixes = function
                        | [] -> [[]]
                        | x :: xs -> (x :: xs) :: allSuffixes xs
                    rest |> allSuffixes |> List.map (fun path -> String.concat "." (path @ [simpleTypeName]))
            (localNames @ [String.concat "." (ctx.Path @ [simpleTypeName])]) |> List.distinct

        // `[<Measure>] type` declarations of the group register into the measure environment and
        // produce no type node (design a.3; sequence CS-4); the remaining members are checked
        // against the grown environment, so an abbreviation `type metres = float<m>` beside its
        // measure resolves.
        let measureDefns, typeDefns =
            typeDefns
            |> List.partition (fun (SynTypeDefn(SynComponentInfo(attrs, _, _, _, _, _, _, _), _, _, _, _, _)) ->
                hasMeasureAttribute attrs)
        let env = registerMeasureDeclarations ctx env measureDefns

        // Recursive types: a member of this group may mention itself or a later member in a case
        // payload or a field (`Node = Leaf of int | Branch of Node`; `Field = { Type: T } and
        // T = P of string | S of Field array`). Resolving those names needs the group's type
        // constructors registered before any member's fields are resolved, so every union and
        // record member is registered twice: first as a placeholder (Opaque layout: a reference
        // to it counts as one word in the layout estimates), then, once its fields have resolved
        // against the placeholders, as its final constructor. The fold below reuses these final
        // constructors, so every reference to a group member carries the same TypeConRef.
        // Each declaration owns parameter identities shared by its fields, constructor and aliases.
        let declarationScopes =
            typeDefns |> List.map (fun (SynTypeDefn(SynComponentInfo(_, declarations, _, longId, _, _, _, _), _, _, _, _, _)) ->
                let name = longId |> List.map (fun ident -> ident.idText) |> String.concat "."
                name, withDeclaredTypeParameters declarations env)
            |> Map.ofList
        let declarationEnv name (current: TypeEnv) =
            let scoped, _ = declarationScopes.[name]
            { current with TypeParameters = scoped.TypeParameters; MeasureScope = scoped.MeasureScope }
        let withParameterKinds name (constructor: TypeConRef) =
            let _, parameters = declarationScopes.[name]
            { constructor with ParamKinds = parameters |> List.map (fun parameter -> parameter.Kind) }

        let groupMembers =
            typeDefns |> List.choose (fun typeDef ->
                let (SynTypeDefn(typeInfo, typeRepr, _, _, _, _)) = typeDef
                let (SynComponentInfo(_, typars, _, longId, _, _, _, _)) = typeInfo
                let simpleTypeName = longId |> List.map (fun id -> id.idText) |> String.concat "."
                let arity = match typars with Some tp -> tp.TyparDecls.Length | None -> 0
                match typeRepr with
                | SynTypeDefnRepr.Simple(SynTypeDefnSimpleRepr.Union(_, cases, _), _) ->
                    Some (Choice1Of2 (simpleTypeName, arity, cases))
                | SynTypeDefnRepr.Simple(SynTypeDefnSimpleRepr.Record(_, fields, _), _) ->
                    Some (Choice2Of2 (simpleTypeName, arity, fields))
                | _ -> None)
        let placeholderEnv =
            groupMembers |> List.fold (fun e m ->
                let (simpleName, tycon) =
                    match m with
                    | Choice1Of2 (simpleName, arity, cases) ->
                        (simpleName, mkUnionTypeConRef (List.head (typeNameSuffixesOf simpleName)) arity TypeLayout.Opaque (List.length cases))
                    | Choice2Of2 (simpleName, arity, fields) ->
                        (simpleName, mkRecordTypeConRef (List.head (typeNameSuffixesOf simpleName)) ctx.Path arity TypeLayout.Opaque (List.length fields))
                let tycon = withParameterKinds simpleName tycon
                typeNameSuffixesOf simpleName |> List.fold (fun e n -> addTypeDef n tycon e) e) env
        let groupTycons : Map<string, TypeConRef> =
            groupMembers |> List.map (fun m ->
                match m with
                | Choice1Of2 (simpleName, arity, cases) ->
                    let typeName = List.head (typeNameSuffixesOf simpleName)
                    // The layout is the union's identity; its tag and payload slot are settled at
                    // saturation (Placement), where the platform's representations are known.
                    (typeName, mkUnionTypeConRef typeName arity TypeLayout.Union (List.length cases) |> withParameterKinds simpleName)
                | Choice2Of2 (simpleName, arity, fields) ->
                    let typeName = List.head (typeNameSuffixesOf simpleName)
                    let fieldInfosWithPins =
                        fields |> List.choose (fun (SynField(fieldAttrs, _, idOpt, fieldType, _, _, _, _, _)) ->
                            idOpt |> Option.map (fun ident ->
                                (ident.idText, resolveSynType (declarationEnv simpleName placeholderEnv) fieldType, extractFieldPinNames fieldAttrs)))
                    let fieldInfos = fieldInfosWithPins |> List.map (fun (n, t, _) -> (n, t))
                    let pinAttrs =
                        fieldInfosWithPins
                        |> List.choose (fun (n, _, pins) -> if List.isEmpty pins then None else Some (n, pins))
                        |> Map.ofList
                    let layout = TypeLayout.Record
                    let tycon =
                        if Map.isEmpty pinAttrs then mkRecordTypeConRef typeName ctx.Path arity layout (List.length fieldInfos)
                        else mkRecordTypeConRefWithPins typeName ctx.Path arity layout (List.length fieldInfos) pinAttrs
                    (typeName, withParameterKinds simpleName tycon))
            |> Map.ofList
        let preEnv =
            groupMembers |> List.fold (fun e m ->
                let simpleName = match m with Choice1Of2 (n, _, _) | Choice2Of2 (n, _, _) -> n
                let tycon = groupTycons.[List.head (typeNameSuffixesOf simpleName)]
                typeNameSuffixesOf simpleName |> List.fold (fun e n -> addTypeDef n tycon e) e) env

        // Process each type definition, threading environment for abbreviations
        let (finalEnv, nodes) =
            typeDefns |> List.fold (fun (accEnv, accNodes) typeDef ->
                let (SynTypeDefn(typeInfo, typeRepr, members, _implicitCtor, typeRange, _trivia)) = typeDef
                let range = rangeToSourceRange typeRange

                // Extract type name from SynComponentInfo
                let simpleTypeName =
                    let (SynComponentInfo(_, _, _, longId, _, _, _, _)) = typeInfo
                    longId |> List.map (fun id -> id.idText) |> String.concat "."

                // Type augmentation members are never checked or elaborated; they are refused
                // here rather than dropped, which left each use to fail far from its cause.
                if not members.IsEmpty then
                    addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct typeRange
                        $"CCS source checking did not settle an elaboration for the members of type '{simpleTypeName}': type members have no native elaboration." accEnv

                // A type form with no native elaboration is refused at its declaration; it is
                // never registered with an invented layout or an empty body.
                let refuseTypeForm (form: string) =
                    addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct typeRange
                        $"CCS source checking did not settle a representation for {form} '{simpleTypeName}': it has no native elaboration." accEnv
                    (accEnv, accNodes)
                
                let typeNameSuffixes = typeNameSuffixesOf simpleTypeName
                
                // Primary name for semantic graph node (use most qualified)
                let typeName = List.head typeNameSuffixes

                let typeEnv = declarationEnv simpleTypeName accEnv
                let _, typeParameters = declarationScopes.[simpleTypeName]
                let typeArguments = typeParameters |> List.map typeParameterArgument

                // Check if this is a type abbreviation
                match typeRepr with
                | SynTypeDefnRepr.Simple(SynTypeDefnSimpleRepr.TypeAbbrev(_detail, rhsType, _), _) ->
                    // Type abbreviation like `type I32 = int32`
                    // Resolve the target type using the current environment
                    let targetTy = resolveSynType typeEnv rhsType
                    let targetTy = if typeParameters.IsEmpty then targetTy else NativeType.TForall(typeParameters, targetTy)
                    // Register lexical aliases and the canonical export path
                    let updatedEnv = 
                        typeNameSuffixes 
                        |> List.fold (fun env name -> addTypeAbbrev name targetTy env) accEnv

                    // Create a TypeDef node for the abbreviation
                    let node = builder.Create(
                        SemanticKind.TypeDef(typeName, TypeDefKind.AbbreviationDef targetTy, []),
                        targetTy,
                        range
                    )
                    (updatedEnv, node :: accNodes)

                | SynTypeDefnRepr.Simple(SynTypeDefnSimpleRepr.Union(_, cases, _), _) ->
                    // Discriminated union - FIRST CLASS F# SUPPORT
                    // Extract type parameters from SynComponentInfo
                    let (SynComponentInfo(_, typars, _, _, _, _, _, _)) = typeInfo
                    let arity = match typars with Some tp -> tp.TyparDecls.Length | None -> 0

                    // Process union cases to extract case info
                    // Each case is: CaseName of field1: type1 * field2: type2 * ...
                    // Format for TypeDefKind.UnionDef: (caseName, [(fieldNameOpt, fieldType), ...])
                    let caseInfos =
                        cases |> List.map (fun synCase ->
                            match synCase with
                            | SynUnionCase(_, SynIdent(caseIdent, _), caseKind, _, _, _, _) ->
                                let caseName = caseIdent.idText
                                let fields : (string option * NativeType) list =
                                    match caseKind with
                                    | SynUnionCaseKind.Fields synFields ->
                                        synFields |> List.map (fun synField ->
                                            match synField with
                                            | SynField(_, _, idOpt, fieldType, _, _, _, _, _) ->
                                                let fieldName = idOpt |> Option.map (fun id -> id.idText)
                                                let fieldTy = resolveSynType typeEnv fieldType
                                                (fieldName, fieldTy)
                                        )
                                    | SynUnionCaseKind.FullType(synType, _) ->
                                        // A full-type case signature is never read as one field of
                                        // the whole signature type.
                                        let message =
                                            $"CCS source checking did not settle the fields of union case '{caseName}': a full-type case signature has no native elaboration; declare its fields with 'of'."
                                        addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct synType.Range message accEnv
                                        [(None, NativeType.TError message)]
                                (caseName, fields)
                        )

                    // The union's layout is its identity (tag, then the payload slot of the widest
                    // case); the bytes are settled at saturation by Placement from the declared
                    // representations (Dimensional_Range_Design.md ruling 2), never estimated here.
                    let layout = TypeLayout.Union

                    // Create TypeConRef for the union type
                    let caseCount = List.length caseInfos
                    let tyCon =
                        match Map.tryFind typeName groupTycons with
                        | Some pre -> pre   // the group's pre-registered constructor (recursive types)
                        | None -> mkUnionTypeConRef typeName arity layout caseCount
                    let unionType = NativeType.TApp(tyCon, typeArguments)

                    // Register type definition under all name suffixes
                    let envWithType =
                        typeNameSuffixes
                        |> List.fold (fun env name -> addTypeDef name tyCon env) accEnv

                    // CRITICAL: Register case constructors as bindings
                    // For `type Number = Int of int | Float of float`:
                    //   Int : int -> Number
                    //   Float : float -> Number
                    // Register case constructors as bindings with UnionCaseInfo
                    // This enables SynExpr.App to detect DU constructor calls and create
                    // SemanticKind.UnionCase nodes instead of regular Application nodes
                    let envWithCases =
                        caseInfos |> List.indexed |> List.fold (fun env (caseIndex, (caseName, fields)) ->
                            let fieldTypes = fields |> List.map snd
                            let constructorType =
                                match fieldTypes with
                                | [] ->
                                    // Nullary case (e.g., None): just the union type
                                    unionType
                                | [singleField] ->
                                    // Single field case (e.g., Int of int): field -> union
                                    NativeType.TFun(singleField, unionType)
                                | multipleFields ->
                                    // Multiple fields (e.g., Ok of int * string): tuple -> union
                                    let tupleType = NativeType.TTuple(multipleFields, false)
                                    NativeType.TFun(tupleType, unionType)
                            let constructorType = if typeParameters.IsEmpty then constructorType else NativeType.TForall(typeParameters, constructorType)
                            // Add constructor binding with case info for proper UnionCase node creation
                            let caseInfo: Clef.Compiler.NativeTypedTree.NameResolution.UnionCaseInfo = {
                                CaseName = caseName
                                UnionType = unionType
                                CaseIndex = caseIndex
                            }
                            // Register case constructor with BOTH simple and qualified names
                            // Simple: "Free" (for open Fidelity.Signal.Types access)
                            // Qualified: "EffectState.Free", "Types.EffectState.Free" (for explicit access)
                            let qualifiedCaseNames =
                                typeNameSuffixes
                                |> List.map (fun typeName -> typeName + "." + caseName)
                            // Register under all qualified names first, then simple name
                            let envWithQualifiedCases =
                                qualifiedCaseNames
                                |> List.fold (fun accEnv qualifiedName ->
                                    addUnionCaseBinding qualifiedName constructorType caseInfo accEnv
                                ) env
                            let (SynComponentInfo(attrs, _, _, _, _, _, _, _)) = typeInfo
                            if hasRequireQualifiedAccessAttribute attrs then envWithQualifiedCases
                            else
                                // Opening the containing module exposes its cases, but never
                                // flattens a child module or a qualified-access union.
                                envWithQualifiedCases
                                |> addUnionCaseBinding (String.concat "." (ctx.Path @ [caseName])) constructorType caseInfo
                                |> addUnionCaseBinding caseName constructorType caseInfo
                        ) envWithType

                    // Create TypeDef node with case metadata for Alex
                    // TypeDefKind.UnionDef expects: (caseName, [(fieldNameOpt, fieldType), ...]) list
                    let node = builder.Create(
                        SemanticKind.TypeDef(typeName, TypeDefKind.UnionDef caseInfos, []),
                        unionType,
                        range
                    )
                    (envWithCases, node :: accNodes)

                | SynTypeDefnRepr.Simple(SynTypeDefnSimpleRepr.Record(_, fields, _), _) ->
                    // Record type
                    // Per clef-lang-spec: Field order determines memory layout
                    // "Fidelity makes ALL memory layout decisions - MLIR/LLVM never determine layout"
                    let (SynComponentInfo(attrs, typars, _, _, _, _, _, _)) = typeInfo
                    let typeArity = match typars with Some tp -> tp.TyparDecls.Length | None -> 0
                    let requireQualifiedAccess = hasRequireQualifiedAccessAttribute attrs
                    
                    // Extract field names, types, and pin attributes from SynField list
                    // Per spec: fields are processed in declaration order (= memory order)
                    let fieldInfosWithPins =
                        fields
                        |> List.choose (fun synField ->
                            match synField with
                            | SynField(fieldAttrs, _, idOpt, fieldType, _, _, _, _, _) ->
                                match idOpt with
                                | Some ident ->
                                    let fieldName = ident.idText
                                    let nativeType = resolveSynType typeEnv fieldType
                                    let pinNames = extractFieldPinNames fieldAttrs
                                    Some (fieldName, nativeType, pinNames)
                                | None ->
                                    // Anonymous field (tuple-style) - skip for now
                                    // Full implementation would handle this case
                                    None
                        )

                    let fieldInfos = fieldInfosWithPins |> List.map (fun (name, ty, _) -> (name, ty))

                    // Build pin attribute map (only non-empty entries)
                    let pinAttrs =
                        fieldInfosWithPins
                        |> List.choose (fun (name, _, pins) ->
                            if List.isEmpty pins then None
                            else Some (name, pins))
                        |> Map.ofList

                    // The record's layout is its identity: field by field in declaration order.
                    // Its offsets and size are settled at saturation by Placement from each
                    // field's selected representation and the declared Pointer width (ruling 2).
                    let layout = TypeLayout.Record

                    // Create TypeConRef with computed layout and pin attributes
                    // Field info is accessed via SemanticGraph.Types lookup (TypeDef node)
                    let tyCon =
                        match Map.tryFind typeName groupTycons with
                        | Some pre -> pre   // the group's pre-registered constructor (recursive types)
                        | None ->
                            if Map.isEmpty pinAttrs then
                                mkRecordTypeConRef typeName ctx.Path typeArity layout (List.length fieldInfos)
                            else
                                mkRecordTypeConRefWithPins typeName ctx.Path typeArity layout (List.length fieldInfos) pinAttrs
                    
                    // Register lexical aliases and the canonical export path
                    let updatedEnv = 
                        typeNameSuffixes 
                        |> List.fold (fun env name -> addTypeDef name tyCon env) accEnv
                    
                    // Create RecordTypeInfo and register in environment
                    // This populates RecordDefs and (unless RequireQualifiedAccess) FieldLabels
                    let recordInfo: RecordTypeInfo = {
                        TypeCon = tyCon
                        TypeParameters = typeParameters
                        MutableFields = fields |> List.choose (fun (SynField(isMutable = isMutable; idOpt = ident)) ->
                            if isMutable then ident |> Option.map (fun name -> name.idText) else None) |> Set.ofList
                        Fields = fieldInfos
                        Module = ctx.Path
                        RequireQualifiedAccess = requireQualifiedAccess
                    }
                    let updatedEnv = addRecordDef recordInfo updatedEnv
                    
                    // Also register the record constructor as a binding
                    // Record constructor takes field values and returns the record type
                    // Use TApp - field information is carried in the TypeDef node (SemanticGraph.Types lookup)
                    // This follows the FCS pattern: TyconRef.Deref for metadata, not embedded in type refs
                    let recordType = NativeType.TApp(tyCon, typeArguments)
                    let updatedEnv = addBinding typeName recordType false None true updatedEnv  // Type constructors are module-level
                    
                    // Create semantic node with field information for downstream consumers
                    let fieldDefs = fieldInfos |> List.map (fun (name, ty) -> (name, ty))
                    let node = builder.Create(
                        SemanticKind.TypeDef(typeName, TypeDefKind.RecordDef fieldDefs, []),
                        recordType,
                        range
                    )
                    let node = builder.SetMetadata(node.Id, "TypeDef.MutableFields", MetadataValue.StringList(Set.toList recordInfo.MutableFields))
                    (updatedEnv, node :: accNodes)

                | SynTypeDefnRepr.Simple(SynTypeDefnSimpleRepr.Enum(_, _), _) ->
                    // An enum was registered with an invented 4-byte layout and no cases.
                    refuseTypeForm "enum"

                | SynTypeDefnRepr.ObjectModel(_, _, _) ->
                    // A class, struct or interface was registered with an invented layout and
                    // its members dropped.
                    refuseTypeForm "class, struct or interface"

                | _ ->
                    // Delegates and the other type forms were registered as a unit-typed class.
                    refuseTypeForm "type"
            ) (preEnv, [])

        (finalEnv, List.rev nodes)

    | SynModuleDecl.NestedModule(moduleInfo, isRecursive, nestedDecls, _isContinued, moduleRange, _trivia) ->
        // Nested module - create ModuleDef node wrapping its contents
        let range = rangeToSourceRange moduleRange

        // Extract module name from moduleInfo
        let (SynComponentInfo(attrs, _, _, longId, _, _, accessibility, _)) = moduleInfo
        let moduleParts = longId |> List.map (fun id -> id.idText)
        let moduleName = String.concat "." moduleParts
        checkModuleAttributes attrs moduleRange env

        // Create nested context with extended path
        let nestedPath = ctx.Path @ moduleParts
        let visible = match accessibility with None | Some (SynAccess.Public _) -> true | _ -> false
        let nestedCtx = { ctx with Path = nestedPath; IsRecursive = isRecursive; IsPublic = ctx.IsPublic && visible }

        // Check all declarations in the nested module
        let declaredEnv =
            { env with Resolution = NameResolution.registerModule nestedPath false (hasRequireQualifiedAccessAttribute attrs) env.Resolution }
        let (nestedEnv, childNodes) = checkModuleDecls (enterModuleScope nestedPath declaredEnv) builder nestedCtx nestedDecls
        let childIds = childNodes |> List.map (fun n -> n.Id)

        // Create a ModuleDef node for the nested module
        let moduleNode = builder.Create(
            SemanticKind.ModuleDef(moduleName, childIds),
            Types.unitType,
            range,
            children = childIds
        )

        for child in childIds do builder.SetParent(child, moduleNode.Id)
        (leaveModuleScope nestedPath declaredEnv nestedEnv, [moduleNode])

    | SynModuleDecl.Open(target, range) ->
        // Open statements affect name resolution - compose into resolver
        // CCS has NO BCL - only source-defined modules can be opened
        let updatedEnv =
            match target with
            | SynOpenDeclTarget.ModuleOrNamespace(longId, _) ->
                let ns = longId.LongIdent |> List.map (fun id -> id.idText) |> String.concat "."
                // BCL namespaces are not available in native compilation: System.*, FSharp.*, Microsoft.*
                // are blocked. (The former FSharp.Native.* whitelist was a pre-NTU vestige; nothing opens it.)
                if ns.StartsWith("System.") || ns.StartsWith("FSharp.") || ns.StartsWith("Microsoft.") then
                    addNativeError DiagnosticCodes.CCS8080_BclReferenceNotAllowed range
                        (sprintf "Cannot open namespace '%s'. BCL namespaces are not available in native compilation. Use intrinsics instead." ns) env
                    env
                else
                    match NameResolution.tryResolveModule ns env.Resolution with
                    | Some (_, scope) when scope.RequireQualifiedAccess ->
                        addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct range
                            (sprintf "Module '%s' requires qualified access and cannot be opened." ns) env
                        env
                    | Some (path, _) -> addOpen path env
                    | None ->
                        addNativeError DiagnosticCodes.CCS8009_UndefinedValue range
                            (sprintf "Module or namespace '%s' is not defined in this scope." ns) env
                        env
            | SynOpenDeclTarget.Type _ ->
                addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct range
                    "Opening a type is not supported by the native checker." env
                env
        (updatedEnv, [])

    | SynModuleDecl.HashDirective _ ->
        // Hash directives (#if, #nowarn, etc.) - preprocessing, no semantic nodes
        (env, [])

    | SynModuleDecl.ModuleAbbrev(ident, longId, range) ->
        let name = longId |> List.map (fun id -> id.idText) |> String.concat "."
        match NameResolution.tryResolveModule name env.Resolution with
        | Some (path, scope) when not scope.IsNamespace ->
            ({ env with Resolution = NameResolution.addModuleAlias ident.idText path env.Resolution }, [])
        | _ ->
            addNativeError DiagnosticCodes.CCS8009_UndefinedValue range
                (sprintf "Module abbreviation '%s' must name an accessible module; '%s' does not." ident.idText name) env
            (env, [])

    | SynModuleDecl.Attributes(_, attributesRange) ->
        // Standalone (assembly-level) attributes are refused, never dropped.
        addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct attributesRange
            "CCS source checking did not settle an elaboration for these standalone attributes: module-level attributes have no native elaboration." env
        (env, [])

    | SynModuleDecl.Exception(exnDefn, exnRange) ->
        // Exception type definition. There is no native exception type; the declaration is
        // refused, never registered as a string-typed class.
        let exnName =
            let (SynExceptionDefn(repr, _, _, _)) = exnDefn
            let (SynExceptionDefnRepr(_, unionCase, _, _, _, _)) = repr
            let (SynUnionCase(_, synIdent, _, _, _, _, _)) = unionCase
            let (SynIdent(ident, _)) = synIdent
            ident.idText
        addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct exnRange
            $"CCS source checking did not settle a representation for exception '{exnName}': exception declarations have no native elaboration." env
        (env, [])

    | SynModuleDecl.NamespaceFragment _ ->
        // Namespace fragments are handled at a higher level in checkModuleOrNamespace
        (env, [])

/// Check a list of module declarations, threading environment through
and private checkModuleDecls (env: TypeEnv) (builder: NodeBuilder) (ctx: ModuleContext) (decls: SynModuleDecl list) : TypeEnv * SemanticNode list =
    // Non-let declarations and explicit groups establish the next lexical
    // environment before ordinary sibling binding candidates are considered.
    let rec takeRun acc = function
        | (SynModuleDecl.Let(false, [binding], _, _) as decl) :: rest ->
            takeRun ((decl, binding) :: acc) rest
        | rest -> List.rev acc |> List.toArray, rest

    let rec checkDecls current nodes = function
        | [] -> current, nodes
        | (SynModuleDecl.Let(false, [_], _, _) :: _) as remaining ->
            let run, rest = takeRun [] remaining
            let bindings = Array.map snd run
            let peerVisible = implicitPeerVisible current
            let components = callableComponents peerVisible bindings
            let sourceOrder () =
                run |> Array.fold (fun (scope, reverseNodes) (decl, _) ->
                    let after, checkedNodes = checkModuleDecl scope builder ctx decl
                    after, List.rev checkedNodes @ reverseNodes) (current, [])
                |> fun (scope, reverseNodes) -> scope, List.rev reverseNodes
            let next, settled =
                match components with
                | [] -> sourceOrder ()
                | _ ->
                    let members = components |> List.concat |> Set.ofList
                    let singles =
                        [0 .. bindings.Length - 1]
                        |> List.choose (fun ordinal -> if Set.contains ordinal members then None else Some [ordinal])
                    let jobs =
                        components @ singles
                        |> List.choose (function
                            | first :: _ as ordinals -> Some (first, ordinals)
                            | [] -> None)
                        |> List.sortBy fst
                        |> List.map snd
                        |> List.toArray
                    let prerequisites = moduleBindingPrerequisites ctx current bindings
                    match moduleBindingOrder jobs prerequisites with
                    | None -> sourceOrder ()
                    | Some ordered ->
                        let scopeBefore ordinal bindingsByOrdinal =
                            bindingsByOrdinal |> Map.fold (fun scope index (binding, scheme) ->
                                if index < ordinal then declareModuleBinding ctx binding scheme scope else scope) current
                        let settledBindings =
                            ordered |> List.fold (fun settled ordinals ->
                                match ordinals with
                                | [ordinal] when not (Set.contains ordinal members) ->
                                    let scope = scopeBefore ordinal settled
                                    Map.add ordinal (checkOrdinaryModuleBinding scope builder ctx bindings.[ordinal]) settled
                                | _ ->
                                    let scoped = ordinals |> List.map (fun ordinal -> ordinal, scopeBefore ordinal settled)
                                    let reserved =
                                        scoped |> List.map (fun (ordinal, scope) ->
                                            ordinal, scope, reserveRecursiveModuleBinding scope builder None bindings.[ordinal])
                                    let peers = reserved |> List.map (fun (ordinal, _, memberBinding) -> ordinal, memberBinding)
                                    let bindingResult =
                                        reserved |> List.map (fun (ordinal, scope, memberBinding) ->
                                            ordinal, checkRecursiveModuleBinding scope builder ctx (Some ordinal) peers memberBinding)
                                    let captures =
                                        scoped |> List.collect (fun (_, scope) -> scope.BindingTypes |> Map.values |> Seq.toList)
                                    let captureEnv =
                                        { current with BindingTypes = captures |> List.mapi (fun index ty -> string index, ty) |> Map.ofList }
                                    bindingResult |> List.fold (fun result (ordinal, binding) ->
                                        Map.add ordinal (generalizeRecursiveModuleBinding captureEnv builder binding) result) settled
                            ) Map.empty
                        let bindingResult = settledBindings |> Map.values |> Seq.toList
                        declareCheckedBindings ctx current bindingResult, checkedBindingNodes bindingResult
            checkDecls next (nodes @ settled) rest
        | decl :: rest ->
            let next, settled = checkModuleDecl current builder ctx decl
            checkDecls next (nodes @ settled) rest

    checkDecls env [] decls

/// Check a list of module declarations (public API)
let checkModuleDeclarations (decls: SynModuleDecl list) : CheckResult =
    Clef.Compiler.CheckExecution.synchronized (fun () ->
        let env = createTypeEnv()
        let builder = NodeBuilder()
        NodeId.reset()
        solvedConstraintCount <- 0

        let ctx = sourceModuleContext Set.empty None
        let (finalEnv, nodes) = checkModuleDecls env builder ctx decls
        // The checker's own diagnostics are reported with the constraint diagnostics, never drained.
        let reported = solveAndGetDiagnostics finalEnv !(env.Constraints) @ List.rev !(env.Diagnostics)
        let diagnostics = reported @ residualDiagnostics builder reported

        buildResult None None None builder nodes Map.empty diagnostics None Set.empty false Set.empty

    //-------------------------------------------------------------------------
    // Type Checking: Module or Namespace Level
    //-------------------------------------------------------------------------
    )

/// Check a module or namespace and return updated environment and semantic nodes
let private checkModuleOrNamespace (sourceContext: ModuleContext) (env: TypeEnv) (builder: NodeBuilder) (moduleOrNs: SynModuleOrNamespace) : TypeEnv * ModulePath * SemanticNode list =
    let (SynModuleOrNamespace(longId, isRecursive, kind, decls, _xmlDoc, attrs, accessibility, nsRange, _trivia)) = moduleOrNs

    // Build the module path from the long identifier
    let modulePath: ModulePath = longId |> List.map (fun id -> id.idText)
    let range = rangeToSourceRange nsRange

    // Determine if this is a namespace or module
    let isNamespace =
        match kind with
        | SynModuleOrNamespaceKind.NamedModule -> false
        | SynModuleOrNamespaceKind.AnonModule -> false
        | SynModuleOrNamespaceKind.DeclaredNamespace -> true
        | SynModuleOrNamespaceKind.GlobalNamespace -> true

    // Create context for checking declarations
    let visible = match accessibility with None | Some (SynAccess.Public _) -> true | _ -> false
    let ctx = { sourceContext with Path = modulePath; IsRecursive = isRecursive; IsPublic = visible }

    // Check all declarations
    checkModuleAttributes attrs nsRange env
    let declaredEnv =
        { env with Resolution = NameResolution.registerModule modulePath isNamespace (hasRequireQualifiedAccessAttribute attrs) env.Resolution }
    let (innerEnv, contentNodes) = checkModuleDecls (enterModuleScope modulePath declaredEnv) builder ctx decls
    let updatedEnv = leaveModuleScope modulePath declaredEnv innerEnv

    if isNamespace then
        // Namespaces don't get a wrapper node - just return content
        (updatedEnv, modulePath, contentNodes)
    else
        // Modules get a ModuleDef wrapper node
        let moduleName = modulePath |> String.concat "."
        let childIds = contentNodes |> List.map (fun n -> n.Id)

        let moduleNode = builder.Create(
            SemanticKind.ModuleDef(moduleName, childIds),
            Types.unitType,
            range,
            children = childIds
        )

        for child in childIds do builder.SetParent(child, moduleNode.Id)
        (updatedEnv, modulePath, [moduleNode])

//-------------------------------------------------------------------------
// Type Checking: Full Implementation File
//-------------------------------------------------------------------------

/// Check a parsed implementation file
let checkImplFile (implFile: ParsedImplFileInput) : CheckResult =
    Clef.Compiler.CheckExecution.synchronized (fun () ->
        let (ParsedImplFileInput(fileName, _isScript, qualifiedNameOfFile, _hashDirectives, contents, _flags, _trivia, _identifiers)) = implFile

        let initialEnv = createTypeEnv()
        let builder = NodeBuilder()
        NodeId.reset()
        solvedConstraintCount <- 0

        // Track which file we're processing (for diagnostics)
        let _ = fileName  // Could be added to CheckResult metadata
        let _ = qualifiedNameOfFile  // The qualified name can be used for module resolution
        let sourceContext = sourceModuleContext Set.empty None

        // Process each module or namespace in the file, threading environment
        let (finalEnv, moduleResults) =
            contents |> List.fold (fun (accEnv, accResults) moduleOrNs ->
                let (updatedEnv, path, nodes) =
                    checkModuleOrNamespace sourceContext accEnv builder moduleOrNs
                (updatedEnv, (path, nodes) :: accResults)
            ) (initialEnv, [])

        // Collect all nodes and build module path mapping (reverse to preserve order)
        let moduleResultsOrdered = List.rev moduleResults
        let allNodes = moduleResultsOrdered |> List.collect snd
        let modulePaths =
            moduleResultsOrdered
            |> List.map (fun (path, nodes) -> (path, nodes |> List.map (fun n -> n.Id)))
            |> List.fold (fun paths (path, nodes) ->
                Map.change path (fun previous -> Some (Option.defaultValue [] previous @ nodes)) paths) Map.empty

        let solved = solveAndGetDiagnostics finalEnv !(initialEnv.Constraints)
        let reported = solved @ List.rev !(initialEnv.Diagnostics)
        let diagnostics = reported @ residualDiagnostics builder reported

        buildResult None None None builder allNodes modulePaths diagnostics None Set.empty false Set.empty
    )

let internal checkProjectInputs phaseSink (observations: Observation.ObservationPort option) rangeCheck (inputs: ParsedInput list) (platformContext: PlatformContext option) (ownedSources: Set<string>) (librarySources: Set<string> option) (identities: Map<SourceRange, string> option) : CheckResult =
    Clef.Compiler.CheckExecution.synchronized (fun () ->
        let initialEnv = createTypeEnv()
        let builder = NodeBuilder()
        NodeId.reset()
        solvedConstraintCount <- 0
        let sourceContext =
            sourceModuleContext (Option.defaultValue Set.empty librarySources) identities

        // Process all files in order, threading environment
        let (finalEnv, allModuleResults) =
            inputs |> List.fold (fun (accEnv, accResults) input ->
                match input with
                | ParsedInput.ImplFile implFile ->
                    let (ParsedImplFileInput(_, _, _, _, contents, _, _, _)) = implFile
                    // Process each module in this file
                    let (updatedEnv, fileResults) =
                        contents |> List.fold (fun (env, results) moduleOrNs ->
                            let (newEnv, path, nodes) =
                                checkModuleOrNamespace sourceContext env builder moduleOrNs
                            (newEnv, (path, nodes) :: results)
                        ) (accEnv, [])
                    // Both accumulators are reversed. Preserve that invariant
                    // across file boundaries; the single reversal below restores
                    // file order and declaration order within each file together.
                    (updatedEnv, fileResults @ accResults)
                | ParsedInput.SigFile sigFile ->
                    // A signature file has no checker; it is an error, never a silently skipped input
                    // (as checkParsedInput reports it).
                    addDiagnostic {
                        Severity = NativeDiagnosticSeverity.Error
                        Code = DiagnosticCodes.CCS8401_UnsupportedConstruct
                        Message = "CCS source checking did not settle this signature file '" + sigFile.FileName + "': signature files have no checker; the file contributes nothing."
                        Range = rangeToSourceRange input.Range
                        RelatedNodes = []
                        Reachability = ReachabilityContext.Unknown
                    } accEnv
                    (accEnv, accResults)
            ) (initialEnv, [])

        // Collect all nodes and build module path mapping
        let moduleResultsOrdered = List.rev allModuleResults
        let allNodes = moduleResultsOrdered |> List.collect snd
        let modulePaths =
            moduleResultsOrdered
            |> List.map (fun (path, nodes) -> (path, nodes |> List.map (fun n -> n.Id)))
            |> List.fold (fun paths (path, nodes) ->
                Map.change path (fun previous -> Some (Option.defaultValue [] previous @ nodes)) paths) Map.empty

        // Solve constraints - now using ref cells, all environment copies share same constraints
        let constraintDiags = solveAndGetDiagnostics finalEnv !(initialEnv.Constraints)
        let reported = constraintDiags @ (List.rev !(initialEnv.Diagnostics))
        let allDiagnostics = reported @ residualDiagnostics builder reported

        buildResult
            phaseSink
            observations
            rangeCheck
            builder
            allNodes
            modulePaths
            allDiagnostics
            platformContext
            ownedSources
            librarySources.IsSome
            sourceContext.LibraryExports.Value
    )

let internal checkParsedInputsWithDeclarationsAndPhaseSink phaseSink observations inputs platformContext ownedSources librarySources identities =
    checkProjectInputs phaseSink observations None inputs platformContext ownedSources librarySources identities

/// Check multiple parsed implementation files together with optional platform context.
/// Files are processed in order, with earlier files' bindings available to later files.
/// This is essential for multi-file compilation where dependencies must be loaded first.
/// After checking, reachability analysis prunes the graph to only what's used.
///
/// platformContext: Optional platform context. When Some, enables entry point elaboration
/// for freestanding builds (adds _start wrapper that calls main).
let checkParsedInputsWithDeclarations inputs platformContext ownedSources librarySources identities =
    checkParsedInputsWithDeclarationsAndPhaseSink None None inputs platformContext ownedSources librarySources identities

/// Existing callers retain executable inference and open a fresh source epoch.
let checkParsedInputsWithPlatformAndSources inputs platformContext ownedSources =
    checkParsedInputsWithDeclarations inputs platformContext ownedSources None None

/// The general checking API has no project ownership facts, so it does not
/// classify public declarations as unused application helpers.
let checkParsedInputsWithPlatform (inputs: ParsedInput list) (platformContext: PlatformContext option) : CheckResult =
    checkParsedInputsWithPlatformAndSources inputs platformContext Set.empty

/// Check multiple parsed implementation files together (backward compatible version).
/// Use checkParsedInputsWithPlatform for freestanding builds that need entry point elaboration.
let checkParsedInputs (inputs: ParsedInput list) : CheckResult =
    checkParsedInputsWithPlatform inputs None

/// Check parsed input (implementation or signature file)
let checkParsedInput (input: ParsedInput) : CheckResult =
    match input with
    | ParsedInput.ImplFile implFile -> checkImplFile implFile
    | ParsedInput.SigFile _ ->
        // A signature file has no checker yet: the input contributes no graph, and that is an
        // error rather than a warning, because a warning would let the program lose a file silently.
        {
            Graph = { Nodes = Map.empty; DeclarationRoots = []; Modules = Map.empty; Types = lazy Map.empty; Platform = None; ModuleClassifications = lazy Map.empty; FieldRanges = lazy Map.empty; ElementRanges = lazy Map.empty; Layouts = lazy Map.empty; StaticStringPool = None; LiteralStorage = Map.empty; Escaping = lazy Map.empty; Codata = lazy Codata.empty; Edges = []; WitnessProvenance = None; SequenceRangeProvenance = None; RangeContextFacts = None }
            Diagnostics = [{
                Severity = NativeDiagnosticSeverity.Error
                Code = DiagnosticCodes.CCS8401_UnsupportedConstruct
                Message = "Signature files are not supported by the checker; the file contributes nothing"
                Range = dummyRange
                RelatedNodes = []
                Reachability = ReachabilityContext.Unknown
            }]
            PlatformContext = None
        }

/// Result of parsing and checking combined
type ParseAndCheckResult =
    | Success of CheckResult
    | ParseFailure of errors: string list
    | CheckFailure of CheckResult

/// Parse and check F# source in one step.
/// This is the primary API for testing the full pipeline from source to SemanticGraph.
///
/// Parameters:
///   source - The F# source code to parse and check
///   fileName - The file name to associate with the source
///
/// Returns:
///   ParseAndCheckResult - Success with CheckResult, or failure details
let parseAndCheck (source: string) (fileName: string) : ParseAndCheckResult =
    match parseStringWithDefaults source fileName with
    | ParseError errors -> ParseFailure errors
    | ParseSuccess parsedInput ->
        let result = checkParsedInput parsedInput
        if CheckResult.hasErrors result then
            CheckFailure result
        else
            Success result

//-------------------------------------------------------------------------
// Utilities
//-------------------------------------------------------------------------

/// Get all bindings from a check result
let getBindings (result: CheckResult) : SemanticNode list =
    SemanticGraph.bindings result.Graph

/// Get a node by ID from a check result
let getNode (id: NodeId) (result: CheckResult) : SemanticNode option =
    SemanticGraph.tryGetNode id result.Graph

/// Check if the result has any errors
let hasErrors (result: CheckResult) : bool =
    CheckResult.hasErrors result

/// Create a fresh type environment
let createFreshTypeEnv () : TypeEnv =
    createTypeEnv()
