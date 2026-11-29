// Copyright (c) Microsoft Corporation.  All Rights Reserved.  See License.txt in the project root for license information.

/// Type checking environment and helpers for Clef expression checking.
module Clef.Compiler.NativeTypedTree.Expressions.Types

open Clef.Compiler.Syntax
open Clef.Compiler.Text
open Clef.Compiler.NativeTypedTree.DimensionAlgebra
open Clef.Compiler.NativeTypedTree.MeasureEnvironment
open Clef.Compiler.NativeTypedTree.NativeTypes
open Clef.Compiler.NativeTypedTree.UnionFind
open Clef.Compiler.PSGSaturation.SemanticGraph.Types
open Clef.Compiler.PSGSaturation.SemanticGraph.NodeBuilder
open Clef.Compiler.PSGSaturation.SemanticGraph.Diagnostics

// Module aliases for qualified access
module NativeTypes = Clef.Compiler.NativeTypedTree.NativeTypes
module NR = Clef.Compiler.NativeTypedTree.NameResolution

//-------------------------------------------------------------------------
// Polymorphic Instantiation
//-------------------------------------------------------------------------

/// Instantiate a TForall type with fresh type variables.
/// This is critical for proper polymorphic type checking:
/// each use of a polymorphic binding must get FRESH type variables,
/// not the same ones (which would cause all uses to share one type).
let instantiateTForallWithArguments (ty: NativeType) (range: SourceRange) : NativeType * (NativeType * NativeType list) option =
    match ty with
    | NativeType.TForall(typars, body) ->
        // Fresh variables of each parameter's kind (design b.4 step 4), from the one minting place.
        let freshVars = typars |> List.map (fun tp -> freshInstanceOf tp range)
        NativeTypes.instantiate typars freshVars body, Some(ty, freshVars)
    | _ -> ty, None

let instantiateTForall (ty: NativeType) (range: SourceRange) : NativeType =
    instantiateTForallWithArguments ty range |> fst

//-------------------------------------------------------------------------
// Clef Diagnostic Codes (FS8xxx series)
//-------------------------------------------------------------------------

/// Error codes for Clef specific diagnostics.
/// These follow the FS8xxx range to distinguish from standard F# errors.
module DiagnosticCodes =
    // Decision D3 (Dimensional_Vetting_Plan.md): every diagnostic carries a CCS-series code, allocated
    // inside the blocks error-handling.md fixes and never reassigned; the table there is the record.
    // Type system (CCS8000-CCS8099)
    let CCS8003_TypeMismatch = "CCS8003"
    let CCS8004_ArityMismatch = "CCS8004"
    let CCS8005_InfiniteType = "CCS8005"
    let CCS8006_TupleMismatch = "CCS8006"
    let CCS8007_ByrefKindMismatch = "CCS8007"
    let CCS8008_UndefinedConstructor = "CCS8008"
    let CCS8009_UndefinedValue = "CCS8009"
    let CCS8010_NullKeyword = "CCS8010"
    let CCS8060_ObjNotSupported = "CCS8060"
    let CCS8061_BoxingNotSupported = "CCS8061"
    let CCS8062_DynamicNotSupported = "CCS8062"
    let CCS8063_QuotePatternNotSupported = "CCS8063"
    let CCS8064_InstanceMemberPatternNotSupported = "CCS8064"
    // CCS8065: an expression splice (`%e`, `%%e`) inside a quotation. A quotation is compile-time
    // data read whole; there is no run-time quotation value to splice (D9).
    let CCS8065_SpliceNotSupported = "CCS8065"
    // CCS8066: a quotation referenced from executed code. A quotation has no run-time value: it is
    // compile-time data the compiler reads (D9); a module-level quotation is reported at each
    // reachable reference, a local or expression-position one at the quotation itself.
    let CCS8066_QuotationHasNoRuntimeValue = "CCS8066"
    // CCS8067: the two sides of a disjunctive pattern bind different sets of variables, or one
    // name twice (spec/patterns.md, Disjunctive Patterns). Reported at the pattern.
    let CCS8067_DisjunctivePatternBindings = "CCS8067"
    let CCS8080_BclReferenceNotAllowed = "CCS8080"
    let CCS8081_SystemNamespaceNotAllowed = "CCS8081"
    let CCS8082_MicrosoftNamespaceNotAllowed = "CCS8082"
    let CCS8083_UncheckedDefault = "CCS8083"
    let CCS8090_InternalInvariant = "CCS8090"
    let CCS8091_NullableAnnotationIgnored = "CCS8091"
    let CCS8092_TypeArgumentsOnNonScheme = "CCS8092"
    let CCS8096_ClosedCallbackDeclaration = "CCS8096"
    // Memory management (CCS8100-CCS8199)
    let CCS8100_RegionMismatch = "CCS8100"
    let CCS8101_LifetimeError = "CCS8101"
    let CCS8102_EscapingReference = "CCS8102"
    // Platform bindings (CCS8200-CCS8299)
    let CCS8200_PlatformBindingError = "CCS8200"
    let CCS8201_UnsupportedPlatformOperation = "CCS8201"
    let CCS8202_PlatformBindingUndefined = "CCS8202"
    // CCS8203: a site needs a width dimension the platform description does not declare
    // (plan L-13, D8; ntu-dimensional-architecture.md §7.1). Never a default.
    let CCS8203_UndeclaredWidthDimension = "CCS8203"
    // CCS8204: a sealed value's representation is not offered by the platform description,
    // absent or declared unavailable (plan D8; numeric-selection.md §7).
    let CCS8204_RepresentationNotOffered = "CCS8204"
    // CCS8205 (Info): a [platform] key a project file still carries that the compiler no longer
    // reads (`word_size`, retired with L-13): reported, never an error, so old projects do not
    // break silently.
    let CCS8205_UnusedPlatformKey = "CCS8205"
    // CCS8206: an element of the platform description the reader cannot read (a field that is
    // not a literal, an element that is not the record its list is declared over, a Core that is
    // neither `Some core` nor `None`): reported at the declaration, so that no program site is
    // blamed for a defect of the description.
    let CCS8206_MalformedPlatformDeclaration = "CCS8206"
    // CCS8207: an element of the platform description outside its vocabulary (a capability,
    // family or boundary tag not in its closed set, a width or representation of no bits, a
    // name declared twice, a Register width disagreeing with the word size). At the declaration.
    let CCS8207_InvalidPlatformDeclaration = "CCS8207"
    // CCS8208: more than one platform description of one form compiled into the graph; the
    // first in node order is read and each other is reported at its declaration.
    let CCS8208_AmbiguousPlatformDescription = "CCS8208"
    let CCS8209_DeviceAccessDeclaration = "CCS8209"
    let CCS8210_DeviceAccessUnestablished = "CCS8210"
    // Effect system (CCS8300-CCS8399)
    let CCS8300_ExceptionPattern = "CCS8300"
    // Code generation (CCS8400-CCS8499)
    let CCS8400_CodeGenError = "CCS8400"
    let CCS8401_UnsupportedConstruct = "CCS8401"
    // Callable aggregate protocol (error-handling.md; closure-representation.md §2.4).
    // Code is never aggregate data; settled selectors and environments remain data.
    let CCS8410_CallableAggregateDataPlacement = "CCS8410"
    // The finite family's logical selector domain must be exactly its alternatives.
    let CCS8411_CallableAggregateSelector = "CCS8411"
    // Selected code and environment must belong to the same actual formation.
    let CCS8412_CallableAggregatePairing = "CCS8412"
    // One receiving contract identity, or an established adaptation to it, per slot.
    let CCS8413_CallableAggregateContract = "CCS8413"
    // Required formation, tag, selection or dependency evidence is absent, ambiguous or stale.
    let CCS8414_CallableAggregateEvidence = "CCS8414"
    // Only when commitment relies on an unproved exclusion; absent inactivity or
    // unused-binding evidence normally preserves demand and is not itself an error.
    let CCS8415_OrdinaryDemandExclusionEvidence = "CCS8415"
    // Retained native callable interfaces still require a host loading contract.
    let CCS8416_LibraryNativeInterfaceLoading = "CCS8416"
    // An explicit executable entry cannot be declared by a library output.
    let CCS8417_LibraryEntryPointConflict = "CCS8417"
    // Zero-copy fat-pointer marshaling and descriptor contract violations.
    let CCS8424_ForeignBufferExtentViolation = "CCS8424"
    let CCS8425_ForeignBufferRetentionViolation = "CCS8425"
    let CCS8426_ForeignBufferAccessExclusivity = "CCS8426"
    let CCS8427_ForeignBufferAbsenceUncontracted = "CCS8427"
    // M10 BAREWire zero-copy shared-buffer placement and view layout/extent/lifetime/exclusivity obligations (Farscape #205).
    let FS9220_SharedBufferLayoutInvalid = "FS9220"
    let FS9221_SharedBufferExtentInvalid = "FS9221"
    let FS9222_SharedBufferLifetimeInvalid = "FS9222"
    let FS9223_SharedBufferConflictingAccess = "FS9223"
    // An own-project source function has no incoming reference in an executable.
    let CCS8500_UnusedBinding = "CCS8500"
    // Record field label resolution (CCS8701-CCS8705, inference-name-resolution.md)
    let CCS8701_NoFields = "CCS8701"
    let CCS8702_UndefinedField = "CCS8702"
    let CCS8703_ConflictingFields = "CCS8703"
    let CCS8704_AmbiguousFields = "CCS8704"
    let CCS8705_MissingFields = "CCS8705"
    // CCS8706: a type name in an annotation that resolves to nothing: no abbreviation, no
    // definition, no primitive, no built-in constructor. Reported at the annotation; the error
    // type it leaves behind unifies with anything, so this is the one report of that failure.
    let CCS8706_UndefinedType = "CCS8706"
    // Constraints (CCS8710-CCS8719)
    let CCS8710_NullConstraint = "CCS8710"
    let CCS8711_UnsupportedConstraint = "CCS8711"

    // CCS series, type system, width and seals (CCS8000-CCS8099):
    // CCS8000: a non-numeric operand at an operator's numeric position (design c.1, W-2).
    let CCS8000_NotNumeric = "CCS8000"
    // CCS8001: the kind of an operator's operands is still undetermined at a binding that is not
    // generalisable (design c.1, c.3, D5): a carrier variable or the `+` dispatch left unbound.
    let CCS8001_OperandKindUndetermined = "CCS8001"
    // CCS8002: a conversion's source is not numeric (design (c) last row; plan L-4): `int "a"`.
    // The conversion is `κ<'u> -> Target<'u>`, and the carrier variable is the constraint.
    let CCS8002_ConversionSourceNotNumeric = "CCS8002"
    // CCS8011: an integer whose analysed range is unobservable (Dimensional_Range_Design.md §1.3,
    // §7): a loop or recursion nothing bounds, an input no declaration ranges. An error on fabric,
    // where the width has no other source; information on every other substrate until CS-12
    // supplies the declared boundary ranges (RangeAnalysis).
    let CCS8011_UnobservableRange = "CCS8011"
    // CCS8012: a value's analysed range is not covered by a declared representation
    // (Dimensional_Range_Design.md §4.2, §7): on a substrate with declared representations, a
    // bounded integer range none of them holds. A required conformance error (RangeAnalysis).
    let CCS8012_RangeNotCovered = "CCS8012"
    // CCS8014 (Info): a declared boundary representation wider than the range requires
    // (Dimensional_Range_Design.md §4.2, §7): a wire field's or a C ABI parameter's descriptor
    // declares more bits than every value that crosses needs; the developer can tighten the
    // declaration (RangeAnalysis). Never at the closure boundary, which has no declaration.
    let CCS8014_RepresentationWiderThanRange = "CCS8014"
    // docs/fidelity/phg/Dimensional_Step1_2_Design.md (f); allocation rule in the Plan's D3.
    let CCS8018_UnsupportedLiteralSuffix = "CCS8018"
    // CCS8019 (Warning): a width-named spelling (`uint32`, `byte`, `float32`, ...) in an
    // annotation, a signature, a record field or a conversion, or a width suffix on a literal
    // (`0L`, `5u`, `1.0f`, ...), during the alias period of CS-12 (Dimensional_Range_Design.md,
    // ruling 5): the spelling denotes the one kind and the representation it names is the
    // interim declared boundary of the site. The promotion switch: Composer's
    // `Output.interimWarnings` keeps this code out of `--warnaserror` while the corpus carries the
    // spellings; step three of ruling 5 deletes the alias and the switch, and a spelling is
    // CCS8706, a suffix CCS8018.
    let CCS8019_WidthSpellingAlias = "CCS8019"

    // CCS series, units of measure (CCS8040-CCS8050): design (f). CCS8040 and CCS8041 are minted
    // by the unifier when `solveDim` fails (CS-4); the rest by the measure environment and the
    // measure-syntax translator below, through `describeMeasureFailure`. CCS8047 is CS-6's.
    let CCS8040_MeasureMismatch = "CCS8040"
    let CCS8041_NoIntegerSolution = "CCS8041"
    let CCS8042_MeasureNotInScope = "CCS8042"
    let CCS8043_CyclicMeasureAbbreviation = "CCS8043"
    let CCS8044_MeasureVariableInLiteral = "CCS8044"
    let CCS8045_MeasureSortMismatch = "CCS8045"
    let CCS8046_NoDimension = "CCS8046"
    // CCS8047: a measure variable left unresolved at a binding that is not generalisable (design
    // b.4): reported, never defaulted to 1.
    let CCS8047_UnresolvedMeasure = "CCS8047"
    let CCS8048_RationalMeasureExponent = "CCS8048"
    let CCS8049_ParameterisedMeasureDefinition = "CCS8049"
    let CCS8050_MeasureArityMismatch = "CCS8050"

//-------------------------------------------------------------------------
// Type Environment
//-------------------------------------------------------------------------

/// The type checking environment
[<NoComparison; NoEquality>]
type TypeEnv = {
    /// Compositional name resolution context
    /// BCL is structurally impossible - only source-defined bindings exist
    Resolution: NR.ResolutionContext
    /// Forward and self placeholders in the current implicit recursive RHS.
    ImplicitPeerBindings: Map<string, NR.ResolvedBinding>
    /// Visible binding schemes, used to retain captured storage identities during generalization.
    BindingTypes: Map<string, NativeType>
    /// Type parameters belonging to this declaration or binding scope.
    TypeParameters: Map<string, TypeParam> ref
    /// Type definitions (name -> TypeConRef)
    TypeDefs: Map<string, TypeConRef>
    /// Type abbreviations (name -> NativeType it expands to)
    TypeAbbrevs: Map<string, NativeType>
    /// Canonical declared measures and their expansions. Lexical resolution determines which
    /// declaration paths are accessible; their existence alone does not import their short names.
    Measures: MeasureEnv
    /// The named measure variables of the enclosing binding (`'u` written in its parameter or
    /// return annotations), one variable per name for the whole binding (spec §Generalization of
    /// Measure Variables; design b.4). `withMeasureScope` extends it at a binding; the translator
    /// seeds its scope from it, so `float<'u>` in two annotations is one variable.
    MeasureScope: Map<string, MeasureVar>
    /// Record type definitions with full field information
    /// Per spec: "Field order determines memory layout"
    RecordDefs: Map<NominalTypeIdentity, RecordTypeInfo>
    /// Field label table for record type inference
    /// Per spec (inference-procedures.md): "maps names to sets of field references"
    FieldLabels: Map<string, FieldRef list>
    /// Current constraints being collected (ref cell to share across record copies)
    Constraints: Constraint list ref
    /// Exact declaration constraints retained by an inline quantified scheme.
    /// Instantiated uses add fresh relations to Constraints; they are never templates.
    GeneralizedMemberConstraints: Constraint list ref
    /// Accumulated diagnostics (errors, warnings) (ref cell to share across record copies)
    Diagnostics: Diagnostic list ref
    /// Current arena affinity
    CurrentArena: ArenaAffinity
    /// Enclosing function return type (for return checking)
    ExpectedReturnType: NativeType option
    /// A type annotation's one-use hint for its direct record literal. Record checking
    /// consumes it before checking field expressions; it never imports field labels.
    ExpectedRecordType: NativeType option
    /// Enclosing function name for nested bindings (None at module level)
    /// PRD-13: Used to qualify nested function names for MLIR emission
    EnclosingFunction: string option
    /// Enclosing seq expression (for yield checking)
    /// PRD-15: Used to track which sequence a yield belongs to
    EnclosingSeqExpr: NodeId option
    /// Enclosing async expression (owner id and element type for return/let!/do! checking)
    EnclosingAsyncExpr: (NodeId * NativeType) option
}

//-------------------------------------------------------------------------
// CheckExpr Callback Type
//-------------------------------------------------------------------------

/// Type alias for the recursive checkExpr function.
/// Handler modules receive this as a parameter to enable recursive checking.
type CheckExprFn = TypeEnv -> NodeBuilder -> SynExpr -> SemanticNode

/// Type alias for checking a match clause.
type CheckMatchClauseFn = TypeEnv -> NodeBuilder -> NativeType -> NativeType -> SynMatchClause -> MatchCase

/// Type alias for checking a pattern.
type CheckPatternFn = TypeEnv -> SynPat -> NativeType -> SourceRange -> Pattern * (string * NativeType) list

/// Type alias for checking let/use bindings.
type CheckLetOrUseFn = TypeEnv -> NodeBuilder -> SynLetOrUse -> SourceRange -> SemanticNode

/// Type alias for building lambda nodes.
type BuildLambdaNodeFn = TypeEnv -> NodeBuilder -> (string * NativeType) list -> SynExpr -> SourceRange -> SemanticNode

/// Type alias for extracting lambda parameters.
type ExtractLambdaParamsFn = TypeEnv -> SynSimplePats -> SourceRange -> (string * NativeType) list

/// Record holding all mutually recursive checker functions.
/// This enables handler modules to call any checker function they need.
type CheckerCallbacks = {
    CheckExpr: CheckExprFn
    CheckMatchClause: CheckMatchClauseFn
    CheckPattern: CheckPatternFn
    CheckLetOrUse: CheckLetOrUseFn
    BuildLambdaNode: BuildLambdaNodeFn
    ExtractLambdaParams: ExtractLambdaParamsFn
}

//-------------------------------------------------------------------------
// Built-in DU TypeConRefs
// Module-level so both createTypeEnv (constructor registration) and
// tryResolveBuiltinTypeConstructor (type annotation resolution) share the
// same canonical TypeConRef instances.
//-------------------------------------------------------------------------

/// Canonical TypeConRef for option<'T>.
/// Share the NTU constructor used by library schemes and Baker ingredients;
/// a second constructor with another layout identity defeats typed recipe matching.
let internal optionTycon : TypeConRef = NativeTypes.Types.optionTyCon
/// Canonical TypeConRef for voption<'T>.
let internal voptionTycon : TypeConRef = NativeTypes.Types.voptionTyCon
/// Canonical TypeConRef for Result<'T,'E>. Capital R — matches F# annotation syntax.
let internal resultTycon  : TypeConRef = mkTypeConRef "Result"  2 TypeLayout.Opaque

//-------------------------------------------------------------------------
// Environment Creation
//-------------------------------------------------------------------------

/// Create a type environment, pre-populated with built-in DU constructors.
/// option<'T>, voption<'T>, and Result<'T,'E> constructors are registered here
/// so that unqualified `Some`, `None`, `Ok`, `Error`, `ValueSome`, `ValueNone`
/// resolve to properly-typed UnionCase nodes. Each use site gets fresh type
/// variables via instantiateTForall, so the PSG carries concrete TApp types
/// (e.g. TApp(option_tycon, [TVar ?fresh])) rather than bare unbound TVars.
let createTypeEnv () : TypeEnv =
    let baseEnv = {
        Resolution = NR.createContext ()
        ImplicitPeerBindings = Map.empty
        BindingTypes = Map.empty
        TypeParameters = ref Map.empty
        TypeDefs = Map.empty
        TypeAbbrevs = Map.empty
        Measures = MeasureEnv.empty
        MeasureScope = Map.empty
        RecordDefs = Map.empty
        FieldLabels = Map.empty
        Constraints = ref []
        GeneralizedMemberConstraints = ref []
        Diagnostics = ref []
        CurrentArena = ArenaAffinity.CurrentActor
        ExpectedReturnType = None
        ExpectedRecordType = None
        EnclosingFunction = None
        EnclosingSeqExpr = None
        EnclosingAsyncExpr = None
    }
    // Inline registration: mirrors addUnionCaseBinding without forward-reference.
    let mkDU name ty caseIndex env =
        let caseInfo: NR.UnionCaseInfo = { CaseName = name; UnionType = ty; CaseIndex = caseIndex }
        let binding: NR.ResolvedBinding = {
            QualifiedName = name; Type = ty; IsMutable = false; NodeId = None
            InlineBody = None; UnionCaseInfo = Some caseInfo; NativeLiteral = None; IsModuleLevel = true }
        { env with Resolution = NR.registerBinding name binding env.Resolution; BindingTypes = Map.add name ty env.BindingTypes }
    // option: None : option<'T>   Some : 'T -> option<'T>
    let optA   = freshTypeParamAuto TypeParamKind.Type dummyRange
    let optATy = NativeType.TVar optA
    let optionTy = NativeType.TApp(optionTycon, [optATy])
    // voption: ValueNone : voption<'T>   ValueSome : 'T -> voption<'T>
    let voptA   = freshTypeParamAuto TypeParamKind.Type dummyRange
    let voptATy = NativeType.TVar voptA
    let voptionTy = NativeType.TApp(voptionTycon, [voptATy])
    // result: Ok : 'T -> result<'T,'E>   Error : 'E -> result<'T,'E>
    let resOkA  = freshTypeParamAuto TypeParamKind.Type dummyRange
    let resErrA = freshTypeParamAuto TypeParamKind.Type dummyRange
    let resOkTy  = NativeType.TVar resOkA
    let resErrTy = NativeType.TVar resErrA
    let resultTy = NativeType.TApp(resultTycon, [resOkTy; resErrTy])
    baseEnv
    |> mkDU "None"      (NativeType.TForall([optA],              optionTy))                                                   0
    |> mkDU "Some"      (NativeType.TForall([optA],              NativeType.TFun(optATy,  optionTy)))                         1
    |> mkDU "ValueNone" (NativeType.TForall([voptA],             voptionTy))                                                  0
    |> mkDU "ValueSome" (NativeType.TForall([voptA],             NativeType.TFun(voptATy, voptionTy)))                        1
    |> mkDU "Ok"        (NativeType.TForall([resOkA; resErrA],   NativeType.TFun(resOkTy,  resultTy)))                        0
    |> mkDU "Error"     (NativeType.TForall([resOkA; resErrA],   NativeType.TFun(resErrTy, resultTy)))                        1

//-------------------------------------------------------------------------
// Diagnostics
//-------------------------------------------------------------------------

/// Add a diagnostic to the environment
let addDiagnostic (diag: Diagnostic) (env: TypeEnv) : unit =
    env.Diagnostics := diag :: !(env.Diagnostics)

/// Convert FCS range to our SourceRange
let rangeToSourceRange (r: range) : SourceRange = {
    File = r.FileName
    Start = { Line = r.StartLine; Column = r.StartColumn }
    End = { Line = r.EndLine; Column = r.EndColumn }
}

/// Create and add an error diagnostic with specific code
let addNativeError (code: string) (r: range) (message: string) (env: TypeEnv) : unit =
    addDiagnostic {
        Severity = NativeDiagnosticSeverity.Error
        Code = code
        Message = message
        Range = rangeToSourceRange r
        RelatedNodes = []
        Reachability = ReachabilityContext.Unknown
    } env


/// A declaration's measure parameters share the canonical measure cells used by TNum.
let typeParameterArgument (parameter: TypeParam) =
    match parameter.Kind with
    | TypeParamKind.Type -> NativeType.TVar parameter
    | TypeParamKind.Carrier -> NativeType.TNum(CarrierRef.CVar parameter, Dimension.one)
    | TypeParamKind.Measure ->
        NativeType.TMeasure(Dimension.ofVar (measureVarOf parameter))

let resolveTypeParameter kind (ident: Ident) (env: TypeEnv) =
    match Map.tryFind ident.idText !(env.TypeParameters) with
    | Some parameter ->
        if parameter.Kind <> kind then
            addNativeError DiagnosticCodes.CCS8045_MeasureSortMismatch ident.idRange $"Parameter '{ident.idText}' is used as both a type and a measure" env
        parameter
    | None ->
        let parameter = freshTypeParam ("'" + ident.idText) kind (rangeToSourceRange ident.idRange)
        env.TypeParameters := Map.add ident.idText parameter !(env.TypeParameters)
        parameter

let withDeclaredTypeParameters (declarations: SynTyparDecls option) (env: TypeEnv) =
    let mutable scope = env.MeasureScope
    let mutable parameters = !(env.TypeParameters)
    let declared =
        declarations |> Option.map (fun declarations ->
            declarations.TyparDecls |> List.map (fun (SynTyparDecl(attributes, SynTypar(ident, _, _), _, _)) ->
                let isMeasure = attributes |> List.exists (fun group -> group.Attributes |> List.exists (fun attribute ->
                    attribute.TypeName.LongIdent |> List.tryLast |> Option.exists (fun name -> name.idText = "Measure" || name.idText = "MeasureAttribute")))
                let parameter =
                    if isMeasure then
                        let variable = freshMeasureVar (Some ident.idText)
                        scope <- Map.add ident.idText variable scope
                        measureCellOf variable
                    else freshTypeParam ("'" + ident.idText) TypeParamKind.Type (rangeToSourceRange ident.idRange)
                parameters <- Map.add ident.idText parameter parameters
                parameter)) |> Option.defaultValue []
    { env with TypeParameters = ref parameters; MeasureScope = scope }, declared

/// Create and add a warning diagnostic with specific code
let addNativeWarning (code: string) (r: range) (message: string) (env: TypeEnv) : unit =
    addDiagnostic {
        Severity = NativeDiagnosticSeverity.Warning
        Code = code
        Message = message
        Range = rangeToSourceRange r
        RelatedNodes = []
        Reachability = ReachabilityContext.Unknown
    } env

/// A warning reported once per site: a site the checker reads twice (an annotation collected for
/// generalisation and read again at its pattern) carries one diagnostic.
let addNativeWarningOnce (code: string) (sr: SourceRange) (message: string) (env: TypeEnv) : unit =
    let already = !(env.Diagnostics) |> List.exists (fun d -> d.Code = code && d.Range = sr)
    if not already then
        addDiagnostic {
            Severity = NativeDiagnosticSeverity.Warning
            Code = code
            Message = message
            Range = sr
            RelatedNodes = []
            Reachability = ReachabilityContext.Unknown
        } env

/// Source numeric kinds carry dimensions; representation names belong to boundary declarations.
let isWidthNamedNumericType name =
    NativeTypes.Types.isWidthSpelling name
    || List.contains name ["uint"; "nativeint"; "unativeint"; "double"; "single"; "Posit8"; "Posit16"; "Posit32"; "Posit64"; "posit8"; "posit16"; "posit32"; "posit64"]

let warnWidthSpellingAt (name: string) (sr: SourceRange) (env: TypeEnv) : unit =
    if isWidthNamedNumericType name then
        addDiagnostic { Severity = NativeDiagnosticSeverity.Error; Code = "CCS8706"
                        Message = $"'{name}' is not a Clef source type; use int or float with a dimension. Width and representation follow from range analysis and platform declarations."
                        Range = sr; RelatedNodes = []; Reachability = ReachabilityContext.Unknown } env

let warnWidthSpelling (name: string) (r: range) (env: TypeEnv) : unit =
    warnWidthSpellingAt name (rangeToSourceRange r) env


//-------------------------------------------------------------------------
// Native-Specific Error Helpers
//-------------------------------------------------------------------------

/// Emit CCS8010: Cannot use 'null' in Clef
let addNullError (r: range) (env: TypeEnv) : unit =
    addNativeError DiagnosticCodes.CCS8010_NullKeyword r
        "Cannot use 'null' in Clef; use 'ValueNone' for optional values" env

/// Emit CCS8060: The type 'obj' is not available in Clef
let addObjError (r: range) (env: TypeEnv) : unit =
    addNativeError DiagnosticCodes.CCS8060_ObjNotSupported r
        "The type 'obj' (System.Object) is not available in Clef; use discriminated unions or SRTP" env

/// Emit CCS8061: Boxing is not supported
let addBoxingError (r: range) (env: TypeEnv) : unit =
    addNativeError DiagnosticCodes.CCS8061_BoxingNotSupported r
        "Boxing is not supported in Clef; the native type system does not include 'obj'" env

/// Emit warning for null annotation - ignored in Clef
let addNullWarning (r: range) (env: TypeEnv) : unit =
    addNativeWarning DiagnosticCodes.CCS8091_NullableAnnotationIgnored r
        "Nullable annotation ignored in Clef; native types are null-free by design" env

//-------------------------------------------------------------------------
// Binding Management
//-------------------------------------------------------------------------

let private bindingInfo name ty isMutable nodeId isModuleLevel : NR.ResolvedBinding =
    { QualifiedName = name
      Type = ty
      IsMutable = isMutable
      NodeId = nodeId
      InlineBody = None
      UnionCaseInfo = None
      NativeLiteral = None
      IsModuleLevel = isModuleLevel }

/// Add a binding to the environment using compositional resolution
/// PRD-14: Tracks IsModuleLevel for correct capture analysis
/// isModuleLevel must be explicitly specified by the caller based on binding semantics:
/// - Parameters (function, loop, inline) → false (always local)
/// - Expression let and match bindings → false (lexically local)
/// - Module declarations → true
/// - Type definitions → true (always module-level)
let addBinding (name: string) (ty: NativeType) (isMutable: bool) (nodeId: NodeId option) (isModuleLevel: bool) (env: TypeEnv) : TypeEnv =
    let binding = bindingInfo name ty isMutable nodeId isModuleLevel
    { env with Resolution = NR.registerBinding name binding env.Resolution; BindingTypes = Map.add name ty env.BindingTypes }

let internal addImplicitPeerBinding name ty nodeId (env: TypeEnv) =
    let peer = bindingInfo name ty false (Some nodeId) true
    { env with ImplicitPeerBindings = Map.add name peer env.ImplicitPeerBindings }

let internal tryLookupImplicitPeerBinding name (env: TypeEnv) =
    NR.resolveFrom (fun candidate -> env.ImplicitPeerBindings.TryFind candidate) name env.Resolution

/// Add a binding with inline body for transparent function expansion
/// Only functions explicitly marked `inline` get their bodies captured
let addInlineBindingInScope (isModuleLevel: bool) (name: string) (ty: NativeType) (nodeId: NodeId option) (inlineBody: NR.InlineBody) (env: TypeEnv) : TypeEnv =
    let binding: NR.ResolvedBinding = {
        QualifiedName = name
        Type = ty
        IsMutable = false
        NodeId = nodeId
        InlineBody = Some inlineBody
        UnionCaseInfo = None
        NativeLiteral = None
        IsModuleLevel = isModuleLevel
    }
    { env with Resolution = NR.registerBinding name binding env.Resolution; BindingTypes = Map.add name ty env.BindingTypes }

/// Existing declaration callers retain their module scope; expression callers
/// select lexical scope explicitly through addInlineBindingInScope.
let addInlineBinding name ty nodeId inlineBody (env: TypeEnv) =
    addInlineBindingInScope env.EnclosingFunction.IsNone name ty nodeId inlineBody env

/// Add a DU constructor binding with case info for proper UnionCase node creation
/// DU types are always defined at module scope, so constructors are module-level
let addUnionCaseBinding (name: string) (ty: NativeType) (caseInfo: NR.UnionCaseInfo) (env: TypeEnv) : TypeEnv =
    let binding: NR.ResolvedBinding = {
        QualifiedName = name
        Type = ty
        IsMutable = false
        NodeId = None
        InlineBody = None
        UnionCaseInfo = Some caseInfo
        NativeLiteral = None
        IsModuleLevel = true  // DU constructors are always module-level
    }
    { env with Resolution = NR.registerBinding name binding env.Resolution; BindingTypes = Map.add name ty env.BindingTypes }

/// Add a [<Literal>] binding with compile-time constant value for substitution
/// Literal values are substituted at use sites during name resolution
let addLiteralBindingInScope (isModuleLevel: bool) (name: string) (ty: NativeType) (nodeId: NodeId option) (litValue: NativeLiteral) (env: TypeEnv) : TypeEnv =
    let binding: NR.ResolvedBinding = {
        QualifiedName = name
        Type = ty
        IsMutable = false  // Literals are always immutable
        NodeId = nodeId
        InlineBody = None
        UnionCaseInfo = None
        NativeLiteral = Some litValue
        IsModuleLevel = isModuleLevel
    }
    { env with Resolution = NR.registerBinding name binding env.Resolution; BindingTypes = Map.add name ty env.BindingTypes }

let addLiteralBinding name ty nodeId litValue (env: TypeEnv) =
    addLiteralBindingInScope env.EnclosingFunction.IsNone name ty nodeId litValue env

/// Look up a binding using compositional resolver
/// BCL is structurally impossible - only source-defined bindings exist
let tryLookupBinding (name: string) (env: TypeEnv) : NR.ResolvedBinding option =
    NR.resolve name env.Resolution

/// Add an open namespace declaration to the resolution context
/// This composes a resolver that prefixes lookups with the namespace
let addOpen (ns: string) (env: TypeEnv) : TypeEnv =
    { env with Resolution = NR.addOpen ns env.Resolution }

/// Module entry extends lexical lookup while retaining the shared project constraint graph.
let enterModuleScope (path: string list) (env: TypeEnv) : TypeEnv =
    { env with Resolution = NR.enterModule path env.Resolution
               TypeParameters = ref Map.empty; MeasureScope = Map.empty }

/// Export canonical declarations, then restore the enclosing scope's local names and imports.
/// Record metadata and measure definitions remain available for already-resolved type identities.
let leaveModuleScope (path: string list) (outer: TypeEnv) (inner: TypeEnv) : TypeEnv =
    let prefix = String.concat "." path + "."
    let exportMap (enclosing: Map<string, 'a>) (declarations: Map<string, 'a>) =
        declarations |> Map.fold (fun acc name value ->
            if path.IsEmpty || name.StartsWith(prefix, System.StringComparison.Ordinal) then
                Map.add name value acc
            else acc) enclosing
    { outer with
        Resolution = NR.leaveModule path outer.Resolution inner.Resolution
        BindingTypes = exportMap outer.BindingTypes inner.BindingTypes
        TypeDefs = exportMap outer.TypeDefs inner.TypeDefs
        TypeAbbrevs = exportMap outer.TypeAbbrevs inner.TypeAbbrevs
        Measures = inner.Measures
        RecordDefs = inner.RecordDefs
        FieldLabels = inner.FieldLabels }

let private tryLookupMeasure (path: string list) (env: TypeEnv) =
    NR.candidateNames (String.concat "." path) env.Resolution
    |> List.tryPick (fun name -> MeasureEnv.tryFindQualified (name.Split('.') |> Array.toList) env.Measures)

//-------------------------------------------------------------------------
// Type Definition Management
//-------------------------------------------------------------------------

/// Add a type definition to the environment. A definition shadows an earlier abbreviation of
/// the same name (`type FrameKind = byte` in a spliced dependency, then the program's own
/// `type FrameKind = | Tell | Ask`): resolution consults abbreviations first, so the later
/// declaration wins only if the earlier abbreviation is retired here.
let addTypeDef (name: string) (tyCon: TypeConRef) (env: TypeEnv) : TypeEnv =
    { env with TypeDefs = Map.add name tyCon env.TypeDefs; TypeAbbrevs = Map.remove name env.TypeAbbrevs }

/// Look up a type definition
let tryLookupTypeDef (name: string) (env: TypeEnv) : TypeConRef option =
    NR.candidateNames name env.Resolution |> List.tryPick (fun path -> Map.tryFind path env.TypeDefs)

/// Add a type abbreviation to the environment
let addTypeAbbrev (name: string) (ty: NativeType) (env: TypeEnv) : TypeEnv =
    { env with TypeAbbrevs = Map.add name ty env.TypeAbbrevs }

/// Look up a type abbreviation
let tryLookupTypeAbbrev (name: string) (env: TypeEnv) : NativeType option =
    NR.candidateNames name env.Resolution |> List.tryPick (fun path -> Map.tryFind path env.TypeAbbrevs)

//-------------------------------------------------------------------------
// Record Type Infrastructure
// Per clef-lang-spec inference-procedures.md Field Label Resolution
//-------------------------------------------------------------------------

/// Add a record type definition to the environment.
/// This populates RecordDefs and (unless RequireQualifiedAccess) FieldLabels.
let addRecordDef (info: RecordTypeInfo) (env: TypeEnv) : TypeEnv =
    // Add to RecordDefs
    let env = { env with RecordDefs = Map.add (NominalTypeIdentity.ofConstructor info.TypeCon) info env.RecordDefs }

    // Add field labels unless RequireQualifiedAccess
    if info.RequireQualifiedAccess then
        env
    else
        // For each field, add a FieldRef to the FieldLabels table
        let fieldRefs =
            info.Fields
            |> List.mapi (fun idx (fieldName, fieldType) ->
                fieldName, {
                    RecordType = info.TypeCon
                    FieldName = fieldName
                    FieldType = fieldType
                    FieldIndex = idx
                })

        let updatedLabels =
            fieldRefs
            |> List.fold (fun labels (fieldName, fieldRef) ->
                let existing = Map.tryFind fieldName labels |> Option.defaultValue []
                Map.add fieldName (fieldRef :: existing) labels
            ) env.FieldLabels

        { env with FieldLabels = updatedLabels }

/// Look up the already-resolved nominal declaration, preserving its module.
let tryLookupRecordDef (tycon: TypeConRef) (env: TypeEnv) : RecordTypeInfo option =
    Map.tryFind (NominalTypeIdentity.ofConstructor tycon) env.RecordDefs

/// Try to resolve a field's type from a record type.
/// Returns Some(fieldType) if the type is a record with the given field, None otherwise.
/// This is the canonical way to resolve record field types - no SRTP constraints needed.
let tryResolveRecordFieldType (ty: NativeType) (fieldName: string) (env: TypeEnv) : NativeType option =
    match applySubst ty with
    | NativeType.TAnon(fields, _) -> fields |> List.tryPick (fun (name, ty) -> if name = fieldName then Some ty else None)
    | NativeType.TApp(tycon, typeArgs) ->
        // Try to find this type in RecordDefs
        match tryLookupRecordDef tycon env with
        | Some recordInfo when recordInfo.TypeCon.Module = tycon.Module && recordInfo.TypeParameters.Length = typeArgs.Length ->
            // Look up the field in the record's field list
            recordInfo.Fields
            |> List.tryFind (fun (name, _) -> name = fieldName)
            |> Option.map (fun (_, fieldType) -> instantiate recordInfo.TypeParameters typeArgs fieldType)
        | _ -> None
    | _ -> None

/// Look up field labels (all record types that have a field with this name)
let lookupFieldLabels (fieldName: string) (env: TypeEnv) : FieldRef list =
    Map.tryFind fieldName env.FieldLabels |> Option.defaultValue []
    |> List.filter (fun field ->
        let simpleName = field.RecordType.Name.Split('.') |> Array.last
        NR.candidateNames simpleName env.Resolution
        |> List.exists (fun path ->
            Map.tryFind path env.TypeDefs
            |> Option.exists (fun tycon -> tycon.Name = field.RecordType.Name && tycon.Module = field.RecordType.Module)))

/// Resolve record type from field labels.
/// Per clef-lang-spec inference-procedures.md: Field Label Resolution Algorithm
///
/// Steps:
/// 1. For each field f_i in the expression, get C_i = candidates(f_i)
/// 2. Compute intersection: I = C_1 ∩ C_2 ∩ ... ∩ C_n
/// 3. Disambiguate based on |I|
///
/// Returns Ok(recordType) or Error(diagnosticCode, message)
let resolveRecordTypeFromFields
    (fieldNames: string list)
    (typeQualifier: string option)
    (_range: SourceRange)
    (env: TypeEnv)
    : Result<NativeType, string * string> =

    if List.isEmpty fieldNames then
        Result.Error((DiagnosticCodes.CCS8701_NoFields, "Record expression must have at least one field"))
    else
        // Step 1: Get candidates for each field
        let candidateSets =
            fieldNames
            |> List.map (fun fieldName ->
                let candidates =
                    match typeQualifier with
                    | None -> lookupFieldLabels fieldName env
                    | Some qualifier ->
                        // A qualified record literal can name a type whose labels are not
                        // imported, including a RequireQualifiedAccess record.
                        match tryLookupTypeDef qualifier env with
                        | Some tycon ->
                            match tryLookupRecordDef tycon env with
                            | Some info ->
                                info.Fields |> List.mapi (fun index (name, ty) ->
                                    { RecordType = tycon; FieldName = name; FieldType = ty; FieldIndex = index })
                                |> List.filter (fun field -> field.FieldName = fieldName)
                            | None -> []
                        | None -> []
                (fieldName, candidates))

        // Check if any field has no candidates (undefined field label)
        let undefinedFields =
            candidateSets
            |> List.filter (fun (_, candidates) -> List.isEmpty candidates)
            |> List.map fst

        match undefinedFields with
        | first :: _ ->
            // CCS8702: Undefined field label
            Result.Error((DiagnosticCodes.CCS8702_UndefinedField,
                   sprintf "Field '%s' is not defined in any record type in scope" first))
        | [] ->
            // Step 2: Compute intersection
            // Extract record type names from each candidate set
            let typeNameSets =
                candidateSets
                |> List.map (fun (_, candidates) ->
                    candidates
                    |> List.map (fun fieldRef -> NominalTypeIdentity.ofConstructor fieldRef.RecordType)
                    |> Set.ofList)

            let intersection =
                match typeNameSets with
                | [] -> Set.empty
                | first :: rest -> List.fold Set.intersect first rest

            // Step 3: Apply type qualifier if present (e.g., { TypeName.field = value })
            let intersection =
                match typeQualifier with
                | Some qualifier ->
                    match tryLookupTypeDef qualifier env with
                    | Some tycon -> intersection |> Set.filter ((=) (NominalTypeIdentity.ofConstructor tycon))
                    | None -> Set.empty
                | None -> intersection

            // Step 4: Disambiguate
            match Set.count intersection with
            | 0 ->
                // CCS8703: Conflicting fields - no record type has all fields
                let fieldListStr = fieldNames |> String.concat ", "
                Result.Error((DiagnosticCodes.CCS8703_ConflictingFields,
                       sprintf "No record type has all fields: %s" fieldListStr))
            | 1 ->
                // Exactly one candidate - success!
                let typeName = Set.minElement intersection
                match Map.tryFind typeName env.RecordDefs with
                | Some recordInfo ->
                    // Spec Section 4.2: Use TApp for records (single representation invariant)
                    // ParamKinds is the single source of truth — fresh vars for generic records
                    let freshArgs = recordInfo.TypeParameters |> List.map (fun parameter -> freshInstanceOf parameter _range)
                    Result.Ok (NativeType.TApp(recordInfo.TypeCon, freshArgs))
                | None ->
                    // INTERNAL ERROR: Field label resolution found this type name,
                    // so it MUST exist in RecordDefs.
                    Result.Error((DiagnosticCodes.CCS8090_InternalInvariant,
                           sprintf "Internal error: field labels reference record type '%s' but it is not in RecordDefs" (NominalTypeIdentity.display typeName)))
            | _ ->
                // Completeness is a real source constraint for a fresh literal.
                // It can remove an owner with additional required fields, but
                // declaration order does not resolve multiple complete owners.
                let exactMatches =
                    intersection
                    |> Set.filter (fun typeName ->
                        match Map.tryFind typeName env.RecordDefs with
                        | Some info -> List.length info.Fields = List.length fieldNames
                        | None -> false)
                let admissible = if Set.isEmpty exactMatches then intersection else exactMatches
                match Set.toList admissible with
                | [typeName] ->
                    let recordInfo = env.RecordDefs[typeName]
                    let freshArgs = recordInfo.TypeParameters |> List.map (fun parameter -> freshInstanceOf parameter _range)
                    Result.Ok (NativeType.TApp(recordInfo.TypeCon, freshArgs))
                | _ ->
                    let typeNames = admissible |> Set.toList |> List.map NominalTypeIdentity.display |> String.concat ", "
                    Result.Error((DiagnosticCodes.CCS8704_AmbiguousFields,
                           sprintf "Field labels are ambiguous; could be any of: %s. Use type annotation or qualified field access." typeNames))

//-------------------------------------------------------------------------
// Constraint Management
//-------------------------------------------------------------------------

/// Add a constraint to the environment
let addConstraint (c: Constraint) (env: TypeEnv) : unit =
    // Solve equality before a local scheme escapes, retaining the constraint for the
    // service's canonical diagnostics and final member-constraint discharge.
    match c with
    | Constraint.Equals(left, right, range) ->
        Clef.Compiler.NativeTypedTree.Unify.tryUnify left right range |> ignore
    | _ -> ()
    env.Constraints := c :: !(env.Constraints)


/// Resolve a field's type, handling records directly and falling back to SRTP constraints.
/// This is the SINGLE entry point for field type resolution - used by both Identity.fs and Coordinator.fs.
//-------------------------------------------------------------------------
// Type Predicate Helpers
// Shared utilities for checking common type forms
//-------------------------------------------------------------------------

/// Check if a type is the string type
let isStringType (ty: NativeType) : bool =
    match ty with
    | NativeType.TApp(tycon, []) when tycon.Name = "string" -> true
    | _ -> false

/// Check if a type is an array type
let isArrayType (ty: NativeType) : bool =
    match ty with
    | NativeType.TApp(tycon, [_]) when tycon.Name = "array" -> true
    | _ -> false

/// Get the element type of an array type
let tryGetArrayElementType (ty: NativeType) : NativeType option =
    match ty with
    | NativeType.TApp(tycon, [elemType]) when tycon.Name = "array" -> Some elemType
    | _ -> None

/// Resolve the element type for index operations (array, string, or via constraint)
let resolveIndexElementType (objType: NativeType) (env: TypeEnv) (range: SourceRange) : NativeType =
    match objType with
    | NativeType.TApp(tc, [elemType]) when tc.Name = "array" || Types.isReadOnlyViewTypeCon tc -> elemType
    | _ when isStringType objType -> Types.charType
    | NativeType.TVar _ ->
        // An indexed receiver of unknown type is not taken to be an array.
        let message =
            "CCS source checking did not settle the receiver type of this indexed access: the receiver's type is not known at this point; annotate it."
        addDiagnostic {
            Severity = NativeDiagnosticSeverity.Error
            Code = DiagnosticCodes.CCS8711_UnsupportedConstraint
            Message = message
            Range = range
            RelatedNodes = []
            Reachability = ReachabilityContext.Unknown
        } env
        NativeType.TError message
    | _ ->
        let resultType = freshTypeVar range
        addConstraint (Constraint.HasMember(objType, "Item", resultType, range)) env
        resultType

let resolveFieldType (baseType: NativeType) (fieldName: string) (env: TypeEnv) (range: SourceRange) : NativeType =
    let resolvedType = applySubst baseType

    // 1. Check intrinsic members (string.Bytes, string.Length, array.Length)
    match fieldName with
    | "Bytes" when isStringType resolvedType -> NativeType.TApp(Types.arrayTyCon, [Types.intType])
    | "Length" when isStringType resolvedType ->
        Types.intType
    | "Length" when isArrayType resolvedType ->
        Types.intType
    | _ ->
        // 2. Try record field lookup (no SRTP needed for records)
        match tryResolveRecordFieldType resolvedType fieldName env with
        | Some fieldType -> fieldType
        | None ->
            let pending () =
                let ty = freshTypeVar range
                addConstraint (Constraint.HasMember(baseType, fieldName, ty, range)) env
                ty
            // Resolve a nominal label before generalization. Otherwise the
            // receiver and result escape as unrelated quantified variables,
            // losing the record's field (including its measure) relationship.
            match resolvedType with
            | NativeType.TVar _ ->
                let candidates =
                    lookupFieldLabels fieldName env
                    |> List.distinctBy (fun field -> field.RecordType.Name, field.RecordType.Module)
                match candidates with
                | [field] ->
                    match tryLookupRecordDef field.RecordType env with
                    | Some record when record.TypeCon.Module = field.RecordType.Module ->
                        let arguments = record.TypeParameters |> List.map (fun parameter -> freshInstanceOf parameter range)
                        let receiver = NativeType.TApp(record.TypeCon, arguments)
                        match tryResolveRecordFieldType receiver fieldName env with
                        | Some result ->
                            addConstraint (Constraint.Equals(baseType, receiver, range)) env
                            result
                        | None -> pending ()
                    | _ -> pending ()
                | [] -> pending ()
                | _ ->
                    addDiagnostic {
                        Severity = NativeDiagnosticSeverity.Error
                        Code = DiagnosticCodes.CCS8704_AmbiguousFields
                        Message = sprintf "Field '%s' belongs to multiple visible record types; qualify the receiver type." fieldName
                        Range = range
                        RelatedNodes = []
                        Reachability = ReachabilityContext.Unknown
                    } env
                    pending ()
            | _ -> pending ()

/// Settle actual member relations without choosing a nominal owner for an unknown receiver.
/// A result may become the receiver of another relation, hence the fixed point.
let dischargeMemberConstraints (env: TypeEnv) (constraints: Constraint list) =
    let memberOf ty name =
        match name with
        | "Bytes" when isStringType ty -> Some (NativeType.TApp(Types.arrayTyCon, [Types.intType]))
        | "Length" when isStringType ty || isArrayType ty -> Some Types.intType
        | _ -> tryResolveRecordFieldType ty name env
    let rec loop pending errors =
        let mutable progress = false
        let mutable remaining = []
        let mutable errors = errors
        let mutable supports = []
        for constraint' in pending do
            match constraint' with
            | Constraint.HasMember(receiver, name, result, range) ->
                // One support type and member name denotes one field result, including
                // while the receiver is still unknown. Two incompatible declarations
                // of that result cannot be hidden in a quantified inline template.
                let receiver = canonicalizeVars receiver
                match supports |> List.tryPick (fun (previous, previousName, previousResult) ->
                    if previous = receiver && previousName = name then Some previousResult else None) with
                | Some previous ->
                    match Clef.Compiler.NativeTypedTree.Unify.tryUnify previous result range with
                    | Result.Ok () -> ()
                    | Result.Error error -> errors <- error :: errors
                | None -> supports <- (receiver, name, result) :: supports
                match memberOf (applySubst receiver) name with
                | Some actual ->
                    progress <- true
                    match Clef.Compiler.NativeTypedTree.Unify.tryUnify result actual range with
                    | Result.Ok () -> ()
                    | Result.Error error -> errors <- error :: errors
                | None -> remaining <- constraint' :: remaining
            | _ -> ()
        if progress && not remaining.IsEmpty then loop (List.rev remaining) errors
        else List.rev errors, List.rev remaining
    loop (constraints |> List.filter (function Constraint.HasMember _ -> true | _ -> false)) []

let isGeneralizedMemberConstraint (env: TypeEnv) constraint' =
    env.GeneralizedMemberConstraints.Value |> List.exists (fun original -> obj.ReferenceEquals(original, constraint'))

let private inferenceIds ty =
    let ty = applySubst ty
    Set.union (freeTypeVars ty) (freeMeasureVars ty |> List.map _.Id |> Set.ofList)

let private memberTypes = function
    | Constraint.HasMember(receiver, _, result, _) -> [receiver; result]
    | _ -> []

let private memberIds constraint' = memberTypes constraint' |> List.map inferenceIds |> Set.unionMany

let private pendingMembers env =
    dischargeMemberConstraints env env.Constraints.Value |> snd
    |> List.filter (isGeneralizedMemberConstraint env >> not)

/// Constraint-connected variables share the same generalization decision. Ordinary unresolved
/// member lookup remains pending; inline schemes retain its complete receiver/result relation.
let memberGeneralizationExclusions (env: TypeEnv) allowMembers excluded =
    let pending = pendingMembers env
    let initial = if allowMembers then excluded else Set.union excluded (pending |> List.map memberIds |> Set.unionMany)
    let rec close current =
        let next =
            pending |> List.fold (fun current constraint' ->
                let related = memberIds constraint'
                if Set.intersect current related |> Set.isEmpty then current else Set.union current related) current
        if next = current then current else close next
    close initial

let private generalizeWithMembers allowMembers (env: TypeEnv) ty =
    let pending = pendingMembers env
    let excluded =
        Seq.append (Map.values env.BindingTypes) (Map.values env.ImplicitPeerBindings |> Seq.map _.Type)
        |> Seq.map inferenceIds |> Set.unionMany
        |> memberGeneralizationExclusions env allowMembers
    // A chained relation can contain an intermediate variable absent from the public arrow.
    // It remains quantified with the relation rather than escaping as shared scratch state.
    let rec relatedTo ids =
        let related = pending |> List.filter (fun c -> not (Set.isEmpty (Set.intersect ids (memberIds c))))
        let expanded = Set.union ids (related |> List.map memberIds |> Set.unionMany)
        if expanded = ids then related else relatedTo expanded
    let related = if allowMembers then relatedTo (inferenceIds ty) else []
    let allTypes = ty :: (related |> List.collect memberTypes)
    match generalizeType excluded (NativeType.TTuple(allTypes, false)) with
    | NativeType.TForall(parameters, NativeType.TTuple(body :: _, false)) ->
        let quantified = parameters |> List.map _.Id |> Set.ofList
        for constraint' in related do
            let ids = memberIds constraint'
            let unknownReceiver =
                match constraint' with
                | Constraint.HasMember(receiver, _, _, _) ->
                    match applySubst receiver with NativeType.TVar _ -> true | _ -> false
                | _ -> false
            if unknownReceiver && not ids.IsEmpty && Set.isSubset ids quantified then
                let owner = parameters |> List.find (fun parameter -> Set.contains parameter.Id ids)
                let retained =
                    match constraint' with
                    | Constraint.HasMember(receiver, name, result, range) ->
                        Constraint.HasMember(canonicalizeVars receiver, name, canonicalizeVars result, range)
                    | _ -> constraint'
                owner.Constraints <- retained :: owner.Constraints
                env.GeneralizedMemberConstraints.Value <- constraint' :: env.GeneralizedMemberConstraints.Value
        NativeType.TForall(parameters, body)
    | NativeType.TTuple(body :: _, false) -> body
    | _ -> failwith "Generalization changed its aggregate type shape"

let generalizeInEnv env ty = generalizeWithMembers false env ty
let generalizeInlineInEnv env ty = generalizeWithMembers true env ty

/// Instantiate every relational premise with the SAME argument substitution as the arrow.
/// Copying each parameter's original constraints would retain declaration variables and couple uses.
let instantiateMemberConstraints (env: TypeEnv) parameters arguments range =
    parameters |> List.collect (fun (parameter: TypeParam) -> parameter.Constraints)
    |> List.distinct
    |> List.iter (function
        | Constraint.HasMember(receiver, name, result, _) ->
            let instantiate ty = NativeTypes.instantiate parameters arguments (canonicalizeVars ty)
            addConstraint (Constraint.HasMember(instantiate receiver, name, instantiate result, range)) env
        | _ -> ())

let instantiateSchemeWithArguments env ty range =
    let actual, instance = instantiateTForallWithArguments ty range
    match instance with
    | Some(NativeType.TForall(parameters, _), arguments) -> instantiateMemberConstraints env parameters arguments range
    | _ -> ()
    actual, instance

let instantiateScheme env ty range = instantiateSchemeWithArguments env ty range |> fst

//-------------------------------------------------------------------------
// Attribute Helpers
//-------------------------------------------------------------------------

/// Check if a binding has the [<EntryPoint>] attribute
/// Per F# spec: The entry point function should have signature: string[] -> int
let hasEntryPointAttribute (attrs: SynAttributes) : bool =
    attrs |> List.exists (fun attrList ->
        attrList.Attributes |> List.exists (fun attr ->
            match attr.TypeName.LongIdent with
            | [id] -> id.idText = "EntryPoint" || id.idText = "EntryPointAttribute"
            | _ -> false
        )
    )

/// Check if a binding has the [<HardwareModule>] attribute
/// Marks a binding as the top-level hardware module for FPGA targets.
let hasHardwareModuleAttribute (attrs: SynAttributes) : bool =
    attrs |> List.exists (fun attrList ->
        attrList.Attributes |> List.exists (fun attr ->
            match attr.TypeName.LongIdent with
            | [id] -> id.idText = "HardwareModule" || id.idText = "HardwareModuleAttribute"
            | _ -> false
        )
    )

/// Check if a binding has the [<KernelModule>] attribute
/// Marks a binding as the top-level compute kernel for NPU targets.
let hasKernelModuleAttribute (attrs: SynAttributes) : bool =
    attrs |> List.exists (fun attrList ->
        attrList.Attributes |> List.exists (fun attr ->
            match attr.TypeName.LongIdent with
            | [id] -> id.idText = "KernelModule" || id.idText = "KernelModuleAttribute"
            | _ -> false
        )
    )

/// Check if a binding has the [<Literal>] attribute
/// Per F# spec: Literal bindings must be initialized with constant expressions.
/// Values are substituted at use sites during name resolution.
let hasLiteralAttribute (attrs: SynAttributes) : bool =
    attrs |> List.exists (fun attrList ->
        attrList.Attributes |> List.exists (fun attr ->
            match attr.TypeName.LongIdent with
            | [id] -> id.idText = "Literal" || id.idText = "LiteralAttribute"
            | _ -> false
        )
    )

/// Extract pin logical name from [<Pin("name")>] attribute on a record field.
/// Returns a single-element list for consistency with extractPinsAttribute.
let extractPinAttribute (attrs: SynAttributes) : string list =
    attrs |> List.collect (fun attrList ->
        attrList.Attributes |> List.choose (fun attr ->
            match attr.TypeName.LongIdent with
            | [id] when id.idText = "Pin" || id.idText = "PinAttribute" ->
                match attr.ArgExpr with
                | SynExpr.Paren(SynExpr.Const(SynConst.String(pinName, _, _), _), _, _, _) -> Some pinName
                | SynExpr.Const(SynConst.String(pinName, _, _), _) -> Some pinName
                | _ -> None
            | _ -> None
        )
    )

/// Extract pin logical names from [<Pins("a","b","c")>] attribute on a record field.
/// Returns multiple names for multi-pin groups (e.g., RGB LED channels).
let extractPinsAttribute (attrs: SynAttributes) : string list =
    attrs |> List.collect (fun attrList ->
        attrList.Attributes |> List.collect (fun attr ->
            match attr.TypeName.LongIdent with
            | [id] when id.idText = "Pins" || id.idText = "PinsAttribute" ->
                match attr.ArgExpr with
                | SynExpr.Paren(SynExpr.Tuple(_, exprs, _, _), _, _, _) ->
                    exprs |> List.choose (fun expr ->
                        match expr with
                        | SynExpr.Const(SynConst.String(pinName, _, _), _) -> Some pinName
                        | _ -> None
                    )
                | SynExpr.Paren(SynExpr.Const(SynConst.String(pinName, _, _), _), _, _, _) ->
                    [pinName]
                | _ -> []
            | _ -> []
        )
    )

/// Extract all pin names from [<Pin>] or [<Pins>] attributes on a record field.
let extractFieldPinNames (attrs: SynAttributes) : string list =
    match extractPinAttribute attrs with
    | pins when not (List.isEmpty pins) -> pins
    | _ -> extractPinsAttribute attrs

/// Extract library and symbol from [<FidelityExtern("library", "symbol")>] attribute.
/// Returns (library, symbol) option. Used for Farscape-generated native bindings.
let extractFidelityExternAttribute (attrs: SynAttributes) : (string * string) option =
    attrs |> List.tryPick (fun attrList ->
        attrList.Attributes |> List.tryPick (fun attr ->
            match attr.TypeName.LongIdent with
            | [id] when id.idText = "FidelityExtern" || id.idText = "FidelityExternAttribute" ->
                match attr.ArgExpr with
                | SynExpr.Paren(SynExpr.Tuple(_, [SynExpr.Const(SynConst.String(library, _, _), _);
                                                   SynExpr.Const(SynConst.String(symbol, _, _), _)], _, _), _, _, _) ->
                    Some (library, symbol)
                | _ -> None
            | _ -> None
        )
    )

//-------------------------------------------------------------------------
// BCL Rejection - CRITICAL
// BCL types/namespaces are NEVER allowed in Clef
//-------------------------------------------------------------------------

/// Check if a name references BCL (Base Class Library) namespaces
/// BCL references are FORBIDDEN in Clef - they require .NET runtime
let isBclReference (name: string) : bool =
    // Only definitively BCL prefixes - no library-aware heuristics
    name.StartsWith("System.") ||
    name.StartsWith("Microsoft.") ||
    name.StartsWith("mscorlib.") ||
    name.StartsWith("netstandard.") ||
    // Unchecked module - commonly used without full qualification
    name.StartsWith("Unchecked.") ||
    name = "Unchecked"

/// Check if a name is specifically Unchecked.* (needs special error message)
let isUncheckedReference (name: string) : bool =
    name.StartsWith("Unchecked.") || name = "Unchecked"

/// Emit CCS8083: Unchecked.defaultof not allowed in Clef
let addUncheckedError (name: string) (r: range) (env: TypeEnv) : unit =
    addNativeError DiagnosticCodes.CCS8083_UncheckedDefault r
        $"'{name}' is not available in Clef. Unchecked.defaultof requires runtime type information. Use explicit initialization, CCS intrinsics, or NativeDefault.zeroed instead." env

/// Emit CCS8080: BCL reference not allowed in Clef
let addBclError (name: string) (r: range) (env: TypeEnv) : unit =
    if isUncheckedReference name then
        addUncheckedError name r env
    else
        addNativeError DiagnosticCodes.CCS8080_BclReferenceNotAllowed r
            $"BCL reference '{name}' is not available in Clef. The .NET Base Class Library requires the .NET runtime. Use Alloy library equivalents instead." env

//-------------------------------------------------------------------------
// SynType → NativeType Boundary Conversion
// This is the ONLY place SynType is converted to NativeType.
// SynType is transient - it exists only at the parser boundary.
// After conversion here, only NativeType propagates through type checking.
//-------------------------------------------------------------------------

/// Resolve a built-in type constructor to its NativeType factory.
/// These are NTU types with dedicated NativeType constructors (not TApp).
/// Returns None if not a built-in type constructor.
let private tryResolveBuiltinTypeConstructor env range (name: string) (args: NativeType list) : NativeType option =
    match name, args with
    // Byref family
    | "byref", [elem] -> Some (NativeType.TByref(elem, ByrefKind.InOut))
    | "inref", [elem] -> Some (NativeType.TByref(elem, ByrefKind.In))
    | "outref", [elem] -> Some (NativeType.TByref(elem, ByrefKind.Out))
    // Collection types with dedicated constructors
    | "Lazy", [elem] -> Some (NativeType.TLazy elem)
    | "seq", [elem] -> Some (NativeType.TSeq elem)
    | "list", [elem] -> Some (NativeType.TList elem)
    | "Map", [k; v] -> Some (NativeType.TMap(k, v))
    | "Set", [elem] -> Some (NativeType.TSet elem)
    // C-04: array is NTUarray/FatPointer — already carried by arrayTyCon and
    // every Array.* intrinsic; this makes it denotable in a signature.
    | "array", [elem] -> Some (NativeType.TApp(Types.arrayTyCon, [elem]))
    // Native callback signatures use the same constructor as FnPtr intrinsics.
    | "FnPtr", [signature] ->
        match applySubst signature with
        | NativeType.TFun _ | NativeType.TVar _ -> Some (NativeType.TApp(Types.fnPtrTyCon, [signature]))
        | _ ->
            let message = "FnPtr requires a function signature; its payload cannot be an integer, handle, aggregate or another FnPtr."
            addNativeError DiagnosticCodes.CCS8096_ClosedCallbackDeclaration range message env
            Some (NativeType.TError message)
    | "CHandle", [pointee] -> Some (NativeType.TApp(Types.cHandleTyCon, [pointee]))
    | "Mmio8", [] -> Some (NativeType.TApp(Types.mmio8TyCon, []))
    | "Mmio16", [] -> Some (NativeType.TApp(Types.mmio16TyCon, []))
    | "Mmio32", [] -> Some (NativeType.TApp(Types.mmio32TyCon, []))
    | "BorrowedView", [schema] -> Some (NativeType.TApp(Types.borrowedViewTyCon, [schema]))
    | "ReadOnlyView", [elem] -> Some (NativeType.TApp(Types.readOnlyViewTyCon, [elem]))
    | "Async", [elem] -> Some (NativeTypes.Types.mkAsyncType elem)
    | "Region", [] -> Some NativeTypes.Types.regionType
    | "Ptr", elem :: _ -> Some (NativeType.TApp(NativeTypes.Types.arrayTyCon, [elem]))
    // Built-in discriminated union type constructors
    | "option",  [elem]      -> Some (NativeType.TApp(optionTycon,  [elem]))
    | "voption", [elem]      -> Some (NativeType.TApp(voptionTycon, [elem]))
    | "Result",  [ok; err]   -> Some (NativeType.TApp(resultTycon,  [ok; err]))
    // The quotation type is an intrinsic constructor (D9): `Expr<ty>` is the type of `<@ e @>`
    // where `e : ty`; there is no quotations library.
    | "Expr", [elem] -> Some (NativeType.TApp(Types.exprTyCon, [elem]))
    // Not a built-in type constructor
    | _ -> None

/// Resolve a type name to NativeType via NTU lookup.
/// Checks: TypeAbbrevs, TypeDefs, then NTU primitives.
let private resolveTypeName (name: string) (env: TypeEnv) : NativeType option =
    // Select the nearest declaration across both categories before interpreting it.
    // An imported abbreviation cannot outrank a local nominal declaration.
    let declaration =
        NR.candidateNames name env.Resolution |> List.tryPick (fun path ->
            match Map.tryFind path env.TypeAbbrevs with
            | Some ty -> Some (Choice1Of2 ty)
            | None -> Map.tryFind path env.TypeDefs |> Option.map Choice2Of2)
    match declaration with
    | Some (Choice1Of2 ty) -> Some ty
    | Some (Choice2Of2 tyCon) ->
        // A fresh variable per parameter, in the parameter's sort (design a.2).
        let args =
            tyCon.ParamKinds
            |> List.map (function
                | TypeParamKind.Type -> freshTypeVar dummyRange
                | TypeParamKind.Measure -> NativeType.TMeasure (Dimension.ofVar (freshMeasureVar None))
                // No declared constructor takes a carrier parameter: carrier variables are
                // the operator schemes' (design c), never a constructor's position.
                | TypeParamKind.Carrier -> failwith $"resolveTypeName: constructor {tyCon.Name} declares a carrier-kinded parameter: kind violation")
        Some (NativeType.TApp(tyCon, args))
    | None ->
        // 3. NTU primitives: a numeric spelling reads the one spelling table (sequence CS-5);
        //    the non-numeric primitives are named here.
        match NativeTypes.Types.tryNumericTyConOfName name with
        | Some carrier -> Some (NativeTypes.Types.numericType carrier)
        | None ->
            match name with
            | "Mmio8" -> Some (NativeType.TApp(Types.mmio8TyCon, []))
            | "Mmio16" -> Some (NativeType.TApp(Types.mmio16TyCon, []))
            | "Mmio32" -> Some (NativeType.TApp(Types.mmio32TyCon, []))
            | "Region" -> Some NativeTypes.Types.regionType
            | "bool" -> Some NativeTypes.Types.boolType
            | "char" -> Some NativeTypes.Types.charType
            | "string" -> Some NativeTypes.Types.stringType
            | "unit" -> Some NativeTypes.Types.unitType
            | "decimal" -> Some NativeTypes.Types.decimalType
            // The bare quotation type, the type of `<@@ e @@>`: `Expr<ty>` for a fresh `ty` (D9).
            | "Expr" -> Some (NativeType.TApp(NativeTypes.Types.exprTyCon, [ freshTypeVar dummyRange ]))
            | _ -> None

//-------------------------------------------------------------------------
// Measure syntax → Dimension: the one translator (design a.4)
//-------------------------------------------------------------------------
//
// Reached (sequence CS-4) from the type-position resolver below (`resolveSynType`: a numeric
// carrier applied to arguments, a measure-sorted constructor position), from the literal resolver
// (Literals.fs, `SynConst.Measure`) and from the `[<Measure>] type` declaration arm
// (NativeService.fs, abbreviation bodies), so that no two paths can disagree.

// The bound on a written or reached exponent is the algebra's, `measureExponentBound`
// (DimensionAlgebra.fs). Every product the translator forms adds two bounded exponents
// (|e1 + e2| <= 2^16) and every power multiplies a bounded exponent by a bounded written one
// (|n * e| <= 2^30), so no translation step can overflow before its result is checked against the
// bound again, and every stored expansion is within it. The unifier bounds the bindings `solveDim`
// produces and the resolved sides of every equation (Unify.fs). An exponent past the bound is
// refused with the CCS8048 family (`MeasureFailure.ExponentOutOfRange`), never wrapped.

/// The code (from `DiagnosticCodes`), the message (design (f), verbatim) and the range of a measure
/// failure: the one projection from the failure value to a diagnostic.
let describeMeasureFailure (failure: MeasureFailure) : string * string * range =
    match failure with
    | MeasureFailure.NotInScope(name, r) ->
        DiagnosticCodes.CCS8042_MeasureNotInScope,
        $"'{name}' is not a measure in scope",
        r
    | MeasureFailure.Cyclic(name, chain, r) ->
        let chainText = String.concat " -> " chain
        DiagnosticCodes.CCS8043_CyclicMeasureAbbreviation,
        $"Measure abbreviation '{name}' is cyclic: {chainText}",
        r
    | MeasureFailure.VariableInLiteral(_, r) ->
        DiagnosticCodes.CCS8044_MeasureVariableInLiteral,
        "A measure variable may not appear in a literal's measure annotation; use '_'",
        r
    | MeasureFailure.SortMismatch(arg, r) ->
        DiagnosticCodes.CCS8045_MeasureSortMismatch,
        $"'{arg}' is a type where a measure is required, or a measure where a type is required",
        r
    | MeasureFailure.NoDimension(ty, r) ->
        DiagnosticCodes.CCS8046_NoDimension,
        $"'{ty}' carries no dimension; a measure cannot be applied to it",
        r
    | MeasureFailure.RationalExponent(rational, r) ->
        DiagnosticCodes.CCS8048_RationalMeasureExponent,
        $"Rational measure exponent '{rational}' is not supported; exponents are integers",
        r
    | MeasureFailure.ExponentOutOfRange(n, r) ->
        DiagnosticCodes.CCS8048_RationalMeasureExponent,
        $"Measure exponent '{n}' is not representable; exponents are integers of magnitude at most {measureExponentBound}",
        r
    | MeasureFailure.Parameterised(_, r) ->
        DiagnosticCodes.CCS8049_ParameterisedMeasureDefinition,
        "A measure definition may not have type or measure parameters",
        r
    | MeasureFailure.ArityMismatch(tycon, given, r) ->
        DiagnosticCodes.CCS8050_MeasureArityMismatch,
        $"'{tycon}' takes one measure argument; {given} were given",
        r

/// Record a measure failure through the environment's diagnostics, at the failure's own range, the
/// way CCS8018 is recorded for a refused literal (Literals.fs).
let addMeasureFailure (failure: MeasureFailure) (env: TypeEnv) : unit =
    let code, message, r = describeMeasureFailure failure
    addNativeError code r message env

/// The syntax forms read in the measure sort (design a.4).
[<RequireQualifiedAccess>]
type MeasureSyntax =
    /// The annotation of a constant, `1.0<kg m / s^2>`: the `SynMeasure` of `SynConst.Measure`.
    | Measure of SynMeasure
    /// A type argument written where a measure is required, the argument of `float<kg m / s^2>`:
    /// read entirely in the measure sort, as every argument of a numeric carrier is.
    | Type of SynType
    /// The whole argument list written on a type constructor, `float<m>`, `bool<m>`. The constructor
    /// decides: a numeric carrier takes exactly one measure (CCS8050 otherwise), a constructor whose
    /// sole parameter is measure-sorted likewise, a constructor with no parameter carries no
    /// dimension (CCS8046), and one with a type-sorted position is a sort mismatch (CCS8045); a
    /// constructor with several measure-sorted positions is read positionally by the resolver,
    /// through `Type`, and never through this form.
    | Applied of tycon: TypeConRef * args: SynType list * range: range

/// What a translation threads: the named measure variables in scope (`'u` read twice is one
/// variable) and the supply of fresh ones. A value: every step returns the context it leaves.
type MeasureContext = { Scope: Map<string, MeasureVar>; Supply: MeasureSupply }

module MeasureContext =

    /// No named variable in scope; fresh variables numbered from `first`.
    let startingAt (first: int) : MeasureContext =
        { Scope = Map.empty; Supply = MeasureSupply.startingAt first }

/// A rational constant as written, for a message.
let rec private renderRational (c: SynRationalConst) : string =
    match c with
    | SynRationalConst.Integer(n, _) -> string n
    | SynRationalConst.Rational(n, _, _, d, _, _) -> $"{n}/{d}"
    | SynRationalConst.Negate(inner, _) -> "-" + renderRational inner
    | SynRationalConst.Paren(inner, _) -> "(" + renderRational inner + ")"

/// A type syntax node as a message names it. Presentation only; nothing reads it back.
let rec private renderSynType (t: SynType) : string =
    let idents (ids: Ident list) = ids |> List.map (fun i -> i.idText) |> String.concat "."
    let args (ts: SynType list) = ts |> List.map renderSynType |> String.concat ", "
    match t with
    | SynType.LongIdent(SynLongIdent(ids, _, _)) -> idents ids
    | SynType.App(head, _, typeArgs, _, _, true, _) ->
        typeArgs @ [ head ] |> List.map renderSynType |> String.concat " "
    | SynType.App(head, _, typeArgs, _, _, false, _) -> renderSynType head + "<" + args typeArgs + ">"
    | SynType.LongIdentApp(head, SynLongIdent(ids, _, _), _, typeArgs, _, _, _) ->
        renderSynType head + "." + idents ids + "<" + args typeArgs + ">"
    | SynType.Tuple(_, segments, _) ->
        segments
        |> List.map (function
            | SynTupleTypeSegment.Type ty -> renderSynType ty
            | SynTupleTypeSegment.Star _ -> "*"
            | SynTupleTypeSegment.Slash _ -> "/")
        |> String.concat " "
    | SynType.AnonRecd(_, fields, _) ->
        "{| " + (fields |> List.map (fun (id, ty) -> id.idText + ": " + renderSynType ty) |> String.concat "; ") + " |}"
    | SynType.Array(rank, elem, _) -> renderSynType elem + "[" + String.replicate (rank - 1) "," + "]"
    | SynType.Fun(a, r, _, _) -> renderSynType a + " -> " + renderSynType r
    | SynType.Var(SynTypar(id, _, _), _) -> "'" + id.idText
    | SynType.Anon _ -> "_"
    | SynType.WithGlobalConstraints(inner, _, _)
    | SynType.HashConstraint(inner, _)
    | SynType.WithNull(inner, _, _, _)
    | SynType.SignatureParameter(_, _, _, inner, _) -> renderSynType inner
    | SynType.MeasurePower(b, e, _) -> renderSynType b + "^" + renderRational e
    | SynType.StaticConstant(SynConst.Int32 n, _) -> string n
    | SynType.StaticConstant(_, _) -> "constant"
    | SynType.StaticConstantNull _ -> "null"
    | SynType.StaticConstantExpr _ -> "const expression"
    | SynType.StaticConstantNamed(SynType.LongIdent(SynLongIdent(ids, _, _)), value, _) -> idents ids + " = " + renderSynType value
    | SynType.StaticConstantNamed(_, value, _) -> renderSynType value
    | SynType.Paren(inner, _) -> "(" + renderSynType inner + ")"
    | SynType.Intersection(_, types, _, _) -> args types
    | SynType.Or(l, r, _, _) -> renderSynType l + " or " + renderSynType r
    | SynType.FromParseError _ -> "?"

/// The integer a written exponent denotes, within `measureExponentBound`. A rational form anywhere
/// in it is CCS8048; an integer past the bound is the CCS8048 family. Read in `int64` so that the
/// negation of any `int32` is exact before the bound is applied.
let private exponentOf (written: SynRationalConst) (r: range) : Result<int, MeasureFailure> =
    let rec value (c: SynRationalConst) : Result<int64, MeasureFailure> =
        match c with
        | SynRationalConst.Integer(n, _) -> Ok(int64 n)
        | SynRationalConst.Rational _ -> Result.Error(MeasureFailure.RationalExponent(renderRational written, r))
        | SynRationalConst.Negate(inner, _) -> value inner |> Result.map (fun v -> -v)
        | SynRationalConst.Paren(inner, _) -> value inner
    value written
    |> Result.bind (fun v ->
        if abs v > int64 measureExponentBound then
            Result.Error(MeasureFailure.ExponentOutOfRange(renderRational written, r))
        else
            Ok(int v))

/// The dimension unchanged if every exponent is within the bound, else the CCS8048 family naming the
/// exponent reached.
let private bounded (r: range) (d: Dimension) : Result<Dimension, MeasureFailure> =
    match exponentsOf d |> List.tryFind (fun e -> abs e > measureExponentBound) with
    | Some e -> Result.Error(MeasureFailure.ExponentOutOfRange(string e, r))
    | None -> Ok d

/// The bare names a measure syntax mentions, last segment of each written path: what registration
/// orders a declaration group by (`MeasureEnv.registerGroup`). Syntax-aware, so it lives beside the
/// translator; it reads the same forms the translator reads and nothing else.
let measureReferences (syntax: MeasureSyntax) : string list =
    let last (ids: Ident list) = ids |> List.tryLast |> Option.map (fun i -> i.idText) |> Option.toList
    let rec ofMeasure (m: SynMeasure) : string list =
        match m with
        | SynMeasure.Named(ids, _) -> last ids
        | SynMeasure.Product(m1, _, m2, _) -> ofMeasure m1 @ ofMeasure m2
        | SynMeasure.Seq(ms, _) -> ms |> List.collect ofMeasure
        | SynMeasure.Divide(m1, _, m2, _) -> (m1 |> Option.map ofMeasure |> Option.defaultValue []) @ ofMeasure m2
        | SynMeasure.Power(m1, _, _, _) -> ofMeasure m1
        | SynMeasure.Paren(inner, _) -> ofMeasure inner
        | SynMeasure.One _ | SynMeasure.Anon _ | SynMeasure.Var _ -> []
    let rec ofType (t: SynType) : string list =
        match t with
        | SynType.LongIdent(SynLongIdent(ids, _, _)) -> last ids
        | SynType.App(head, _, args, _, _, true, _) -> (args @ [ head ]) |> List.collect ofType
        | SynType.Tuple(_, segments, _) ->
            segments |> List.collect (function SynTupleTypeSegment.Type ty -> ofType ty | _ -> [])
        | SynType.MeasurePower(b, _, _) -> ofType b
        | SynType.Paren(inner, _) -> ofType inner
        | _ -> []
    match syntax with
    | MeasureSyntax.Measure m -> ofMeasure m
    | MeasureSyntax.Type t -> ofType t
    | MeasureSyntax.Applied(_, args, _) -> args |> List.collect ofType

/// The names of the measure variables a type annotation writes in measure positions (the
/// arguments of a numeric carrier or of a measure-parameterised constructor, a measure power):
/// what a binding's scope is minted from. Reads the same forms the translator reads.
let measureVariableNames (env: TypeEnv) (t: SynType) : string list =
    let rec inMeasure (t: SynType) : string list =
        match t with
        | SynType.Var(SynTypar(id, _, _), _) -> [ id.idText ]
        | SynType.App(head, _, args, _, _, true, _) -> (args @ [ head ]) |> List.collect inMeasure
        | SynType.Tuple(_, segments, _) ->
            segments |> List.collect (function SynTupleTypeSegment.Type ty -> inMeasure ty | _ -> [])
        | SynType.MeasurePower(b, _, _) -> inMeasure b
        | SynType.Paren(inner, _) -> inMeasure inner
        | _ -> []
    let headTakesMeasures (head: SynType) : bool =
        match head with
        | SynType.LongIdent(SynLongIdent(ids, _, _)) ->
            let name = ids |> List.map (fun i -> i.idText) |> String.concat "."
            (NativeTypes.Types.tryNumericTyConOfName name).IsSome
            || (match tryLookupTypeDef name env with
                | Some tc -> tc.ParamKinds |> List.exists (fun k -> k = TypeParamKind.Measure)
                | None -> false)
        | _ -> false
    let rec inType (t: SynType) : string list =
        match t with
        | SynType.App(head, _, args, _, _, false, _) when headTakesMeasures head -> args |> List.collect inMeasure
        | SynType.App(head, _, args, _, _, _, _) -> (head :: args) |> List.collect inType
        | SynType.LongIdentApp(head, _, _, args, _, _, _) -> (head :: args) |> List.collect inType
        | SynType.Fun(a, r, _, _) -> inType a @ inType r
        | SynType.Tuple(_, segments, _) ->
            segments |> List.collect (function SynTupleTypeSegment.Type ty -> inType ty | _ -> [])
        | SynType.Array(_, elem, _) -> inType elem
        | SynType.Paren(inner, _) -> inType inner
        | SynType.MeasurePower(b, _, _) -> inMeasure b
        | SynType.WithGlobalConstraints(inner, _, _)
        | SynType.HashConstraint(inner, _)
        | SynType.WithNull(inner, _, _, _)
        | SynType.SignatureParameter(_, _, _, inner, _) -> inType inner
        | _ -> []
    inType t |> List.distinct

/// The environment of a binding whose annotations write the measure variables `names`: each name
/// not already in scope is minted once, so every annotation of the binding, and every annotation
/// in its body, reads the same variable.
let withMeasureScope (env: TypeEnv) (names: string list) : TypeEnv =
    let scope =
        names
        |> List.fold
            (fun (scope: Map<string, MeasureVar>) name ->
                if Map.containsKey name scope then scope
                else Map.add name (freshMeasureVar (Some name)) scope)
            env.MeasureScope
    { env with MeasureScope = scope }

/// One translation from measure syntax to a `Dimension`, covering every row of the design (a.4)
/// table, reached (from CS-4) by the type-position resolver, the literal resolver and the
/// abbreviation registration so that no two paths can disagree. Pure: the environment is read
/// (`Measures` for names, the type tables to tell CCS8045 from CCS8042), the context is threaded,
/// and every refusal is a `MeasureFailure` value; no dimension is ever fabricated.
///
/// Rows: a name → `Measures` lookup (absent: CCS8042; found as a type: CCS8045); juxtaposition,
/// `*`, and `,`-free tuple segments → `mul`; `/` and a `Slash` segment → `inv` of what follows it,
/// as F# reads `m / s / kg` as `m s^-1 kg^-1`; `^n` → `pow n` (rational: CCS8048; past the bound:
/// CCS8048 family); `1` → `one`; `_` → a fresh anonymous variable; `'u` → the in-scope variable of
/// that name, else a fresh named one that the rest of the translation shares; a numeric carrier
/// applied to other than one argument → CCS8050; a measure applied to a type that carries no
/// dimension → CCS8046; a type where a measure is required → CCS8045.
let dimensionOfSyntax
    (env: TypeEnv)
    (ctx: MeasureContext)
    (syntax: MeasureSyntax)
    : Result<Dimension * MeasureContext, MeasureFailure> =

    /// A reading of one syntax node against a context.
    let inverted (read: MeasureContext -> Result<Dimension * MeasureContext, MeasureFailure>) =
        fun ctx -> read ctx |> Result.map (fun (d, ctx) -> Dimension.inv d, ctx)

    /// The product of the readings, left to right, each result checked against the bound.
    let productOf (r: range) (ctx: MeasureContext) (reads: (MeasureContext -> Result<Dimension * MeasureContext, MeasureFailure>) list) =
        reads
        |> List.fold
            (fun acc read ->
                acc
                |> Result.bind (fun (d, ctx) ->
                    read ctx
                    |> Result.bind (fun (d', ctx) -> bounded r (Dimension.mul d d') |> Result.map (fun d -> d, ctx))))
            (Ok(Dimension.one, ctx))

    let powerOf (r: range) (written: SynRationalConst) (read: MeasureContext -> Result<Dimension * MeasureContext, MeasureFailure>) (ctx: MeasureContext) =
        exponentOf written r
        |> Result.bind (fun n ->
            read ctx
            |> Result.bind (fun (d, ctx) -> bounded r (Dimension.pow n d) |> Result.map (fun d -> d, ctx)))

    let named (path: string list) (r: range) (ctx: MeasureContext) =
        match tryLookupMeasure path env with
        | Some def -> Ok(MeasureDef.dimension def, ctx)
        | None ->
            let name = String.concat "." path
            match resolveTypeName name env with
            | Some _ -> Result.Error(MeasureFailure.SortMismatch(name, r))
            | None -> Result.Error(MeasureFailure.NotInScope(name, r))

    let variable (ident: Ident) (ctx: MeasureContext) =
        match Map.tryFind ident.idText ctx.Scope with
        | Some v -> Ok(Dimension.ofVar v, ctx)
        | None ->
            let v, supply = MeasureSupply.fresh (Some ident.idText) ctx.Supply
            Ok(Dimension.ofVar v, { Scope = Map.add ident.idText v ctx.Scope; Supply = supply })

    let anonymous (ctx: MeasureContext) =
        let v, supply = MeasureSupply.fresh None ctx.Supply
        Ok(Dimension.ofVar v, { ctx with Supply = supply })

    let rec ofMeasure (ctx: MeasureContext) (m: SynMeasure) : Result<Dimension * MeasureContext, MeasureFailure> =
        match m with
        | SynMeasure.Named(ids, r) -> named (ids |> List.map (fun i -> i.idText)) r ctx
        | SynMeasure.Product(m1, _, m2, r) -> productOf r ctx [ read m1; read m2 ]
        | SynMeasure.Seq(ms, r) -> productOf r ctx (ms |> List.map read)
        | SynMeasure.Divide(Some m1, _, m2, r) -> productOf r ctx [ read m1; inverted (read m2) ]
        | SynMeasure.Divide(None, _, m2, _) -> inverted (read m2) ctx
        | SynMeasure.Power(m1, _, e, r) -> powerOf r e (read m1) ctx
        | SynMeasure.One _ -> Ok(Dimension.one, ctx)
        | SynMeasure.Anon _ -> anonymous ctx
        | SynMeasure.Var(SynTypar(id, _, _), r) ->
            // `SynMeasure` occurs only under `SynConst.Measure`, so this is a literal's annotation:
            // design (a.4) row `1.0<'u>` is CCS8044; `_` above is the form that mints a variable.
            Result.Error(MeasureFailure.VariableInLiteral(id.idText, r))
        | SynMeasure.Paren(inner, _) -> ofMeasure ctx inner

    and read (m: SynMeasure) = fun ctx -> ofMeasure ctx m

    let rec ofType (ctx: MeasureContext) (t: SynType) : Result<Dimension * MeasureContext, MeasureFailure> =
        match t with
        | SynType.LongIdent(SynLongIdent(ids, _, _)) -> named (ids |> List.map (fun i -> i.idText)) t.Range ctx
        | SynType.App(head, _, args, _, _, true, r) ->
            // Juxtaposition, `kg m`: the parser's postfix application, the head written last.
            productOf r ctx (args @ [ head ] |> List.map readType)
        | SynType.Tuple(_, segments, r) ->
            // `m * s`, `kg m / s^2`, `/ s`, `m / s / kg`: a `Slash` inverts the segment after it.
            let reads, _ =
                segments
                |> List.fold
                    (fun (reads, invertNext) segment ->
                        match segment with
                        | SynTupleTypeSegment.Type ty ->
                            (if invertNext then inverted (readType ty) else readType ty) :: reads, false
                        | SynTupleTypeSegment.Star _ -> reads, false
                        | SynTupleTypeSegment.Slash _ -> reads, true)
                    ([], false)
            productOf r ctx (List.rev reads)
        | SynType.MeasurePower(b, e, r) -> powerOf r e (readType b) ctx
        | SynType.StaticConstant(SynConst.Int32 1, _) -> Ok(Dimension.one, ctx)
        | SynType.Anon _ -> anonymous ctx
        | SynType.Var(SynTypar(id, _, _), _) -> variable id ctx
        | SynType.Paren(inner, _) -> ofType ctx inner
        | other ->
            // Every other type form, `float<m>` or `int -> int` or `2` among them, is a type where a
            // measure is required.
            Result.Error(MeasureFailure.SortMismatch(renderSynType other, other.Range))

    and readType (t: SynType) = fun ctx -> ofType ctx t

    let applied (tycon: TypeConRef) (args: SynType list) (r: range) =
        let oneMeasure () =
            match args with
            | [ arg ] -> ofType ctx arg
            | _ -> Result.Error(MeasureFailure.ArityMismatch(tycon.Name, List.length args, r))
        match tycon.NTUKind |> Option.map NTUKind.isNumeric with
        | Some true -> oneMeasure ()
        | _ ->
            match tycon.ParamKinds with
            | [ TypeParamKind.Measure ] -> oneMeasure ()
            | [] -> Result.Error(MeasureFailure.NoDimension(tycon.Name, r))
            | _ ->
                let written = tycon.Name + "<" + (args |> List.map renderSynType |> String.concat ", ") + ">"
                Result.Error(MeasureFailure.SortMismatch(written, r))

    match syntax with
    | MeasureSyntax.Measure m -> ofMeasure ctx m
    | MeasureSyntax.Type t -> ofType ctx t
    | MeasureSyntax.Applied(tycon, args, r) -> applied tycon args r

/// One translation against the union-find's supply of fresh measure variables: the context starts
/// at the counter and the ids the translation minted are reserved on success. A named variable
/// (`'u`) is one variable within the syntax translated here; sharing it across the annotations of
/// a binding, and generalising it, is CS-6's (design b.4).
let translateDimension (env: TypeEnv) (syntax: MeasureSyntax) : Result<Dimension, MeasureFailure> =
    let ctx = { Scope = env.MeasureScope; Supply = freshMeasureSupply () }
    dimensionOfSyntax env ctx syntax
    |> Result.map (fun (d, ctx') ->
        commitMeasureSupply ctx'.Supply
        d)

/// Record a measure failure and recover with an error type carrying its message, the way the
/// resolver recovers from an unknown type: a diagnostic, never a fabricated type.
let private refuseMeasure (env: TypeEnv) (failure: MeasureFailure) : NativeType =
    addMeasureFailure failure env
    let _, message, _ = describeMeasureFailure failure
    NativeType.TError message

/// A type name that resolves to nothing is CCS8706 at the annotation (plan L-14). The error type
/// returned unifies with anything, so the diagnostic minted here is the one report of the failure;
/// it is never left to surface as a witness error below the graph.
let private refuseUnknownType (env: TypeEnv) (name: string) (r: range) : NativeType =
    let message = $"The type '{name}' is not defined"
    addNativeError DiagnosticCodes.CCS8706_UndefinedType r message env
    NativeType.TError message

/// A numeric carrier applied to written arguments, `float<kg m / s^2>`: the arguments are read in
/// the measure sort through the one translator (design a.4; `float` has arity 0 in the type sort,
/// D4). A carrier that already carries a measure, an abbreviation such as `type metres = float<m>`,
/// takes no further argument: that is a sort mismatch, not a product.
let private numericApplication (env: TypeEnv) (carrier: TypeConRef) (dim: Dimension) (typeArgs: SynType list) (r: range) : NativeType =
    if dim <> Dimension.one then
        refuseMeasure env (MeasureFailure.SortMismatch(formatType (NativeType.TNum(CarrierRef.Carrier carrier, dim)), r))
    else
        match translateDimension env (MeasureSyntax.Applied(carrier, typeArgs, r)) with
        | Ok d -> NativeType.TNum(CarrierRef.Carrier carrier, d)
        | Result.Error failure -> refuseMeasure env failure

/// A written argument in a measure-sorted position of a non-numeric constructor, `Arena<'l>`.
let private measureArgument (env: TypeEnv) (arg: SynType) : NativeType =
    match translateDimension env (MeasureSyntax.Type arg) with
    | Ok d -> NativeType.TMeasure d
    | Result.Error failure -> refuseMeasure env failure

/// Convert SynType to NativeType at the parser/checker boundary.
/// This function is called directly at conversion sites - no callback threading.
/// SynType dies here; only NativeType propagates into type checking.
let rec resolveSynType (env: TypeEnv) (synType: SynType) : NativeType =
    /// The arguments of a constructor whose parameter kinds are known: a measure-sorted position
    /// is read through the one translator to a `TMeasure`, a type-sorted one as a type (design
    /// a.2). An argument count that disagrees with the constructor reads every argument as a type
    /// and leaves the arity error to unification, as before.
    let argumentsFor (tyCon: TypeConRef) (typeArgs: SynType list) : NativeType list =
        if List.length tyCon.ParamKinds = List.length typeArgs then
            List.map2
                (fun kind arg ->
                    match kind with
                    | TypeParamKind.Measure -> measureArgument env arg
                    | TypeParamKind.Type -> resolveSynType env arg
                    | TypeParamKind.Carrier ->
                        let message =
                            $"CCS source checking did not settle the parameter sort of type constructor '{tyCon.Name}': it declares a carrier-kinded parameter, which no constructor takes."
                        addNativeError DiagnosticCodes.CCS8090_InternalInvariant arg.Range message env
                        NativeType.TError message)
                tyCon.ParamKinds
                typeArgs
        else
            typeArgs |> List.map (resolveSynType env)

    /// A resolved head applied to written arguments: a numeric carrier reads them in the measure
    /// sort (design a.4), a constructor in its parameters' sorts.
    let apply (head: NativeType) (typeArgs: SynType list) (r: range) : NativeType =
        match head with
        // A head resolved from a type name is always a constructor; no syntax names a carrier variable.
        | NativeType.TNum(CarrierRef.Carrier carrier, dim) -> numericApplication env carrier dim typeArgs r
        | NativeType.TApp(tyCon, _) ->
            if tyCon.ParamKinds.Length <> typeArgs.Length then
                addNativeError DiagnosticCodes.CCS8004_ArityMismatch r $"Type '{tyCon.Name}' expects {tyCon.ParamKinds.Length} arguments" env
                NativeType.TError "Type argument arity mismatch"
            else
                let arguments = argumentsFor tyCon typeArgs
                match arguments |> List.tryPick (function NativeType.TError message -> Some message | _ -> None) with
                | Some message -> NativeType.TError message
                | None -> NativeType.TApp(tyCon, arguments)
        | NativeType.TForall(parameters, body) ->
            if parameters.Length <> typeArgs.Length then
                addNativeError DiagnosticCodes.CCS8004_ArityMismatch r $"Type abbreviation expects {parameters.Length} arguments" env
                NativeType.TError "Type argument arity mismatch"
            else
                let args = List.map2 (fun (parameter: TypeParam) arg ->
                    if parameter.Kind = TypeParamKind.Measure then measureArgument env arg else resolveSynType env arg) parameters typeArgs
                match args |> List.tryPick (function NativeType.TError message -> Some message | _ -> None) with
                | Some message -> NativeType.TError message
                | None -> instantiate parameters args body
        | _ ->
            addNativeError DiagnosticCodes.CCS8092_TypeArgumentsOnNonScheme r "Type does not accept type arguments" env
            NativeType.TError "Unexpected type arguments"

    let hasMeasureParameter (tyCon: TypeConRef) = List.contains TypeParamKind.Measure tyCon.ParamKinds

    match synType with
    | SynType.LongIdent(SynLongIdent(idents, _, _)) ->
        // Simple type name: int, string, MyType, Module.Type
        let path = idents |> List.map (fun id -> id.idText)
        let name = String.concat "." path
        if isWidthNamedNumericType name then
            warnWidthSpelling name synType.Range env
            NativeType.TError "Width-named numeric type"
        else
        match resolveTypeName name env with
        | Some ty -> ty
        | None ->
            // A measure name where a type is required is a sort mismatch (design a.4, CCS8045),
            // never an unknown type; anything else is the unknown-type error as before.
            match tryLookupMeasure path env with
            | Some _ -> refuseMeasure env (MeasureFailure.SortMismatch(name, synType.Range))
            | None -> refuseUnknownType env name synType.Range

    | SynType.App(SynType.Paren(inner, _), less, args, commas, greater, postfix, r) ->
        resolveSynType env (SynType.App(inner, less, args, commas, greater, postfix, r))

    | SynType.App(typeName, _, typeArgs, _, _, _, r) ->
        // Generic type application: nativeptr<byte>, List<int>, Option<string>, float<m>
        match typeName with
        | SynType.LongIdent(SynLongIdent(idents, _, _)) ->
            let name = idents |> List.map (fun id -> id.idText) |> String.concat "."
            if isWidthNamedNumericType name then
                warnWidthSpelling name r env
                NativeType.TError "Width-named numeric type"
            else
            match resolveTypeName name env with
            // A numeric carrier or a measure-parameterised constructor reads its arguments in
            // their own sorts, before any built-in constructor is tried, so that no measure
            // argument is ever read as a type.
            | Some (NativeType.TNum _ as head) ->
                warnWidthSpelling name r env
                apply head typeArgs r
            | Some (NativeType.TForall _ as head) -> apply head typeArgs r
            | Some (NativeType.TApp(tyCon, _) as head) when hasMeasureParameter tyCon -> apply head typeArgs r
            | resolved ->
                let argTys = typeArgs |> List.map (resolveSynType env)
                // Do not shadow a user-defined ReadOnlyView<'T> declaration in scope.
                let builtin =
                    if resolved.IsSome && name = "ReadOnlyView" then None
                    else tryResolveBuiltinTypeConstructor env r name argTys
                match builtin with
                | Some ty -> ty
                | None ->
                    // Fall back to regular type resolution (user-defined generics)
                    match resolved with
                    | Some (NativeType.TApp _ as head) | Some (NativeType.TForall _ as head) -> apply head typeArgs r
                    | Some ty -> apply ty typeArgs r
                    | None -> refuseUnknownType env name r
        | _ ->
            // Complex type expression - recurse
            apply (resolveSynType env typeName) typeArgs r

    | SynType.LongIdentApp(typeName, SynLongIdent(idents, _, _), less, typeArgs, commas, greater, r) ->
        match typeName with
        | SynType.LongIdent(SynLongIdent(prefix, _, _)) ->
            let qualified = SynType.LongIdent(SynLongIdent(prefix @ idents, [], []))
            resolveSynType env (SynType.App(qualified, less, typeArgs, commas, greater, false, r))
        | _ ->
            addNativeError DiagnosticCodes.CCS8706_UndefinedType r "A qualified generic type requires an established named constructor" env
            NativeType.TError "Qualified type constructor is not established"

    | SynType.Tuple(isStruct, segments, r) ->
        // Tuple type: int * string * bool. A `/` segment is measure syntax (`m / s`), which where
        // a type is required is a sort mismatch (design a.4, CCS8045); it is never dropped.
        let isSlash = function SynTupleTypeSegment.Slash _ -> true | _ -> false
        if segments |> List.exists isSlash then
            refuseMeasure env (MeasureFailure.SortMismatch(renderSynType synType, r))
        else
            let elemTys =
                segments
                |> List.choose (function
                    | SynTupleTypeSegment.Type ty -> Some (resolveSynType env ty)
                    | SynTupleTypeSegment.Star _ | SynTupleTypeSegment.Slash _ -> None)
            NativeType.TTuple(elemTys, isStruct)

    | SynType.Fun(argType, returnType, _, _) ->
        // Function type: int -> string
        let argTy = resolveSynType env argType
        let retTy = resolveSynType env returnType
        NativeType.TFun(argTy, retTy)

    | SynType.Var(SynTypar(ident, _, _), _) ->
        let parameter = resolveTypeParameter TypeParamKind.Type ident env
        if parameter.Kind = TypeParamKind.Type then NativeType.TVar parameter
        else NativeType.TError "Expected a value type"

    | SynType.Array(rank, elemType, _) ->
        // Array type: int[], int[,]
        let elemTy = resolveSynType env elemType
        if rank = 1 then
            NativeTypes.Types.mkArrayType elemTy
        else
            // A rank-n array is never read as nested arrays; that is a different type.
            let message =
                $"CCS source checking did not settle a type for this rank-{rank} array: multi-dimensional arrays have no native type."
            addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct synType.Range message env
            NativeType.TError message

    | SynType.Paren(innerType, _) ->
        // Parenthesized type: (int)
        resolveSynType env innerType

    | SynType.Anon _ ->
        // Anonymous type - create fresh type variable
        freshTypeVar { File = ""; Start = { Line = 0; Column = 0 }; End = { Line = 0; Column = 0 } }

    | SynType.WithGlobalConstraints(innerType, _, _) ->
        // Type with constraints - resolve inner, constraints handled separately
        resolveSynType env innerType

    | SynType.HashConstraint(innerType, _) ->
        // Flexible type: #ISomething
        resolveSynType env innerType

    | SynType.WithNull(innerType, _, _, _) ->
        // Nullable annotation - ignored in Clef (null-free)
        resolveSynType env innerType

    | SynType.MeasurePower(_, _, r) ->
        // `m^2` is measure syntax; where a type is required it is a sort mismatch (design a.4,
        // CCS8045), never its base type.
        refuseMeasure env (MeasureFailure.SortMismatch(renderSynType synType, r))

    | SynType.StaticConstant(_, _)
    | SynType.StaticConstantNull _
    | SynType.StaticConstantExpr(_, _)
    | SynType.StaticConstantNamed(_, _, _) ->
        // Static constants in types - not supported in native. The error type unifies with
        // anything, so it is never returned without its diagnostic.
        let message = "CCS source checking did not settle a type for this static constant in type position: static type constants have no native type."
        addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct synType.Range message env
        NativeType.TError message

    | SynType.AnonRecd(isStruct, fields, _) ->
        // Anonymous record: {| X: int; Y: string |}
        let fieldTys = fields |> List.map (fun (id, ty) -> (id.idText, resolveSynType env ty))
        NativeType.TAnon(fieldTys, isStruct)

    | SynType.FromParseError _ ->
        // Parse error recovery - return error type
        NativeType.TError "Type from parse error"

    | SynType.Intersection(_, _, r, _) ->
        // A type intersection is never read as its first member; the others would be dropped.
        let message = "CCS source checking did not settle a type for this type intersection: intersection types have no native type."
        addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct r message env
        NativeType.TError message

    | SynType.Or(_, _, r, _) ->
        // An `or` type is never read as its left alternative; the right one would be dropped.
        let message = "CCS source checking did not settle a type for this 'or' type: alternative types have no native type."
        addNativeError DiagnosticCodes.CCS8401_UnsupportedConstruct r message env
        NativeType.TError message

    | SynType.SignatureParameter(_, _, _idOpt, ty, _) ->
        // Signature parameter - resolve the underlying type
        resolveSynType env ty
