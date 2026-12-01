// Copyright (c) Microsoft Corporation.  All Rights Reserved.  See License.txt in the project root for license information.

/// Core type definitions for the Program Semantic Graph (PSG).
/// These types form the unified representation for Composer.
module Clef.Compiler.PSGSaturation.SemanticGraph.Types

open Clef.Compiler.NativeTypedTree.NativeTypes
open Clef.Compiler.NativeTypedTree.DimensionAlgebra

//-------------------------------------------------------------------------
// SRTP Resolution
//-------------------------------------------------------------------------

/// Resolved SRTP witness - captures the resolution of a statically resolved type parameter
type WitnessResolution = {
    /// The operator being resolved (e.g., "$", "+")
    Operator: string
    /// The type on which the operator is resolved
    ArgType: NativeType
    /// The resolved member (fully qualified)
    ResolvedMember: string
    /// Implementation details for code generation
    Implementation: WitnessImplementation
}

/// How a witness is implemented
and WitnessImplementation =
    /// Direct function call
    | Direct of modulePath: ModulePath * functionName: string
    /// Instance method
    | InstanceMethod of methodName: string
    /// Static method
    | StaticMethod of modulePath: ModulePath * methodName: string
    /// Built-in operation (generated inline)
    | Builtin of operationKind: string

//-------------------------------------------------------------------------
// Interpolated Strings
//-------------------------------------------------------------------------

/// A part of an interpolated string
[<RequireQualifiedAccess>]
type InterpolatedPart =
    /// A literal string segment
    | StringPart of string
    /// An expression hole (the {expr} parts)
    | ExprPart of NodeId

//-------------------------------------------------------------------------
// Intrinsic Metadata
//-------------------------------------------------------------------------

/// Module that provides the intrinsic function
/// Used by Alex to dispatch to appropriate emission logic without string matching
[<RequireQualifiedAccess>]
type IntrinsicModule =
    | Sys           // System calls (write, read, exit, nanosleep, etc.)
    | NativeDefault // Default value generation (zeroed)
    | String        // String operations (concat2, contains, etc.)
    | Array         // Array operations (zeroCreate, length, get, set)
    | Math          // Math functions
    | Unchecked     // Unchecked arithmetic
    | Operators     // Built-in operators (op_Addition, op_LessThan, etc.)
    | Parse         // String parsing (int, float - NTU string→numeric conversion)
    | Format        // Value formatting (string - NTU numeric→string conversion)
    | Convert       // Type conversions (float, int, int64, byte, etc. - numeric↔numeric)
    | Crypto        // Cryptographic operations (sha1, base64Encode, base64Decode)
    | Bits          // Bit manipulation and byte order (htons, ntohs, float↔int bits)
    | DateTime      // DateTime operations (now, utcNow, today, toString, components)
    | TimeSpan      // TimeSpan operations (fromMilliseconds, fromSeconds, components)
    | FnPtr         // Function pointer operations (fromSymbol, invoke, ofFunction)
    | Mmio          // Opaque exact-width volatile register access
    | BorrowedView  // Declared mapped-storage access; no address constructors
    | Lazy          // Lazy values (create, force, isValueCreated)
    | Seq           // Sequence generation (seq { }, toArray, toList, etc.)
    | SeqEnumerator // Sequence enumerator operations (moveNext, current) - PRD-15/16
    | Arena         // Arena allocation (fromPointer, alloc, allocAligned, remaining, reset)
    | Platform      // Platform info (wordSize, sizeof)
    // PRD-13a: Core Collections
    | Map           // Immutable map operations (empty, add, tryFind, containsKey, values, keys, etc.)
    | Set           // Immutable set operations (empty, add, contains, remove, union, intersect)
    | List          // Immutable list operations (head, tail, length, map, filter, fold, etc.)
    | Option        // Option operations (map, bind, defaultValue, isSome, isNone)
    | Result        // Result operations (map, bind, mapError, isOk, isError, defaultValue)

module IntrinsicModule =
    let describe = function
        | IntrinsicModule.Sys -> "Sys"
        | IntrinsicModule.NativeDefault -> "NativeDefault"
        | IntrinsicModule.String -> "String"
        | IntrinsicModule.Array -> "Array"
        | IntrinsicModule.Math -> "Math"
        | IntrinsicModule.Unchecked -> "Unchecked"
        | IntrinsicModule.Operators -> "Operators"
        | IntrinsicModule.Parse -> "Parse"
        | IntrinsicModule.Format -> "Format"
        | IntrinsicModule.Convert -> "Convert"
        | IntrinsicModule.Crypto -> "Crypto"
        | IntrinsicModule.Bits -> "Bits"
        | IntrinsicModule.DateTime -> "DateTime"
        | IntrinsicModule.TimeSpan -> "TimeSpan"
        | IntrinsicModule.FnPtr -> "FnPtr"
        | IntrinsicModule.Mmio -> "Mmio"
        | IntrinsicModule.BorrowedView -> "BorrowedView"
        | IntrinsicModule.Lazy -> "Lazy"
        | IntrinsicModule.Seq -> "Seq"
        | IntrinsicModule.SeqEnumerator -> "SeqEnumerator"
        | IntrinsicModule.Arena -> "Arena"
        | IntrinsicModule.Platform -> "Platform"
        | IntrinsicModule.Map -> "Map"
        | IntrinsicModule.Set -> "Set"
        | IntrinsicModule.List -> "List"
        | IntrinsicModule.Option -> "Option"
        | IntrinsicModule.Result -> "Result"

/// Category of intrinsic - guides how Alex should emit it
[<RequireQualifiedAccess>]
type IntrinsicCategory =
    | Platform      // Emits as platform-specific syscall (Sys.*, Console.*)
    | Memory        // Emits as memory operation (MemRef.load, store, alloca)
    | Arithmetic    // Emits as arith dialect ops (op_Addition, etc.)
    | Comparison    // Emits as comparison ops (op_LessThan, etc.)
    | Bitwise       // Emits as bitwise ops (op_BitwiseAnd, etc.)
    | Conversion    // Emits as type conversion (int, float, etc.)
    | StringOp      // Emits as string manipulation (concat2, etc.)
    | Pure          // Emits as pure MLIR (no side effects, NativeDefault.zeroed)
    | Reactive      // Emits as reactive signal operations (Signal.*, Effect.*, Memo.*)

/// Rich metadata for compiler intrinsics
type IntrinsicInfo = {
    /// The module providing this intrinsic
    Module: IntrinsicModule
    /// The operation name within the module (e.g., "write", "get", "concat2")
    Operation: string
    /// Category guiding emission strategy
    Category: IntrinsicCategory
    /// Original full name for error messages/debugging (e.g., "Sys.write")
    FullName: string
}

//-------------------------------------------------------------------------
// Lambda and Emission Context
//-------------------------------------------------------------------------

/// Context in which a Lambda operates, affecting how captures are extracted at runtime.
[<RequireQualifiedAccess>]
type LambdaContext =
    /// Standard closure: extract captures from {code_ptr, cap0, cap1, ...} at indices 1, 2, ...
    | RegularClosure
    /// Lazy thunk: extract captures from {computed, value, code_ptr, cap0, cap1, ...} at indices 3, 4, ...
    | LazyThunk
    /// Sequence generator context
    | SeqGenerator

/// How a node should be emitted during code generation.
[<RequireQualifiedAccess>]
type EmissionStrategy =
    /// Standard inline emission: emit this node as encountered during traversal.
    | Inline
    /// Separate function: this node's parent handles its emission specially.
    /// captureCount: Number of captures in the enclosing Lambda/SeqExpr.
    | SeparateFunction of captureCount: int
    /// Module-level value binding: emit at start of main function.
    | MainPrologue

//-------------------------------------------------------------------------
// Declaration Roots
//-------------------------------------------------------------------------

/// Declaration root flavor — what makes a binding the "top" of a design.
/// Platform-agnostic: the pipeline routes based on DeclRoot kind.
[<RequireQualifiedAccess>]
type DeclRoot =
    | EntryPoint        // CPU: [<EntryPoint>] or name="main" — OS calls this
    | HardwareModule    // FPGA: [<HardwareModule>] — this IS the circuit
    | KernelModule      // NPU: [<KernelModule>] — compute kernel dispatched to AIE tiles
    | LibraryExport     // Retained public source binding; grants no activation or ABI

//-------------------------------------------------------------------------
// Module Classification
//-------------------------------------------------------------------------

/// Classification of module members for code generation.
type ModuleClassification = {
    Name: string
    ModuleInit: NodeId list
    Definitions: NodeId list
    DeclarationRoot: (NodeId * DeclRoot) option
}

//-------------------------------------------------------------------------
// Pattern Matching
//-------------------------------------------------------------------------

/// A case in a match expression
type MatchCase = {
    /// The pattern to match
    Pattern: Pattern
    /// PatternBinding NodeIds for variables bound by this pattern.
    PatternBindings: NodeId list
    /// Optional guard expression
    Guard: NodeId option
    /// The body to execute if matched
    Body: NodeId
}

/// An arm in a case elimination — enriched by Baker with concrete bindings.
/// Pattern carries the structural info (Union tag index, payload type).
/// Bindings are fully resolved (DUEliminate + Binding via letBindAt).
and CaseArm = {
    /// The pattern (carries Union tag index and payload type info)
    Pattern: Pattern
    /// NodeIds of binding nodes created by extractPatternBindings
    Bindings: NodeId list
    /// Optional guard expression
    Guard: NodeId option
    /// The body expression
    Body: NodeId
}

/// Patterns in match expressions
and [<RequireQualifiedAccess>] Pattern =
    | Const of NativeLiteral
    | Var of name: string * ty: NativeType
    | Wildcard
    | Tuple of elements: Pattern list
    | Union of caseName: string * tagIndex: int * payload: Pattern option * unionType: NativeType
    | Record of fields: (string * Pattern) list * recordType: NativeType
    | Array of elements: Pattern list
    | Or of Pattern * Pattern
    | And of Pattern * Pattern
    | As of Pattern * name: string
    | Null
    | IsType of ty: NativeType
    | Exception of exnType: NativeType * bindName: string option

//-------------------------------------------------------------------------
// Proof Obligations: graph citizens (C-01 14.5; Obligation_Residency 3)
//-------------------------------------------------------------------------
//
// An obligation is a node in V (its identity, provenance and source position;
// the thing Lattice shows) and a hyperedge in F whose source set is the
// structure it constrains. Both readings in the corpus -- "obligation node with
// dependency edges" (C-01) and "obligations as hyperedges" (PHG paper 6.4) --
// are this one structure seen from V and from F.
//
// The tier 2 nanopass (NodeProofs) creates an obligation when the structure it
// is about exists and is reachable. Today it creates the storage, view and
// sentinel proofs of string literals; the later obligation passes still create
// the others. Every obligation is discharged twice against the same anchor
// name: design-time from the graph (SMT-LIB to cvc5) and build-time from the
// witnessed MLIR (smt dialect). Nothing below the graph authors an obligation.
//
// INVARIANT I1: every body is a proposition over literals with an enumerated
// source set. All fragments are quantifier-free.

/// The exponent relation required by a numeric operation. These laws concern
/// dimensions; they do not assert numeric range, precision or nonzero divisors.
[<RequireQualifiedAccess>]
type DimensionalRule =
    | Product
    | Quotient
    | SameDimension
    | Comparison

/// What an obligation asserts. Every constant is a literal fixed at saturation;
/// the two dispatches transcribe, never compute.
type MappedSpanModel = {
    PointerBits: int
    MaximumExtent: bigint
    ElementBytes: int
    BaseAlignment: int
    ElementAlignment: int
}

/// Numeric premises of an admitted monotone loop, normalized to increasing
/// coordinates. Original source identities and direction stay in F.
type FiniteLoopTripModel = {
    InitialLower: bigint
    LimitUpper: bigint
    MinimumStep: bigint
    Inclusive: bool
    MaximumIterations: bigint
}

/// One exact continuation occurrence and its remaining successful-pull budget.
/// Baker retains the complete source/control correspondence separately.
type FiniteSequencePullStep = {
    Label: int
    Suspend: bool
    Successors: int list
    Remaining: bigint
}

/// A nonnegative potential bounds successful suspensions along every retained
/// path. This is a pull-count bound, not a claim that evaluation terminates.
type FiniteSequencePullModel = {
    Entry: int
    MaximumPulls: bigint
    Steps: FiniteSequencePullStep list
}

/// An additive enclosure across all iteration prefixes, including the initial
/// state and the final write. This is independent of any physical carrier.
type AdditiveLoopInvariantModel = {
    MaximumIterations: bigint
    InitialLower: bigint
    InitialUpper: bigint
    DeltaLower: bigint
    DeltaUpper: bigint
    Lower: bigint
    Upper: bigint
}

/// One checked square-and-optional-multiply step. Matrices and exponents are
/// mathematical integers, independent of any selected runtime representation.
type RecurrencePowerStep = {
    Odd: bool
    Exponent: bigint
    Matrix: bigint list list
}

/// A finite nonnegative linear enclosure. Source incidence separately proves
/// the actual ordered updates and coefficient bounds. The certificate proves
/// every prefix fits the final monotone upper trajectory, including final stores.
type FiniteLinearRecurrenceModel = {
    MaximumIterations: bigint
    InitialLower: bigint list
    InitialUpper: bigint list
    CoefficientLower: bigint list list
    CoefficientUpper: bigint list list
    Powers: RecurrencePowerStep list
    Lower: bigint list
    Upper: bigint list
}

/// Native twins of the published foreign-result account. The descriptor is an
/// external hypothesis; current incidence does not establish durable claim identity.
[<RequireQualifiedAccess>]
type ForeignResultBound = Constant of bigint | Argument of int

[<RequireQualifiedAccess>]
type ForeignResultProofRole = LogicalCoverage | AbiNarrowing

type ForeignResultHypothesis = {
    Quote: NodeId
    Declaration: NodeId
    Identity: string
    Version: string
    Source: string
    Lower: ForeignResultBound
    Upper: ForeignResultBound
}

type ForeignResultArgument = { Index: int; Node: NodeId; Enclosure: ValueRange }

type ForeignResultApplication = {
    Declaration: NodeId
    Call: NodeId
    Context: NodeId list
    Hypothesis: ForeignResultHypothesis option
    Arguments: ForeignResultArgument list
}

type ForeignResultCoverageModel = {
    Application: ForeignResultApplication
    Role: ForeignResultProofRole
    AbiRange: ValueRange
    ResultRange: ValueRange
    Destination: ValueRange
    DestinationDeclaration: NodeId option
    Abi: NodeId option
    AbiIdentity: string option
    DestinationIdentity: string option
}

/// Ports identify actual local source incidences, never runtime addresses.
[<RequireQualifiedAccess>]
type EvaluationPort =
    | Entry
    | OperandEntry of int
    | OperandExit of int
    | Ready
    | Exit
    | FailureExit

[<RequireQualifiedAccess>]
type EvaluationTransfer =
    | Continue
    | WhenTrue
    | WhenFalse
    | Resume
    /// The original shallow CaseElimination selects its actual ordinal.
    | WhenCase of int
    | WhenOtherCases of int list

[<RequireQualifiedAccess>]
type EvaluationAccess = Value | Storage

[<RequireQualifiedAccess>]
type EvaluationResidual =
    | MissingOperand | InvalidShape | MatchSelection | ExceptionFlow
    | CollectionIteration | CountedIteration | Delegation

module EvaluationTransfer =
    let describe = function
        | EvaluationTransfer.Continue -> "Continue"
        | EvaluationTransfer.WhenTrue -> "WhenTrue"
        | EvaluationTransfer.WhenFalse -> "WhenFalse"
        | EvaluationTransfer.Resume -> "Resume"
        | EvaluationTransfer.WhenCase caseOrdinal -> sprintf "WhenCase(%d)" caseOrdinal
        | EvaluationTransfer.WhenOtherCases ordinals ->
            let items = ordinals |> List.map string |> String.concat "; "
            sprintf "WhenOtherCases([%s])" items

module EvaluationResidual =
    let describe = function
        | EvaluationResidual.MissingOperand -> "MissingOperand"
        | EvaluationResidual.InvalidShape -> "InvalidShape"
        | EvaluationResidual.MatchSelection -> "MatchSelection"
        | EvaluationResidual.ExceptionFlow -> "ExceptionFlow"
        | EvaluationResidual.CollectionIteration -> "CollectionIteration"
        | EvaluationResidual.CountedIteration -> "CountedIteration"
        | EvaluationResidual.Delegation -> "Delegation"

/// A conversion alternative over opaque native results. Origin labels are
/// static source identities, never native pointer bits.
type ResourceConversionArm = {
    NativeNonNull: bool
    CaseOrdinal: int
    PayloadOrigin: NodeId option
}

type ResourceConversionModel = {
    Acquisition: NodeId
    Declaration: NodeId
    Import: NodeId
    OptionType: TypeIdentity
    HandleType: TypeIdentity
    Core: NodeId
    PointerBits: int
    SelectedPointerBits: int
    HandleBytes: int
    HandleAlignment: int
    TagBits: int
    TagBytes: int
    NoneCase: int
    SomeCase: int
    CaseCount: int
    PayloadOffset: int
    OptionBytes: int
    OptionAlignment: int
    Arms: ResourceConversionArm list
}

/// Finite source selection and native-choice plan. Formations are source
/// identities, never native addresses. Target realization remains separate.
[<RequireQualifiedAccess>]
type OptionalEntryPlanChoice = PendingAbsence | ClosedEntry

type OptionalEntryPlanArm = {
    CaseOrdinal: int
    Choice: OptionalEntryPlanChoice
    Formation: NodeId option
}

[<RequireQualifiedAccess>]
type OptionalEntryAbsencePlanChoice = AbsentEntry | RequiresClosedEntry

type OptionalEntryAbsencePlanArm = { CaseOrdinal: int; Choice: OptionalEntryAbsencePlanChoice }

type ProjectMemoryPolicy = { ProjectPath: string; SourceVersion: string; Model: string }

type CallableAggregateResultRetirement = {
    Application: NodeId
    Caller: NodeId
    Construction: NodeId
    Actual: NodeId
    Receiver: NodeId
    Policy: ProjectMemoryPolicy
    Uses: NodeId list
}

type OptionalEntryAbsenceArgumentConversionModel = {
    Call: NodeId
    Parameter: int
    Actual: NodeId
    Construction: NodeId
    SourceCase: int
    Absence: NodeId
    Arms: OptionalEntryAbsencePlanArm list
    ResultRetirement: CallableAggregateResultRetirement option
}

type OptionalEntryArgumentConversionModel = {
    Call: NodeId
    Parameter: int
    Actual: NodeId
    Construction: NodeId
    SourceCase: int
    Payload: NodeId
    Formation: NodeId
    Invocation: NodeId
    Arms: OptionalEntryPlanArm list
    ResultRetirement: CallableAggregateResultRetirement option
}

/// Model for zero-copy explicit-count read-only buffer extent bounds.
type ZeroCopyBufferExtentModel = {
    Call: NodeId
    Declaration: NodeId
    Parameter: int
    CountParameter: int
    Buffer: NodeId
    Count: NodeId
    MinimumCount: bigint
    MaximumCount: bigint
    ExtentCapacity: bigint
    ElementBytes: int
    CountCoverage: NodeId
}

/// Retention discipline for a borrowed read-only buffer crossing.
[<RequireQualifiedAccess>]
type BufferRetentionMode =
    | DuringCall
    | RetainedUntilOwner of ownerParameter: int * releaseOrdinal: int

/// Model proving storage residence dominates all retained foreign accesses until retirement.
type BufferRetentionDominationModel = {
    Call: NodeId
    Declaration: NodeId
    Buffer: NodeId
    Residence: NodeId
    Mode: BufferRetentionMode
    AcquireOrder: int
    RetirementOrders: int list
}

/// Crossing realization mode for a legacy uncounted NUL-terminated foreign path.
[<RequireQualifiedAccess>]
type UncountedPathStagingMode =
    | StaticImageZeroCopy of poolEntry: int
    | CallScopedStaged of stagingBuffer: NodeId * capacity: int

/// Model proving zero interior 0x00 bytes and trailing 0x00 at byte length.
type UncountedPathTerminationModel = {
    Call: NodeId
    Declaration: NodeId
    Parameter: int
    Source: NodeId
    Mode: UncountedPathStagingMode
    ByteLength: bigint
    RequiresNoInteriorNul: bool
    RequiresTrailingNul: bool
}

/// Model proving non-owning borrowed result views respect NULL->None at the boundary
/// and every read occurs before owner invalidation or companion measurement.
type BorrowedResultViewScopeModel = {
    Call: NodeId
    Declaration: NodeId
    Owner: NodeId
    View: NodeId
    CallOrder: int
    InvalidationOrders: int list
    ReadOrders: int list
    NullToNoneBoundary: bool
}

/// Foreign choice of one Option<'Buffer> arm strictly at the call boundary.
[<RequireQualifiedAccess>]
type BufferAbsencePlanChoice =
    | AbsentNull
    | RequiresNonNullBuffer

/// One arm of an immutable Option<'Buffer> absence conversion plan.
type BufferAbsencePlanArm = {
    CaseOrdinal: int
    Choice: BufferAbsencePlanChoice
}

/// Model converting interior Option<'Buffer> (`None -> 0` strictly at call boundary).
type BufferAbsenceArgumentConversionModel = {
    Call: NodeId
    Parameter: int
    Actual: NodeId
    Construction: NodeId
    SourceCase: int
    Absence: NodeId
    Arms: BufferAbsencePlanArm list
}

/// Observations of the existing evaluation owner's rows, not another flow
/// producer. Their complete ordered census is a current boundary premise.
[<RequireQualifiedAccess>]
type ResourceEvaluationRole =
    | Root
    | Operand of EvaluationAccess
    | Flow of EvaluationPort * EvaluationPort * EvaluationTransfer
    | Pending of EvaluationResidual

type ResourceEvaluationRelation = {
    Role: ResourceEvaluationRole
    Ordinal: int
    Sources: NodeId list
    Target: NodeId
}

[<RequireQualifiedAccess>]
type ResourceFlowEvent =
    | Acquisition
    | OptionAlias of source: NodeId
    | HandleAlias of source: NodeId
    | Payload of source: NodeId
    | Release of actual: NodeId * declaration: NodeId

type ResourceFlowPoint = {
    Label: int
    Site: NodeId
    /// Original operand ordinals distinguish repeated demands of one node.
    Context: int list
    Port: EvaluationPort
    Event: ResourceFlowEvent option
}

[<RequireQualifiedAccess>]
type ResourceFlowConnection = Local | OperandEntry | OperandExit

type ResourceFlowEdge = {
    From: int
    To: int
    Relation: int
    Connection: ResourceFlowConnection
    Transfer: EvaluationTransfer
}

type ResourceFlowCaseArm = {
    Ordinal: int option
    Body: NodeId
    BooleanResult: bool option
}

type ResourceFlowCase = {
    Site: NodeId
    Subject: NodeId
    Domain: int list
    Arms: ResourceFlowCaseArm list
}

/// One arbitrary path through the complete finite source contract. Unknown
/// feasibility/cycles are Pending; these stored events are not host pass flags.
type ResourceCleanupModel = {
    Acquisition: NodeId
    Declaration: NodeId
    Release: NodeId
    Conversion: NodeId
    ConversionModel: ResourceConversionModel
    Entry: int
    Points: ResourceFlowPoint list
    Relations: ResourceEvaluationRelation list
    Edges: ResourceFlowEdge list
    Cases: ResourceFlowCase list
    LiteralGuards: (NodeId * bool) list
    Exits: int list
}

[<RequireQualifiedAccess>]
type ObligationBody =
    /// Baker retained the obligation, but cannot supply its complete premises.
    /// No solver term or published obligation exists for this state.
    | Pending of reasons: string list
    /// Finite program initialization phases supplied by Baker. This arithmetic
    /// checks order only; source incidence and lowering preservation are separate.
    | ProgramInitializationOrder of initializerOrdinal: int * initializerCount: int * useOrdinals: int list
    | FiniteLoopTrip of FiniteLoopTripModel
    | FiniteSequencePull of FiniteSequencePullModel
    | AdditiveLoopInvariant of AdditiveLoopInvariantModel
    /// The additive/index step after successful native mapping guards establish
    /// a finite byte extent. Native allocation provenance and stride*rows
    /// arithmetic are explicit premises, not conclusions of this QF_LIA slice.
    | MappedElementSpan of model: MappedSpanModel
    /// Exact integer literal enclosed by the range already analysed on its node.
    | IntegerLiteralRange of value: bigint * lower: bigint * upper: bigint
    /// The analysed integer range fits the representation actually selected
    /// from the platform declaration; this does not assert physical placement.
    | IntegerRepresentationCoverage of lower: bigint * upper: bigint * minimum: bigint * maximum: bigint
    /// Every admitted divisor is distinct from zero.
    | IntegerDivisorNonzero of lower: bigint * upper: bigint
    /// Native shifts require an exact nonnegative count below the operation width.
    | IntegerShiftCount of lower: bigint * upper: bigint * operationBits: int
    /// Exact source partition and bounded repeated transaction schedule.
    | SpatialKernelPartition of elements: bigint * grain: bigint * columns: int * slices: (int * bigint * bigint) list * fifoDepth: int * iterations: bigint
    /// Dimensional positions in an ordinary call: instantiated signature versus
    /// actual arguments/result. A missing side is an incompatible type shape,
    /// never an invented dimensionless value. Paths include partial results.
    | ApplicationDimensions of comparisons: (string * Dimension option * Dimension option) list
    /// Exact source-real literal and the singleton enclosure it seeds.
    | RealLiteralRange of value: ExactRational * lower: ExactRational * upper: ExactRational
    /// Finite-bound coverage against the actual representation declaration.
    /// This is a range obligation, not a rounding or optimal-selection claim.
    | RealRepresentationCoverage of lower: ExactRational * upper: ExactRational * minimum: ExactRational * maximum: ExactRational
    /// Actual operand/result dimensions from the saturated graph. Free measure
    /// variables retain their identities as formal generators; the solver
    /// checks each coefficient, including axes absent from another operand.
    /// Comparisons have no numeric result dimension (None).
    | DimensionalRelation of rule: DimensionalRule * left: Dimension * right: Dimension * result: Dimension option
    /// storage = len + 1 (the NUL byte is reserved at allocation)
    | StorageReservation of len: int * storage: int
    /// view = len AND view < storage (the terminator is never written)
    | ViewContainment of view: int * len: int * storage: int
    /// final storage byte is 0x00
    | NulSentinel of lastByte: int
    /// consecutive layout of the given storages is pairwise disjoint, spans
    /// exactly `span` bytes, and -- where a declared space bounds it -- the
    /// span fits the space's capacity. `capacity` is None when no declaration
    /// was found to cite.
    | ConsecutiveLayout of storages: int list * span: int * capacity: int64 option
    /// Concrete BAREWire placements in the exact byte pool emitted by Composer.
    /// Every alignment, extent and capacity is checked, never assumed.
    | StaticStorageLayout of slots: (int * int * int) list * usedSize: int * allocationSize: int * poolAlignment: int * capacity: int64 * spaceAlignment: int * granularity: int
    /// Exact ordered continuation slots, including alignment padding. This
    /// establishes layout only, not allocation lifetime or a memory budget.
    /// The empty transient activation layout has extent zero and alignment one.
    | ContinuationLayout of slots: (int * int * int) list * extent: int * alignment: int
    /// Proposed individual environment extent in declared writable space. Missing
    /// premises refute coverage; this proves neither lifetime nor aggregate capacity.
    | EnvironmentStorageReservation of extent: int option * alignment: int option * capacity: int64 option * spaceAlignment: int option * granularity: int option
    /// String.concat2 copy discipline: for ANY operand lengths a, b >= 0
    /// (pinned where the operand is a literal), the two copy windows [0,a) and
    /// [a,a+b) lie within the (a+b)-byte allocation.
    | ConcatCopyBound of leftLen: int option * rightLen: int option
    /// A declared buffer's capacity is positive.
    | CapacityPositive of capacity: int64
    /// A declared buffer's capacity is at most its declared space's capacity.
    | CapacityFits of capacity: int64 * spaceCapacity: int64
    /// The count handed to a reader is the declared capacity, which sizes the
    /// allocation the same declaration governs (count <= allocation).
    | InputBufferBound of count: int64 * allocation: int64
    /// Every possible immutable origin supplies this same invocation's count
    /// and logical extent. Storage includes the sentinel, the read excludes it.
    | StringBorrowBound of origins: (bigint * bigint * bigint) list
    /// For any successful read of r bytes, 1 <= r <= capacity, the trimmed copy
    /// of r - 1 bytes is within bound.
    | InputCopyBound of capacity: int64 * bound: int64
    | FiniteLinearRecurrence of FiniteLinearRecurrenceModel
    /// Every prefix of finitely many signed additive effects. Source evidence
    /// separately binds each (maximum executions, exact delta) contribution to
    /// current typed stores and actual memoization-instance activation counts.
    | FiniteAdditiveEffects of initial: bigint * contributions: (bigint * bigint) list * lower: bigint * upper: bigint
    | ForeignResultCoverage of ForeignResultCoverageModel
    | ResourceConversion of ResourceConversionModel
    | ResourceCleanup of ResourceCleanupModel
    | OptionalEntryArgumentConversion of OptionalEntryArgumentConversionModel
    | OptionalEntryAbsenceArgumentConversion of OptionalEntryAbsenceArgumentConversionModel
    | ZeroCopyBufferExtent of ZeroCopyBufferExtentModel
    | BufferRetentionDomination of BufferRetentionDominationModel
    | UncountedPathTermination of UncountedPathTerminationModel
    | BorrowedResultViewScope of BorrowedResultViewScopeModel
    | BufferAbsenceArgumentConversion of BufferAbsenceArgumentConversionModel
    /// Settled M10 BAREWire zero-copy shared-buffer placement obligation (FS9220-FS9223).
    | SharedBufferPlacementObligation of obligation: BAREWire.Platform.Obligation
    /// One dynamic snapshot count is shared by the write, complete copy and
    /// allocation. Exact source incidence is replayed separately from bounds.
    | SnapshotBorrowBound of count: NodeId * snapshot: NodeId * copy: NodeId * allocation: NodeId * minimum: bigint * maximum: bigint * elementBytes: bigint * allocationCapacity: bigint
    | MaterializedNulSentinel of entryIndex: int * relativeOffset: int * observedEntryIndex: int * observedRelativeOffset: int * observedByte: byte
    | OmittedNulSentinel

/// The obligation record carried by an Obligation node.
type ObligationInfo = {
    /// Stable anchor name: the identity that travels through both dispatches
    Id: string
    /// The family (callsheet vocabulary): "storage-reservation", "buffer-capacity", ...
    Kind: string
    /// SMT-LIB logic fragment: "QF_LIA" or "QF_BV"
    Logic: string
    /// Human-readable statement (ledger and demo surface)
    Statement: string
    /// Origin. A program site is file:line:col; a declaration is
    /// `<description id>:<declaration name>` (BAREWire Platform/Obligations.fs).
    Source: string
    /// External rule cross-references (CWE ids)
    Refs: string list
    Body: ObligationBody
}

//-------------------------------------------------------------------------
// Semantic Node Kind
//-------------------------------------------------------------------------

/// The kind of semantic node - what syntactic/semantic construct it represents
[<RequireQualifiedAccess>]
type SemanticKind =
    | Binding of name: string * isMutable: bool * isRecursive: bool * declRoot: DeclRoot option
    | Application of func: NodeId * args: NodeId list
    | Lambda of parameters: (string * NativeType * NodeId) list * body: NodeId * captures: CaptureInfo list * enclosingFunction: string option * context: LambdaContext
    | Literal of value: NativeLiteral
    | VarRef of name: string * definition: NodeId option
    | Match of scrutinee: NodeId * cases: MatchCase list
    /// Structural elimination (catamorphism) — Baker-enriched form of Match.
    /// Preserves the fold structure: constructor index → (bindings, body).
    /// No DUGetTag, comparison, or IfThenElse nodes — those are elision concerns.
    | CaseElimination of scrutinee: NodeId * arms: CaseArm list
    | Sequential of nodes: NodeId list
    | WhileLoop of guard: NodeId * body: NodeId
    /// Baker-settled finite continuation selection. Each child is a complete
    /// region; the witness pulls those regions without discovering successors.
    | ContinuationDispatch of selector: NodeId * cases: (int * NodeId) list * otherwise: NodeId
    /// Typed access to a slot whose identity and layout belong to a settled
    /// continuation frame. The slot reference is not an initializer demand.
    | FrameRead of frame: NodeId * slot: NodeId
    /// Borrow the typed cell view, retaining its frame's lifetime obligation.
    | FrameBorrow of frame: NodeId * slot: NodeId
    | FrameWrite of frame: NodeId * slot: NodeId * value: NodeId
    /// Transient activation storage, separate from the persistent suspension
    /// frame. Its exact slots and extent are settled on the owning continuation.
    | ContinuationStorage of owner: NodeId
    /// Internal caller-owned destination for one sequence factory result.
    /// Allocation does not initialize the frame; the factory constructor does.
    | ContinuationAllocate of owner: NodeId
    /// Uninitialized owned aggregate backing at a proven activation occurrence.
    | AggregateStorage of source: NodeId
    /// Initialize a case in an explicit typed destination; returns unit.
    | DUInitialize of destination: NodeId * caseName: string * caseIndex: int * payload: NodeId option
    /// A logical callable retains its implementation separately from its
    /// actual environment value. The implementation body remains deferred.
    | ClosureValue of implementation: NodeId * environment: NodeId
    /// Formation snapshots already evaluated captures at this occurrence.
    /// Slot identities are provenance, never demands to reevaluate declarations.
    | EnvironmentCreate of owner: NodeId * initializers: (NodeId * NodeId) list
    /// Caller-owned storage for one returned callable environment; initialization
    /// remains at the original formation frontier in the factory.
    | EnvironmentAllocate of owner: NodeId
    | EnvironmentReference of callable: NodeId
    | EnvironmentRead of environment: NodeId * slot: NodeId
    | EnvironmentBorrow of environment: NodeId * slot: NodeId
    | EnvironmentWrite of environment: NodeId * slot: NodeId * value: NodeId
    | ForLoop of var: string * start: NodeId * finish: NodeId * isUp: bool * body: NodeId
    | ForEach of var: string * formal: NodeId * collection: NodeId * body: NodeId
    | IfThenElse of guard: NodeId * thenBranch: NodeId * elseBranch: NodeId option
    /// Always-active source invariant. The reached condition is demanded once;
    /// false terminates with this diagnostic, rather than returning a value.
    | Require of condition: NodeId * diagnostic: string
    | TryWith of body: NodeId * handler: NodeId
    | TryFinally of body: NodeId * cleanup: NodeId
    | RecordExpr of fields: (string * NodeId) list * copyFrom: NodeId option
    | UnionCase of caseName: string * caseIndex: int * payload: NodeId option
    /// Extract tag from a DU value (returns i8 or i16 depending on case count)
    | DUGetTag of duValue: NodeId * duType: NativeType
    /// Type-safe payload extraction via case eliminator (pointer bitcast + typed extraction)
    | DUEliminate of duValue: NodeId * caseIndex: int * caseName: string * payloadType: NativeType
    /// Construct a DU value in the specified arena (or implicit arena if None)
    | DUConstruct of caseName: string * caseIndex: int * payload: NodeId option * arenaHint: NodeId option
    | TupleExpr of elements: NodeId list
    | ArrayExpr of elements: NodeId list
    /// Internal region-owned storage. Its source constructor owns initialization.
    | ArrayAllocate of count: NodeId
    | ListExpr of elements: NodeId list
    | FieldGet of expr: NodeId * fieldName: string
    /// Baker's read-only view; public String.toBytes remains a copying operation.
    | StringByteBorrow of source: NodeId
    | FieldSet of expr: NodeId * fieldName: string * value: NodeId
    | IndexGet of expr: NodeId * index: NodeId
    | IndexSet of expr: NodeId * index: NodeId * value: NodeId
    | NamedIndexedPropertySet of expr: NodeId * propName: string * index: NodeId * value: NodeId
    | TypeAnnotation of expr: NodeId * annotatedType: NativeType
    | Upcast of expr: NodeId * targetType: NativeType
    | Downcast of expr: NodeId * targetType: NativeType
    | TypeTest of expr: NodeId * testType: NativeType
    | AddressOf of expr: NodeId * isByref: bool
    | CellAddress of binding: NodeId
    | ElementAddress of buffer: NodeId * index: NodeId
    | FieldAddress of receiver: NodeId * field: string
    | Reborrow of reference: NodeId
    | Deref of expr: NodeId
    | Set of target: NodeId * value: NodeId
    | PlatformBinding of name: string
    | Intrinsic of info: IntrinsicInfo
    | TraitCall of memberName: string * constrainedTypes: NativeType list * arg: NodeId
    | Quote of expr: NodeId * isTyped: bool
    | ObjectExpr of interfaceType: NativeType * members: NodeId list
    | ModuleDef of name: string * members: NodeId list
    | TypeDef of name: string * kind: TypeDefKind * members: NodeId list
    | MemberDef of name: string * kind: MemberKind * body: NodeId option
    | InterpolatedString of parts: InterpolatedPart list
    | PatternBinding of name: string
    | LazyExpr of body: NodeId * captures: CaptureInfo list
    | LazyForce of lazyValue: NodeId
    /// Explicit shallow demand. Owning elaboration retains the activated
    /// frontier and sharing identity; this is not a recursive force operation.
    | EagerExpr of operand: NodeId
    /// Canonical explicit lazy value: code and the actual memoization instance
    /// remain separate. The environment never contains a function address.
    | LazyValue of thunk: NodeId * environment: NodeId
    /// Only computed=false and exact capture inputs are initialized here.
    /// The typed cached-result declaration has no initial value.
    | LazyEnvironment of owner: NodeId * initializers: (NodeId * NodeId) list
    /// Caller-owned raw storage. The constructor initializes computed/captures;
    /// allocation alone supplies neither initialization nor lifetime evidence.
    | LazyAllocate of owner: NodeId
    | LazyEnvironmentReference of lazyValue: NodeId
    | LazyRead of environment: NodeId * slot: NodeId
    | LazyBorrow of environment: NodeId * slot: NodeId
    | LazyWrite of environment: NodeId * slot: NodeId * value: NodeId
    | SeqExpr of body: NodeId * captures: CaptureInfo list
    | Yield of value: NodeId
    | YieldBang of seq: NodeId
    | TupleGet of tuple: NodeId * index: int
    | Error of message: string
    /// A proof obligation as a graph citizen. Its constraining structure is
    /// the source set of its hyperedge in F; it is never on the emission spine.
    | Obligation of ObligationInfo

/// Kind of type definition
and TypeDefKind =
    | RecordDef of fields: (string * NativeType) list
    | UnionDef of cases: (string * (string option * NativeType) list) list
    | ClassDef
    | InterfaceDef
    | StructDef
    | EnumDef of cases: (string * NativeLiteral) list  // Uses NativeLiteral, not NativeLiteral
    | AbbreviationDef of target: NativeType

/// Kind of member
and MemberKind =
    | Method
    | Property
    | Field
    | Constructor
    | Event

module SemanticKind =
    let private render includePayload = function
        | SemanticKind.Binding(name, _, _, _) -> if includePayload then sprintf "Binding(%s)" name else "Binding"
        | SemanticKind.Application(func, _) -> if includePayload then sprintf "Application(%d)" (NodeId.value func) else "Application"
        | SemanticKind.Lambda(_, body, _, _, _) -> if includePayload then sprintf "Lambda(%d)" (NodeId.value body) else "Lambda"
        | SemanticKind.Literal _ -> "Literal"
        | SemanticKind.VarRef(name, _) -> if includePayload then sprintf "VarRef(%s)" name else "VarRef"
        | SemanticKind.Match(scrutinee, _) -> if includePayload then sprintf "Match(%d)" (NodeId.value scrutinee) else "Match"
        | SemanticKind.CaseElimination(scrutinee, _) -> if includePayload then sprintf "CaseElimination(%d)" (NodeId.value scrutinee) else "CaseElimination"
        | SemanticKind.Sequential _ -> "Sequential"
        | SemanticKind.WhileLoop(guard, body) -> if includePayload then sprintf "WhileLoop(%d, %d)" (NodeId.value guard) (NodeId.value body) else "WhileLoop"
        | SemanticKind.ContinuationDispatch(selector, _, otherwise) -> if includePayload then sprintf "ContinuationDispatch(%d, %d)" (NodeId.value selector) (NodeId.value otherwise) else "ContinuationDispatch"
        | SemanticKind.FrameRead(frame, slot) -> if includePayload then sprintf "FrameRead(%d, %d)" (NodeId.value frame) (NodeId.value slot) else "FrameRead"
        | SemanticKind.FrameBorrow(frame, slot) -> if includePayload then sprintf "FrameBorrow(%d, %d)" (NodeId.value frame) (NodeId.value slot) else "FrameBorrow"
        | SemanticKind.FrameWrite(frame, slot, value) -> if includePayload then sprintf "FrameWrite(%d, %d, %d)" (NodeId.value frame) (NodeId.value slot) (NodeId.value value) else "FrameWrite"
        | SemanticKind.ContinuationStorage owner -> if includePayload then sprintf "ContinuationStorage(%d)" (NodeId.value owner) else "ContinuationStorage"
        | SemanticKind.ContinuationAllocate owner -> if includePayload then sprintf "ContinuationAllocate(%d)" (NodeId.value owner) else "ContinuationAllocate"
        | SemanticKind.AggregateStorage source -> if includePayload then sprintf "AggregateStorage(%d)" (NodeId.value source) else "AggregateStorage"
        | SemanticKind.DUInitialize(destination, caseName, caseIndex, _) -> if includePayload then sprintf "DUInitialize(%d, %s#%d)" (NodeId.value destination) caseName caseIndex else "DUInitialize"
        | SemanticKind.ClosureValue(implementation, environment) -> if includePayload then sprintf "ClosureValue(%d, %d)" (NodeId.value implementation) (NodeId.value environment) else "ClosureValue"
        | SemanticKind.EnvironmentCreate(owner, _) -> if includePayload then sprintf "EnvironmentCreate(%d)" (NodeId.value owner) else "EnvironmentCreate"
        | SemanticKind.EnvironmentAllocate owner -> if includePayload then sprintf "EnvironmentAllocate(%d)" (NodeId.value owner) else "EnvironmentAllocate"
        | SemanticKind.EnvironmentReference callable -> if includePayload then sprintf "EnvironmentReference(%d)" (NodeId.value callable) else "EnvironmentReference"
        | SemanticKind.EnvironmentRead(environment, slot) -> if includePayload then sprintf "EnvironmentRead(%d, %d)" (NodeId.value environment) (NodeId.value slot) else "EnvironmentRead"
        | SemanticKind.EnvironmentBorrow(environment, slot) -> if includePayload then sprintf "EnvironmentBorrow(%d, %d)" (NodeId.value environment) (NodeId.value slot) else "EnvironmentBorrow"
        | SemanticKind.EnvironmentWrite(environment, slot, value) -> if includePayload then sprintf "EnvironmentWrite(%d, %d, %d)" (NodeId.value environment) (NodeId.value slot) (NodeId.value value) else "EnvironmentWrite"
        | SemanticKind.ForLoop(var, _, _, _, _) -> if includePayload then sprintf "ForLoop(%s)" var else "ForLoop"
        | SemanticKind.ForEach(var, _, _, _) -> if includePayload then sprintf "ForEach(%s)" var else "ForEach"
        | SemanticKind.IfThenElse(guard, thenBranch, _) -> if includePayload then sprintf "IfThenElse(%d, %d)" (NodeId.value guard) (NodeId.value thenBranch) else "IfThenElse"
        | SemanticKind.Require(condition, diagnostic) -> if includePayload then sprintf "Require(%d, %s)" (NodeId.value condition) diagnostic else "Require"
        | SemanticKind.TryWith(body, handler) -> if includePayload then sprintf "TryWith(%d, %d)" (NodeId.value body) (NodeId.value handler) else "TryWith"
        | SemanticKind.TryFinally(body, cleanup) -> if includePayload then sprintf "TryFinally(%d, %d)" (NodeId.value body) (NodeId.value cleanup) else "TryFinally"
        | SemanticKind.RecordExpr _ -> "RecordExpr"
        | SemanticKind.UnionCase(caseName, caseIndex, _) -> if includePayload then sprintf "UnionCase(%s#%d)" caseName caseIndex else "UnionCase"
        | SemanticKind.DUGetTag(duValue, _) -> if includePayload then sprintf "DUGetTag(%d)" (NodeId.value duValue) else "DUGetTag"
        | SemanticKind.DUEliminate(duValue, caseIndex, caseName, _) -> if includePayload then sprintf "DUEliminate(%d, %s#%d)" (NodeId.value duValue) caseName caseIndex else "DUEliminate"
        | SemanticKind.DUConstruct(caseName, caseIndex, _, _) -> if includePayload then sprintf "DUConstruct(%s#%d)" caseName caseIndex else "DUConstruct"
        | SemanticKind.TupleExpr _ -> "TupleExpr"
        | SemanticKind.ArrayExpr _ -> "ArrayExpr"
        | SemanticKind.ArrayAllocate count -> if includePayload then sprintf "ArrayAllocate(%d)" (NodeId.value count) else "ArrayAllocate"
        | SemanticKind.ListExpr _ -> "ListExpr"
        | SemanticKind.FieldGet(expr, fieldName) -> if includePayload then sprintf "FieldGet(%d, %s)" (NodeId.value expr) fieldName else "FieldGet"
        | SemanticKind.StringByteBorrow source -> if includePayload then sprintf "StringByteBorrow(%d)" (NodeId.value source) else "StringByteBorrow"
        | SemanticKind.FieldSet(expr, fieldName, value) -> if includePayload then sprintf "FieldSet(%d, %s, %d)" (NodeId.value expr) fieldName (NodeId.value value) else "FieldSet"
        | SemanticKind.IndexGet(expr, index) -> if includePayload then sprintf "IndexGet(%d, %d)" (NodeId.value expr) (NodeId.value index) else "IndexGet"
        | SemanticKind.IndexSet(expr, index, value) -> if includePayload then sprintf "IndexSet(%d, %d, %d)" (NodeId.value expr) (NodeId.value index) (NodeId.value value) else "IndexSet"
        | SemanticKind.NamedIndexedPropertySet(expr, propName, index, value) -> if includePayload then sprintf "NamedIndexedPropertySet(%d, %s, %d, %d)" (NodeId.value expr) propName (NodeId.value index) (NodeId.value value) else "NamedIndexedPropertySet"
        | SemanticKind.TypeAnnotation(expr, _) -> if includePayload then sprintf "TypeAnnotation(%d)" (NodeId.value expr) else "TypeAnnotation"
        | SemanticKind.Upcast(expr, _) -> if includePayload then sprintf "Upcast(%d)" (NodeId.value expr) else "Upcast"
        | SemanticKind.Downcast(expr, _) -> if includePayload then sprintf "Downcast(%d)" (NodeId.value expr) else "Downcast"
        | SemanticKind.TypeTest(expr, _) -> if includePayload then sprintf "TypeTest(%d)" (NodeId.value expr) else "TypeTest"
        | SemanticKind.AddressOf(expr, isByref) -> if includePayload then sprintf "AddressOf(%d, byref=%b)" (NodeId.value expr) isByref else "AddressOf"
        | SemanticKind.CellAddress binding -> if includePayload then sprintf "CellAddress(%d)" (NodeId.value binding) else "CellAddress"
        | SemanticKind.ElementAddress(buffer, index) -> if includePayload then sprintf "ElementAddress(%d, %d)" (NodeId.value buffer) (NodeId.value index) else "ElementAddress"
        | SemanticKind.FieldAddress(receiver, field) -> if includePayload then sprintf "FieldAddress(%d, %s)" (NodeId.value receiver) field else "FieldAddress"
        | SemanticKind.Reborrow reference -> if includePayload then sprintf "Reborrow(%d)" (NodeId.value reference) else "Reborrow"
        | SemanticKind.Deref expr -> if includePayload then sprintf "Deref(%d)" (NodeId.value expr) else "Deref"
        | SemanticKind.Set(target, value) -> if includePayload then sprintf "Set(%d, %d)" (NodeId.value target) (NodeId.value value) else "Set"
        | SemanticKind.PlatformBinding name -> if includePayload then sprintf "PlatformBinding(%s)" name else "PlatformBinding"
        | SemanticKind.Intrinsic { FullName = fullName } -> if includePayload then sprintf "Intrinsic(%s)" fullName else "Intrinsic"
        | SemanticKind.TraitCall(memberName, _, arg) -> if includePayload then sprintf "TraitCall(%s, %d)" memberName (NodeId.value arg) else "TraitCall"
        | SemanticKind.Quote(expr, isTyped) -> if includePayload then sprintf "Quote(%d, typed=%b)" (NodeId.value expr) isTyped else "Quote"
        | SemanticKind.ObjectExpr _ -> "ObjectExpr"
        | SemanticKind.ModuleDef(name, _) -> if includePayload then sprintf "ModuleDef(%s)" name else "ModuleDef"
        | SemanticKind.TypeDef(name, _, _) -> if includePayload then sprintf "TypeDef(%s)" name else "TypeDef"
        | SemanticKind.MemberDef(name, _, _) -> if includePayload then sprintf "MemberDef(%s)" name else "MemberDef"
        | SemanticKind.InterpolatedString _ -> "InterpolatedString"
        | SemanticKind.PatternBinding name -> if includePayload then sprintf "PatternBinding(%s)" name else "PatternBinding"
        | SemanticKind.LazyExpr(body, _) -> if includePayload then sprintf "LazyExpr(%d)" (NodeId.value body) else "LazyExpr"
        | SemanticKind.LazyForce lazyValue -> if includePayload then sprintf "LazyForce(%d)" (NodeId.value lazyValue) else "LazyForce"
        | SemanticKind.EagerExpr operand -> if includePayload then sprintf "EagerExpr(%d)" (NodeId.value operand) else "EagerExpr"
        | SemanticKind.LazyValue(thunk, environment) -> if includePayload then sprintf "LazyValue(%d, %d)" (NodeId.value thunk) (NodeId.value environment) else "LazyValue"
        | SemanticKind.LazyEnvironment(owner, _) -> if includePayload then sprintf "LazyEnvironment(%d)" (NodeId.value owner) else "LazyEnvironment"
        | SemanticKind.LazyAllocate owner -> if includePayload then sprintf "LazyAllocate(%d)" (NodeId.value owner) else "LazyAllocate"
        | SemanticKind.LazyEnvironmentReference lazyValue -> if includePayload then sprintf "LazyEnvironmentReference(%d)" (NodeId.value lazyValue) else "LazyEnvironmentReference"
        | SemanticKind.LazyRead(environment, slot) -> if includePayload then sprintf "LazyRead(%d, %d)" (NodeId.value environment) (NodeId.value slot) else "LazyRead"
        | SemanticKind.LazyBorrow(environment, slot) -> if includePayload then sprintf "LazyBorrow(%d, %d)" (NodeId.value environment) (NodeId.value slot) else "LazyBorrow"
        | SemanticKind.LazyWrite(environment, slot, value) -> if includePayload then sprintf "LazyWrite(%d, %d, %d)" (NodeId.value environment) (NodeId.value slot) (NodeId.value value) else "LazyWrite"
        | SemanticKind.SeqExpr(body, _) -> if includePayload then sprintf "SeqExpr(%d)" (NodeId.value body) else "SeqExpr"
        | SemanticKind.Yield value -> if includePayload then sprintf "Yield(%d)" (NodeId.value value) else "Yield"
        | SemanticKind.YieldBang seq -> if includePayload then sprintf "YieldBang(%d)" (NodeId.value seq) else "YieldBang"
        | SemanticKind.TupleGet(tuple, index) -> if includePayload then sprintf "TupleGet(%d, %d)" (NodeId.value tuple) index else "TupleGet"
        | SemanticKind.Error message -> if includePayload then sprintf "Error(%s)" message else "Error"
        | SemanticKind.Obligation { Id = obligationId } -> if includePayload then sprintf "Obligation(%s)" obligationId else "Obligation"

    let describe kind = render true kind
    let internal caseName kind = render false kind

//-------------------------------------------------------------------------
// Program Hypergraph: the edge set (F) and its annotation (beta)
//-------------------------------------------------------------------------
//
// PHG = (V, F, alpha, beta) -- arxiv-papers/program-hypergraph-paper.md 2.1.
//   V      the node set                     (SemanticGraph.Nodes)
//   F      the hyperedge set                (SemanticGraph.Edges)
//   alpha  per-node annotation              (Type, ArenaAffinity, LayoutHint, Metadata)
//   beta   per-edge annotation              (Class, Role, Ordinal)
//
// A hyperedge is f = (S_f, t_f, lambda_f): a SOURCE SET that produces or
// constrains a TARGET. The PSG is the degenerate case in which every
// |S_f| = 1, so this embedding preserves behaviour by construction (2.4).
//
// DIRECTION. Sources produce or constrain the target. An Application's callee
// and arguments are the sources of the Application node; a VarRef's definition
// is the source of the VarRef. Reachability therefore walks target -> sources,
// which is the direction the existing parent -> children walk already takes.
//
// INVARIANT I1 (enumerated source sets). S_f is finite and fixed at
// elaboration. Nothing may construct an edge whose source set is open; that is
// what keeps the obligations these edges will carry quantifier-free.

/// Explicit demand is conditional on activation of this exact frontier.
/// These cases do not mark an enclosing deferred computation as a root.
[<RequireQualifiedAccess>]
type EagerFrontier =
    | Binding
    | Actual
    | Component
    | Expression

/// How an edge participates in the graph's projections.
[<RequireQualifiedAccess>]
type LoopRangeResidual =
    | Guard
    | Step
    | OtherWrites
    | ConditionalUpdate
    | CapturedCell
    | UnknownEffect
    | Reentry
    | NonAdditive
    | MissingBound
    /// The compiler's bounded certificate-construction work was exhausted.
    /// This is not a source numeric width or a representation fallback.
    | ProofResources

/// Source boundary facts are carried by joint Baker rows, before publication.
[<RequireQualifiedAccess>]
type MeetKind = ExtendUnsigned | ExtendSigned | Truncate | ExtendFloat | TruncateFloat

type Meet = { Consumer: NodeId; Operand: NodeId; From: int; To: int; Adapt: MeetKind }

type ProgramImageCodeLifetime = {
    Module: NodeId
    Binding: NodeId
    Implementation: NodeId
}

[<RequireQualifiedAccess>]
type BoundaryScalar =
    | Integer of bits: int * signed: bool
    | Boolean
    | Entry of invocation: NodeId
    /// Exact resource declaration owns the opaque native ABI and nullability.
    /// This is neither a source integer nor permission to expose an address.
    | ResourceHandle of declaration: NodeId * nullable: bool
    /// Exact direct-call writable byte-buffer declaration; never a numeric scalar.
    | WritableBytes of declaration: NodeId
    /// Exact direct-call read-only byte or UTF-8 buffer declaration; never a CString or nullable scalar.
    | ReadOnlyBytes of declaration: NodeId
    /// Exact borrowed result view declaration returned at the boundary (NULL -> None strictly at boundary).
    | BorrowedBytes of declaration: NodeId

/// A physical slot settled by the source numeric/layout owner.
[<RequireQualifiedAccess>]
type SettledSlot =
    | InlineBytes of bytes: int * alignment: int
    | Integer of bits: int * representation: string option
    | Bool
    | Char
    | Real of bits: int
    | Pointer of words: int
    | Unit
    | Opaque of what: string
    /// Nonnull, nonspatial logical handle. Alignment is settled independently
    /// from the selected target layout; width does not imply alignment.
    | CHandle of handleType: TypeIdentity * bits: int * alignment: int

type SettledField = { Name: string; Slot: SettledSlot; Offset: int option; Size: int option; Align: int option }

[<RequireQualifiedAccess>]
type SettledLayout =
    | Record of fields: SettledField list * size: int option * align: int option
    | Union of cases: (string * SettledSlot option) list * payloadOffset: int option * size: int option * align: int option

/// Immutable source representation. No checker cells or native-type lookup is
/// available to a witness through this contract.
[<RequireQualifiedAccess>]
type ValueRepresentation =
    | Scalar of SettledSlot
    | Buffer of count: int option * element: ValueRepresentation
    | Record of fields: (string * ValueRepresentation) list * placement: (int list * int * int) option
    /// The slot row owns selector/environment data placement. Code is not data.
    | CallableComponent of slot: NodeId * data: ValueRepresentation
    | Union of cases: (string * ValueRepresentation list) list * placement: (int * int * int) option
    | Tag of cases: int

type ScalarCarrier = {
    Site: NodeId
    Slot: SettledSlot
    Range: ValueRange
    Representation: NumericRepresentation option
    Declaration: NodeId option
    SourceType: TypeIdentity
    Obligations: NodeId list
    Participants: Set<NodeId>
}

/// Exact source-authorized transport into the selected platform's index domain.
type NumericIndexTransport = {
    Site: NodeId
    Operand: NodeId
    Carrier: ScalarCarrier
    PointerDeclaration: NodeId
    PointerBits: int
    Unsigned: bool
    Capacity: ValueRange
    Obligation: NodeId
    Participants: Set<NodeId>
}

[<RequireQualifiedAccess>]
type NumericOperationKind =
    | Add | Subtract | Multiply | Divide | Remainder
    | BitAnd | BitOr | BitXor | ShiftLeft | ShiftRight
    | Equal | NotEqual | Less | LessOrEqual | Greater | GreaterOrEqual
    | Negate | Complement | Identity | LogicalNot

[<RequireQualifiedAccess>]
type NumericOperationForm = Integer of signed: bool | Real | Boolean | Unit | OpaqueReference

type NumericOperationOperand = { Actual: NodeId; Carrier: ScalarCarrier option; Adaptation: Meet option }
type NumericOperationWitness = {
    Site: NodeId; Callee: NodeId; Kind: NumericOperationKind; Form: NumericOperationForm
    Operands: NumericOperationOperand list; OperationCarrier: SettledSlot option
    Representation: NumericRepresentation option; Declaration: NodeId option
    Result: ScalarCarrier; ResultAdaptation: Meet option; Range: ValueRange option
    Obligations: NodeId list; Participants: Set<NodeId>
}
type NumericOperationProof = {
    Site: NodeId; Obligation: NodeId; Body: ObligationBody; Participants: Set<NodeId>; Proven: bool
}

type BoundaryDeclarationFact = {
    Form: string
    Text: string list
    Numbers: bigint list
    References: NodeId list
    Children: NodeId list
    Parent: NodeId option
    SourceType: TypeIdentity
}

/// A source-declared resource protocol only. This row grants no nullable-word
/// conversion, acquisition, cleanup, alias retirement or execution authority.
type BoundaryResourceDeclaration = {
    Identity: NodeId
    Acquisition: NodeId
    AcquisitionBody: NodeId
    AcquisitionDescriptor: NodeId
    Release: NodeId
    ReleaseBody: NodeId
    ReleaseDescriptor: NodeId
    ReleaseFormal: NodeId
    ReleaseOrdinal: int
    PointerBits: int
    AcquisitionType: TypeIdentity
    ResultType: TypeIdentity
    HandleType: TypeIdentity
    Contract: BAREWire.Descriptors.ResourceDescriptor
    DeclarationFacts: Map<NodeId, BoundaryDeclarationFact>
    Participants: Set<NodeId>
}

/// Declaration provenance only; no writable borrow or foreign effect authority.
type BoundaryWritableBufferDeclaration = {
    Identity: NodeId
    Declaration: NodeId
    Body: NodeId
    Formals: NodeId list
    Descriptor: NodeId
    Parameter: int
    CountParameter: int
    BufferFormal: NodeId
    CountFormal: NodeId
    Contract: BAREWire.Descriptors.WritableBufferDescriptor
    DeclarationFacts: Map<NodeId, BoundaryDeclarationFact>
    Participants: Set<NodeId>
}

/// Current direct application and finite byte-storage/proof incidence.
type BoundaryWritableBufferUse = {
    Call: NodeId
    Declaration: NodeId
    Parameter: int
    CountParameter: int
    Buffer: NodeId
    Count: NodeId
    Allocation: NodeId
    Capacity: NodeId
    ByteFormat: NodeId
    CountCoverage: NodeId
    StorageCoverage: NodeId
    Participants: Set<NodeId>
}

[<RequireQualifiedAccess>]
type BoundaryFixedType =
    | EntryPointer of bits: int
    | Integer of bits: int * signed: bool

type BoundaryImport = {
    Identity: NodeId
    Binding: NodeId
    Scope: NodeId
    Library: string
    Symbol: string
    CallingConvention: string
    DeclarationPath: NodeId list
    Parameters: (NodeId * BoundaryScalar) list
    FixedSentinels: (int * string * int * BoundaryFixedType) list
    Result: BoundaryScalar option
    Participants: Set<NodeId>
    SourceTypes: Map<NodeId, TypeIdentity>
    DeclarationFacts: Map<NodeId, BoundaryDeclarationFact>
}

/// One source Option selection at a foreign operand; support belongs to its call.
type BoundaryOptionalEntry = {
    Construction: NodeId
    CaseOrdinal: int
    Payload: NodeId option
    Formation: NodeId option
    Transport: Set<NodeId>
    Obligation: NodeId
}

[<RequireQualifiedAccess>]
type BoundaryOptionalEntryChoice =
    | Direct of BoundaryOptionalEntry
    | Conditional of selection: NodeId * tagProjection: NodeId * whenTrue: BoundaryOptionalEntry * whenFalse: BoundaryOptionalEntry

module BoundaryOptionalEntryChoice =
    let leaves = function
        | BoundaryOptionalEntryChoice.Direct entry -> [entry]
        | BoundaryOptionalEntryChoice.Conditional(_, _, whenTrue, whenFalse) -> [whenTrue; whenFalse]

[<RequireQualifiedAccess>]
type BufferAbsenceInputRole =
    | Binding | Parameter | Hypothesis | HypothesisIdentity | HypothesisVersion | HypothesisSource

/// Independent quoted BAREWire.Descriptors.BufferAbsenceContract promise.
type BoundaryBufferAbsence = {
    Quote: NodeId
    DescriptorBinding: NodeId
    Record: NodeId
    Import: NodeId
    Parameter: int
    Formal: NodeId
    BufferDeclaration: NodeId
    Contract: BAREWire.Descriptors.BufferAbsenceContract
    SourcePath: NodeId list
    Inputs: (BufferAbsenceInputRole * NodeId list) list
    DeclarationFacts: Map<NodeId, BoundaryDeclarationFact>
}

/// Call-site operand selection converting interior Option<'Buffer> strictly at the
/// foreign call boundary (`None -> 0`), keeping interior fat pointers non-null.
type BoundaryBufferAbsenceSelection = {
    Construction: NodeId
    CaseOrdinal: int
    Payload: NodeId option
    Absence: NodeId
    Transport: NodeId list
    Obligation: NodeId
}

[<RequireQualifiedAccess>]
type BoundaryBufferAbsenceChoice =
    | Direct of BoundaryBufferAbsenceSelection
    | Conditional of selection: NodeId * tagProjection: NodeId * whenTrue: BoundaryBufferAbsenceSelection * whenFalse: BoundaryBufferAbsenceSelection

[<RequireQualifiedAccess>]
module BoundaryBufferAbsenceChoice =
    let leaves = function
        | BoundaryBufferAbsenceChoice.Direct selected -> [selected]
        | BoundaryBufferAbsenceChoice.Conditional(_, _, whenTrue, whenFalse) -> [whenTrue; whenFalse]

type BoundaryOperand = { Actual: NodeId; Formal: NodeId; Abi: BoundaryScalar; Adaptation: Meet option; OptionalEntry: BoundaryOptionalEntryChoice option; BufferAbsence: BoundaryBufferAbsenceChoice option }

/// Current source incidence for a separately stated process-link assumption.
/// Identity/Version/Source belong to Contract, not this revision's node IDs.
type BoundaryLoading = {
    Identity: NodeId
    Binding: NodeId
    Selector: string
    Contract: BAREWire.Platform.ProcessLinkContract
    Platform: NodeId
    Core: NodeId
    DeclarationFacts: Map<NodeId, BoundaryDeclarationFact>
    Participants: Set<NodeId>
}

/// A typed imported entry retains its declaration and current immutable
/// transport; it owns no closure environment or compiler-image code lifetime.
type BoundaryEntry = {
    Formation: NodeId
    Operand: NodeId
    Import: NodeId
    Declaration: NodeId
    Loading: NodeId
    SourceType: TypeIdentity
    Transport: Set<NodeId>
    Participants: Set<NodeId>
}

/// Receiving contracts supply native ABI, not ordinary callable authority.
type NativeEntrySignature = {
    Parameters: BoundaryScalar list
    Result: BoundaryScalar option
    CallingConvention: string
}

[<RequireQualifiedAccess>]
type BoundaryCallbackExtent =
    | DuringCall
    | ProcessExit of ExitBinding: NodeId option * SuccessStatus: int
    | Retained of Owner: int * Releases: BAREWire.Descriptors.RetentionRelease array

type BoundaryCallbackRegistration = {
    Call: NodeId
    Parameter: int
    Formation: NodeId
    Invocation: NodeId
    Result: NodeId
    Context: NodeId list
    Participants: Set<NodeId>
}

type BoundaryCallbackInvocation = {
    Identity: NodeId
    Import: NodeId
    Parameter: int
    Formal: NodeId
    Scope: NodeId
    Contract: BAREWire.Descriptors.CallbackInvocationContract
    Signature: NativeEntrySignature
    Extent: BoundaryCallbackExtent
    Participants: Set<NodeId>
}

[<RequireQualifiedAccess>]
type CallbackAbsenceInputRole =
    | Binding | Parameter | Hypothesis | HypothesisIdentity | HypothesisVersion | HypothesisSource

/// Independent quoted absence promise, with complete current source content.
/// Invocation names the receiving descriptor, never a callable occurrence.
type BoundaryCallbackAbsence = {
    Quote: NodeId
    DescriptorBinding: NodeId
    Record: NodeId
    Import: NodeId
    Parameter: int
    Formal: NodeId
    Invocation: NodeId
    Contract: BAREWire.Descriptors.CallbackAbsenceContract
    SourcePath: NodeId list
    Inputs: (CallbackAbsenceInputRole * NodeId list) list
    DeclarationFacts: Map<NodeId, BoundaryDeclarationFact>
}

type BoundaryClosedEntry = {
    Formation: NodeId
    Operand: NodeId
    Declaration: NodeId
    Implementation: NodeId
    Formals: NodeId list
    Body: NodeId
    Lifetime: ProgramImageCodeLifetime
    Invocation: NodeId
    ParameterAdaptations: Meet option list
    ResultAdaptation: Meet option
    Registrations: Map<NodeId * int * NodeId list, BoundaryCallbackRegistration>
    Transport: Set<NodeId>
    Participants: Set<NodeId>
}

/// The role of one occurrence in a relation over nodes (`Participant`).
[<RequireQualifiedAccess>]
type ParticipantRole =
    /// A bounded ordinary binding's exact source activation and demand schedule.
    | DemandBinding | DemandCell | DemandInitializer | DemandAlias | DemandUse
    | DemandScope | DemandFrontier | DemandStatement | DemandPremise
    /// Ordered startup and complete source reads of one runtime callable binding.
    | InitializationBinding | InitializationValue | InitializationSpine | InitializationEntry
    | InitializationUse | InitializationScope | InitializationParent | InitializationPhase
    | InitializationCaller | InitializationCallee | InitializationPremise
    /// Environment reservation occurrences; grouped by allocation, except factory
    /// correspondence grouped by its actual call. Ordinals retain source order.
    | EnvironmentAllocation | EnvironmentBinding | EnvironmentInitializer
    | EnvironmentOwner | EnvironmentImplementation | EnvironmentFormal
    | EnvironmentConstructor | EnvironmentFactory | EnvironmentCall | EnvironmentDestination
    | EnvironmentLayoutProof | EnvironmentSpace | EnvironmentDeclarationInput | EnvironmentAuthorityInput
    /// Callable aggregate incidence, with exact source ordinals and grouping.
    | CallableContract | CallableCarrier | CallableFormation | CallableImplementation
    | CallableEnvironment | CallableLifetime | CallableAdapter
    | AggregateSlot | AggregateDeclaration | AggregateConstruction
    | AggregateValue | AggregateSource | AggregateInput | AggregateWrite | AggregateReadFrontier
    | AggregateSelector | AggregateConstructor | AggregateTag | AggregatePayload
    | Site | Source | ExtentSource | RepresentationDeclaration | Path | Formal
    | ReachingCall | ReachingActual | OmittedCall | OmittedCallActual | OmissionSite | OmittedActual
    | OmissionBinding | OmittedInitializer
    | Callee | CalleeBody | CalleeArgument | CalleeParameter | Ingress | Origin | Construction
    /// The source origin recipe consumed this exact lazy force protocol.
    | LazyStringOrigin
    /// The source origin recipe consumed this exact scoped immutable environment read.
    | CapturedStringOrigin
    /// Final callable guard observations. Direct occurrences use ordinal 0 and
    /// the choice as group. Constructor alternatives use their list ordinal and
    /// choice group; payloads use their field ordinal and constructor group.
    | BranchChoice | BranchGuard | BranchOperator | BranchTagRead | BranchSubject | BranchLiteral
    | BranchTrueArm | BranchFalseArm | BranchSelectedArm | BranchConstructor | BranchPayload
    | ForeignResultDeclaration | ForeignResultCall | ForeignResultContext
    | ForeignResultHypothesis | ForeignResultActual | ForeignResultAbi | ForeignResultDestination
    /// Zero-copy read-only buffer, uncounted path, borrowed result view,
    /// counted entry array, and buffer absence accounts.
    | ReadOnlyBufferDeclaration | ReadOnlyBufferCall | ReadOnlyBufferFormal
    | ReadOnlyBufferActual | ReadOnlyBufferCount | ReadOnlyBufferExtent
    | ReadOnlyBufferResidence | ReadOnlyBufferRetirement
    | UncountedPathSource | UncountedPathStaging
    | BorrowedResultViewDeclaration | BorrowedResultViewCall | BorrowedResultViewOwner
    | BorrowedResultViewCompanion | BorrowedResultViewInvalidation | BorrowedResultViewRead
    | BufferAbsenceQuote | BufferAbsenceFormal | BufferAbsenceCall | BufferAbsenceOperand
    | CountedEntryArrayDeclaration | CountedEntryArrayInvocation
    | RetainedCallbackOwner | RetainedCallbackRelease
    /// Reached ReadOnlyView.ofArray intrinsic and its sole array operand, grouped by the application.
    | ReadOnlyViewCallee | ReadOnlyViewArraySource
    /// Region operation supports and source ports. A retirement count belongs to its original copy.
    | RegionOwner | RegionAllocationSpace | RegionStorageSpace | RegionHandleOperand | RegionCopySource
    | RegionElementCount | RegionRetiredValue | RegionCopyOwner | RegionDeclaration | RegionProof
    /// Region runtime contract descriptor and qualified acquire/release imports (synthetic BoundaryDomain stays in Clef per PSG #40#11578).
    | RegionRuntimeDescriptor | RegionRuntimeAcquire | RegionRuntimeRelease

/// One occurrence in a relation: the node, its role, its ordinal within the role (an
/// argument or parameter position; 0 for a role without positions) and its group. The
/// group is the row's site for the row's own occurrences, the call of an input for the
/// occurrences of that input and for the arguments and parameters of its call, the omission's
/// site for an omitted actual, a callee for its body, and the formal for the formal's ingress.
type Participant = { Node: NodeId; Role: ParticipantRole; Ordinal: int; Group: NodeId }

/// Immutable source types and ordered occurrences of a local demand derivation.
/// A history row records the input schedule, separately from current authority.
type BindingDemandEvidence = {
    SourceTypes: Map<NodeId, TypeIdentity>
    Participants: Participant list
}

/// What was derived before the final demand rows. Its OmissionSite and OmittedActual
/// occurrences name the demand rows it read, each by site, ordinal and actual.
type EarlyDerivation = { Derived: Participant list }

/// The participants of a relation with the status of that evidence. A pending relation
/// states its early derivation, which is not a participant list of the relation.
[<RequireQualifiedAccess>]
type ParticipantEvidence =
    | Pending of EarlyDerivation
    | Established of Participant list

/// Exact read-only buffer declaration provenance settled from a quoted
/// BAREWire.Descriptors.ReadOnlyBufferDescriptor. Grants no write access,
/// nullability, or unverified retention.
type BoundaryReadOnlyBufferDeclaration = {
    Identity: NodeId
    Declaration: NodeId
    Body: NodeId
    Formals: NodeId list
    Descriptor: NodeId
    Parameter: int
    CountParameter: int option
    BufferFormal: NodeId
    CountFormal: NodeId option
    Contract: BAREWire.Descriptors.ReadOnlyBufferDescriptor
    DeclarationFacts: Map<NodeId, BoundaryDeclarationFact>
    Participants: ParticipantEvidence
}

/// Settled crossing mechanism for one read-only byte or UTF-8 text foreign buffer argument.
[<RequireQualifiedAccess>]
type BoundaryReadOnlyBufferCrossing =
    | ExplicitZeroCopy of countParameter: int * countNode: NodeId * extentCapacity: bigint * extentCoverage: NodeId
    | StaticImageNulBorrowed of poolEntry: int * staticOrigin: NodeId * byteLength: bigint * terminationProof: NodeId
    | CallScopedNulStaged of stagingBuffer: NodeId * capacity: int * byteLength: bigint * terminationProof: NodeId

/// Current direct-call read-only buffer or uncounted path crossing account.
type BoundaryReadOnlyBufferUse = {
    Call: NodeId
    Declaration: NodeId
    Parameter: int
    Buffer: NodeId
    Residence: NodeId
    Retirements: NodeId list
    Copies: int
    Crossing: BoundaryReadOnlyBufferCrossing
    RetentionProof: NodeId
    AccessExclusivityProof: NodeId option
    Participants: ParticipantEvidence
}

/// Exact quoted BAREWire.Descriptors.BorrowedResultViewDescriptor provenance.
type BoundaryBorrowedResultViewDeclaration = {
    Identity: NodeId
    Declaration: NodeId
    Body: NodeId
    Formals: NodeId list
    Descriptor: NodeId
    OwnerParameter: int
    OwnerFormal: NodeId
    Contract: BAREWire.Descriptors.BorrowedResultViewDescriptor
    DeclarationFacts: Map<NodeId, BoundaryDeclarationFact>
    Participants: ParticipantEvidence
}

/// Current non-owning foreign result view slice and invalidation-frontier proof.
type BoundaryBorrowedResultViewUse = {
    Call: NodeId
    Declaration: NodeId
    Owner: NodeId
    View: NodeId
    CompanionCall: NodeId option
    CompanionArguments: NodeId list
    CallOrder: int
    Invalidations: NodeId list
    InvalidationOrders: int list
    Reads: NodeId list
    ReadOrders: int list
    NullToNoneBoundary: bool
    ScopeProof: NodeId
    Participants: ParticipantEvidence
}

/// Exact quoted BAREWire.Descriptors.CountedEntryArrayDescriptor provenance.
type BoundaryCountedEntryArray = {
    Identity: NodeId
    Import: NodeId
    Parameter: int
    Invocation: NodeId
    Contract: BAREWire.Descriptors.CountedEntryArrayDescriptor
    DeclarationFacts: Map<NodeId, BoundaryDeclarationFact>
    Participants: ParticipantEvidence
}

/// Settled representation of a declared M10 BAREWire zero-copy shared-buffer placement (Farscape #205).
type BoundarySharedBufferPlacementDeclaration = {
    Identity: NodeId
    Declaration: NodeId
    SpaceNode: NodeId
    BufferSchemaNode: NodeId
    SpaceDescriptorNode: NodeId
    StructDescriptorNode: NodeId
    ViewDescriptorNode: NodeId
    RegionDescriptorNode: NodeId
    PlatformEndianness: string
    Space: BAREWire.Platform.MemorySpace
    BufferSchema: BAREWire.Platform.BufferSchema
    RegionDescriptor: BAREWire.Descriptors.SharedBufferRegionDescriptor
    Placement: BAREWire.Platform.SharedBufferPlacement
    Obligations: NodeId list
    DeclarationFacts: Map<NodeId, BoundaryDeclarationFact>
    Participants: ParticipantEvidence
}

/// Settled representation of a mapped zero-copy region and typed StructDescriptor view use (Farscape #205).
type BoundarySharedBufferViewUse = {
    Site: NodeId
    PlacementDeclaration: NodeId
    RegionAcquisitionCall: NodeId
    RegionReleaseCall: NodeId option
    SyncCalls: NodeId list
    ForeignUseCalls: NodeId list
    ViewProjections: NodeId list
    WriteProjections: NodeId list
    AcquisitionOrder: int
    ReleaseOrder: int option
    SyncOrders: int list
    ForeignUseOrders: int list
    ProjectionOrders: int list
    WriteProjectionOrders: int list
    ElementType: TypeIdentity
    ElementSlot: SettledSlot
    Copies: int
    ExtentObligation: NodeId
    LayoutObligation: NodeId
    LifetimeObligation: NodeId
    ExclusivityObligation: NodeId
    SpaceExtentObligation: NodeId
    Participants: ParticipantEvidence
}

/// The current source account links existing claim citizens; it does not duplicate
/// their obligation records or grant solver, ABI or execution authority.
type ForeignResultUse = {
    Application: ForeignResultApplication
    Participants: ParticipantEvidence
    Claims: (ForeignResultProofRole * NodeId) list
}

/// The early derivation of the string borrow at a site, apart from the current row.
type BorrowHistory = { Site: NodeId; Early: EarlyDerivation }

/// The source boundary whose deferred computation is not entered.
[<RequireQualifiedAccess>]
type OrdinaryOmissionOrigin =
    | CallArgument of ordinal: int
    | BindingInitializer

/// One resident ordinary-demand relation, preserving its boundary's kind.
type OrdinaryOmission = { Site: NodeId; Origin: OrdinaryOmissionOrigin; Actual: NodeId }

/// The premise of a string literal whose storage was not materialized: the omission
/// relations whose omitted actual contains it. A pending premise states the omissions
/// read before the final demand rows.
[<RequireQualifiedAccess>]
type StoragePremise =
    | Pending of OrdinaryOmission list
    | Established of OrdinaryOmission list

/// The omissions read for a string literal before the final demand rows, apart from
/// its current premise.
type StoragePremiseHistory = { Literal: NodeId; Early: OrdinaryOmission list }

type BoundaryByteView = {
    Site: NodeId
    Source: NodeId
    ExtentSource: NodeId
    Representation: NumericRepresentation
    RepresentationDeclaration: NodeId
    StaticOrigins: Map<NodeId, bigint>
    /// The occurrences of the borrow, in order: the row's own occurrences, then one group
    /// for each demanded input and one for each omitted input with the site of every omission
    /// that is its reason, by call and ordinal, with the roles of a group in case order; an
    /// omitted actual is in the group of its omission's site, at its ordinal, and a callee's
    /// body is in the group of the callee. A node in two groups or two roles
    /// occurs in each.
    Participants: ParticipantEvidence
}

type BoundaryStringExtent = {
    Site: NodeId
    Source: NodeId
    ExtentSource: NodeId
    StaticOrigins: Map<NodeId, bigint>
    /// The occurrences of the extent, ordered and grouped as `BoundaryByteView.Participants`.
    Participants: ParticipantEvidence
}

type IntrinsicWriteImport = {
    Identity: NodeId
    Scope: NodeId
    Symbol: string
    Fd: BoundaryScalar
    Count: BoundaryScalar
    Result: BoundaryScalar
    ByteRepresentation: NumericRepresentation
    Core: NodeId
    ReturnContract: NodeId
    Endpoint: NodeId
    Surface: NodeId
    SyscallNumber: bigint
    Participants: Set<NodeId>
}

type IntrinsicWriteCall = {
    Site: NodeId
    Import: NodeId
    Callee: NodeId
    Fd: NodeId
    Buffer: NodeId
    Count: NodeId
    FdAdaptation: Meet option
    CountAdaptation: Meet option
    ResultAdaptation: Meet option
    Participants: Set<NodeId>
}

type IntrinsicWriteProof = {
    Site: NodeId
    Obligation: NodeId
    Ordinal: int
    Body: ObligationBody
    Participants: Set<NodeId>
}

/// Native result ordinal zero is converted indivisibly into the enclosing
/// call's logical Option result. No intermediate source pointer is introduced.
type BoundaryResourceAcquisition = {
    Declaration: NodeId
    Tag: SettledSlot
    NoneCase: int
    SomeCase: int
    Conversion: NodeId
    Cleanup: NodeId
}

/// The enclosing call owns the exact unary actual/formal vector. Cleanup is
/// the original acquisition's alias/exit obligation, not a new release promise.
type BoundaryResourceRelease = {
    Declaration: NodeId
    Acquisition: NodeId
    Cleanup: NodeId
}

[<RequireQualifiedAccess>]
type BoundaryResourceUse =
    | AcquireNullable of BoundaryResourceAcquisition
    | ReleaseOwned of BoundaryResourceRelease

[<RequireQualifiedAccess>]
type BoundaryResourceAccessKind = OptionTag | OptionPayload | ImmutableAlias

type BoundaryResourceSelection = {
    Decision: NodeId
    Scrutinee: NodeId
    Arm: int
    CaseOrdinal: int option
    Guard: (NodeId * bool) option
}

/// Per-read lineage, distinct from call incidence. Selection records actual
/// source guard polarity; it does not define true as the Some alternative.
type BoundaryResourceAccess = {
    Site: NodeId
    Source: NodeId
    Acquisition: NodeId
    Declaration: NodeId
    Kind: BoundaryResourceAccessKind
    Selection: BoundaryResourceSelection list
    Cleanup: NodeId
    Participants: Set<NodeId>
}

type BoundaryCall = {
    Site: NodeId
    Import: NodeId
    Callee: NodeId
    Entry: NodeId option
    Arguments: BoundaryOperand list
    ErasedUnitArguments: NodeId list
    Result: BoundaryScalar option
    ResultAdaptation: Meet option
    Resource: BoundaryResourceUse option
    Participants: Set<NodeId>
    SourceTypes: Map<NodeId, TypeIdentity>
}

/// Source identity exists before numeric admission; demand consumes this row.
type BoundaryDeclaration = { Binding: NodeId; Path: NodeId list; Implementation: NodeId; Formals: NodeId list; Body: NodeId }

/// Immutable observations sufficient for boundary membership, descriptor,
/// alias, scope, incidence, native type and range premises. Other source kinds
/// contribute their full structural/reference incidence, not an ABI guess.
type BoundarySourcePremise = {
    Shape: BoundaryDeclarationFact
    EmbeddedTypes: TypeIdentity list
    ConstructorFacts: (ConstructorIdentity * TypeLayout * int * int * NTUQualifiers option * Map<string, string list>) list
    Reachable: bool
    Range: ValueRange option
    ExternLibrary: string option
    ExternSymbol: string option
    HasExtern: bool
    /// The boundary owner only reads these closed scalar metadata forms.
    Metadata: Map<string, string list * bigint list * NodeId list * TypeIdentity option>
}

/// Scoped projection of original boundary/evaluation facts, independent of
/// resource proof bodies. It grants no new source or execution authority.
type BoundaryResourceEvidence = {
    Platform: NodeId
    Core: NodeId
    Premises: Map<NodeId, BoundarySourcePremise>
    Roots: (NodeId * NodeId * NodeId) list
    Relations: ResourceEvaluationRelation list
    Accesses: NodeId list
}

/// Only source-selection and numeric facts consulted by boundary rules. The
/// startup configuration is deliberately absent: it establishes no boundary.
type BoundaryPlatformPremise = {
    Id: string
    Description: string option
    Loading: string option
    LibraryPath: string option
    SourcePaths: Set<string>
    Architecture: string option
    OS: string option
    Endianness: string option
    RuntimeClaim: RuntimeModel option
    Substrate: SubstrateKind option
    Dimensions: Map<string, int>
    Representations: Map<string, NumericRepresentation>
    EndpointReturns: Map<string, ReturnBound>
    Spaces: BAREWire.Platform.MemorySpace list
    Buffers: BAREWire.Platform.BufferSchema list
    SharedBufferRegions: BAREWire.Descriptors.SharedBufferRegionDescriptor list
}

[<RequireQualifiedAccess>]
type EdgeClass =
    /// Containment: the source is structurally part of the target.
    /// These are the edges that materialise as SemanticNode.Children.
    | Structural
    /// A non-containment relation the reachability walk must still follow:
    /// VarRef -> its binding, a node's type -> its TypeDef, an intrinsic ->
    /// its implementation, a string literal -> the symbol it names.
    | Reference
    /// Provenance: groups the nodes minted by one enrichment firing.
    | Provenance
    /// An obligation's constraining structure -> the obligation node.
    | Obligation
    /// Suspension, iterator and continuation evidence settled by Baker.
    /// Roles distinguish ownership, enumerated cuts and resume/live identities;
    /// these are neither containment nor executable transfer edges.
    | Suspension
    /// Baker's local evaluation contracts. Composition, dominance and frame
    /// liveness require further saturation; this is not a flattened CFG.
    | Evaluation
    /// Source activation and sharing relations, independent of sequence-local
    /// control composition and of target scheduling or representation.
    | Demand
    /// Joint numeric premises and their recurrence dependency, distinct from
    /// the local interval annotation resulting from range saturation.
    | Range
    /// Baker's complete source declaration, call and proof relations.
    | Boundary
    /// Source-settled hardware/kernel declaration and complete spatial plan.
    | Spatial

module EdgeClass =
    let describe = function
        | EdgeClass.Structural -> "Structural"
        | EdgeClass.Reference -> "Reference"
        | EdgeClass.Provenance -> "Provenance"
        | EdgeClass.Obligation -> "Obligation"
        | EdgeClass.Suspension -> "Suspension"
        | EdgeClass.Evaluation -> "Evaluation"
        | EdgeClass.Demand -> "Demand"
        | EdgeClass.Range -> "Range"
        | EdgeClass.Boundary -> "Boundary"
        | EdgeClass.Spatial -> "Spatial"

[<RequireQualifiedAccess>]
type FiniteCellRelationKind =
    | Named of string
    | ContinuationCase of int
    | EnvironmentCapture of bool
    | SequenceCaptureInitializer of bool
    | EvaluationOperand of EvaluationAccess
    | EvaluationFlow of EvaluationPort * EvaluationPort * EvaluationTransfer
    | SuspensionCut of int
    | SuspensionResume of int
    | SuspensionResumeAction of int

type FiniteCellSourceRelation = {
    Class: EdgeClass
    Kind: FiniteCellRelationKind
    Ordinal: int
    Sources: NodeId list
    Target: NodeId
}

type ArrayBoundOperand = { Actual: NodeId; Binding: NodeId; Reference: NodeId }
type ArrayRangeGuard = {
    Requirement: NodeId; Predicate: NodeId; Frontier: NodeId; Continuation: NodeId
    Count: NodeId; Offset: NodeId option; Buffer: NodeId option; Length: NodeId option
    Zero: NodeId; NonnegativeCount: NodeId; NonnegativeOffset: NodeId option
    End: NodeId option; Within: NodeId option
}
type ArrayInitializationConstruction = {
    Buffer: NodeId; Index: NodeId; Initial: NodeId; Loop: NodeId; Guard: NodeId
    Current: NodeId; Write: NodeId; Step: NodeId; Advance: NodeId
}
type ArrayAllocationConstruction = {
    Site: NodeId; Owner: NodeId; Count: ArrayBoundOperand; Default: NodeId option
    Initialization: ArrayInitializationConstruction option
    Guard: ArrayRangeGuard; Participants: Set<NodeId>
}

/// These are source-declared topology/scheduling facts, not backend defaults.
type KernelTransport = {
    Declaration: NodeId
    Representation: NumericRepresentation
    Range: ValueRange
}

/// Source-declared external decoding domains, before ordinary range saturation.
type KernelIngress = {
    Site: NodeId; Scope: NodeId; Target: NodeId; Core: NodeId
    ComputeBinding: NodeId; Implementation: NodeId
    ComputePath: Set<NodeId>
    Uses: Map<NodeId, BoundaryDeclarationFact>
    Parameters: (string * NodeId) list; Result: NodeId
    Inputs: KernelTransport list; Output: KernelTransport
    Participants: Set<NodeId>
    Premises: Map<NodeId, BoundaryDeclarationFact>
    SourceFiles: Map<NodeId, string>
    Platform: BoundaryPlatformPremise option
}

[<RequireQualifiedAccess>]
type SourceRangeRelationKind =
    | Named of string
    | ContinuationCase of int
    | EnvironmentCapture of bool
    | SequenceCaptureInitializer of bool
    | SuspensionCut of int
    | SuspensionResume of int
    | SuspensionResumeAction of int
    | Composition of sourceLabel: int * remainingPulls: bigint
    | EvaluationOperand of EvaluationAccess
    | EvaluationFlow of EvaluationPort * EvaluationPort * EvaluationTransfer
    | EvaluationPending of EvaluationResidual
    | EagerDemand of EagerFrontier
    | LazyCapture of bool
    | StringExtent of BoundaryStringExtent
    | StringByteView of BoundaryByteView
    | StringByteStorage of bigint * bigint * string
    | StringByteRange of bigint * bigint
    | StringUtf8Constant of byte list
    | ArrayAllocationConstruction of ArrayAllocationConstruction
    | LoopInduction of bool * bool
    | LoopRangePending of LoopRangeResidual
    | OrdinaryBindingDemand of BindingDemandEvidence
    | OrdinaryBindingDemandPending of string * BindingDemandEvidence
    | OrdinaryBindingDemandHistory of BindingDemandEvidence
    | KernelIngress of KernelIngress
    | BoundaryDeclaration of BoundaryDeclaration

type SourceRangeRelation = {
    Class: EdgeClass
    Kind: SourceRangeRelationKind
    Ordinal: int
    Sources: NodeId list
    Target: NodeId
}

/// Native Baker handoff receipt. SequenceRuntime records it only after the
/// current source certificate and its generated machines have been checked.
/// Numeric renewal may compare this evidence; it cannot mint or refresh it.
type SequenceRangeAuthority = internal {
    Participants: Set<NodeId>
    Enumerators: Set<NodeId>
    Premises: Map<NodeId, BoundarySourcePremise>
    Relations: SourceRangeRelation list
    Obligations: (NodeId * ObligationInfo) list
}

/// RangeAnalysis owns both the shared enclosure and finite invocation contexts.
/// The empty invocation is source-root execution, not the shared summary.
[<RequireQualifiedAccess>]
type RangeContext =
    | Shared
    | Invocation of NodeId list

type RangeInvocationRow = {
    Context: RangeContext
    Caller: RangeContext
    Call: NodeId
    Target: NodeId
    Body: NodeId
    Arguments: (NodeId * NodeId) list
}

/// Producer-issued fixed-point facts and their joint source support. Numeric
/// settlement may validate and retain this receipt, never reconstruct it.
type RangeContextFacts = internal {
    ContextDepth: int
    Invocations: RangeInvocationRow list
    Values: Map<RangeContext * NodeId, ValueRange>
    Reads: Map<RangeContext * NodeId, Set<RangeContext * NodeId>>
    Premises: Map<NodeId, BoundarySourcePremise>
    SourceRelations: Result<SourceRangeRelation list, string>
    CaptureRelations: (EdgeClass * bool * int * NodeId list * NodeId) list
    Platform: BoundaryPlatformPremise option
    Roots: (NodeId * DeclRoot) list
}

type NumericDomain = {
    RequiresSequenceReview: bool
    SequenceRangeAuthority: SequenceRangeAuthority option
    RangeContextFacts: RangeContextFacts option
    ForeignResultUses: ForeignResultUse list
    RequiresFiniteCellReview: bool
    FiniteCellRelations: FiniteCellSourceRelation list option
    FiniteCellObligations: (NodeId * ObligationInfo) list
    RequiresCaptureReview: bool
    CaptureRelations: (EdgeClass * bool * int * NodeId list * NodeId) list
    Premises: Map<NodeId, BoundarySourcePremise>
    Platform: BoundaryPlatformPremise option
    Roots: (NodeId * DeclRoot) list
    Escaping: Map<NodeId, string>
    Layouts: Map<TypeIdentity, SettledLayout>
    Required: Set<NodeId>
    ResultSites: Set<NodeId>
    SourceTypes: Map<NodeId, TypeIdentity>
    Elements: Map<NodeId, SettledSlot>
    ElementTypes: Map<TypeIdentity, SettledSlot>
    DeclaredScalars: Map<NTUKind, SettledSlot>
    OccurrenceRepresentations: Map<NodeId, Result<ValueRepresentation, string>>
    TypeRepresentations: Map<TypeIdentity, Result<ValueRepresentation, string>>
    ElementRanges: Map<TypeIdentity, ValueRange>
    ByteRanges: (NodeId * NodeId list * bigint * bigint * string) list
    ByteReadRanges: (NodeId * NodeId list * bigint * bigint) list
    ByteViews: BoundaryByteView list
    StringExtents: BoundaryStringExtent list
    Values: ScalarCarrier list
    Operations: NumericOperationWitness list
    OperationRequired: Set<NodeId>
    OperationMeets: Map<NodeId, Meet list>
    OperationProofs: NumericOperationProof list
    IndexTransports: NumericIndexTransport list
    IndexRequired: Set<NodeId>
    Unresolved: Map<NodeId, string>
}

type MemoryExtentWitness = {
    Site: NodeId
    Source: NodeId
    Element: NumericRepresentation
    ElementDeclaration: NodeId
    Result: ScalarCarrier
    Extent: BoundaryStringExtent
    IndexUnsigned: bool
    Participants: Set<NodeId>
}

type RequirementWitness = {
    Site: NodeId
    Condition: NodeId
    Diagnostic: string
    Frontier: NodeId
    Continuation: NodeId
    PatternTest: NodeId option
    Participants: NodeId list
}

[<RequireQualifiedAccess>]
type ProgramStorageIdentity = Allocation of NodeId | BindingSlot of NodeId

type MemoryArrayExtentWitness = { Site: NodeId; Source: NodeId; Element: SettledSlot; Result: ScalarCarrier; Participants: Set<NodeId> }
type MemoryBoundsWitness = {
    Buffer: NodeId
    Index: NodeId
    IndexCarrier: ScalarCarrier
    ExtentCarrier: ScalarCarrier
    IndexUnsigned: bool
    Length: NodeId
    Lower: NodeId
    Upper: NodeId
    Requirement: RequirementWitness
    Participants: Set<NodeId>
}
type MemoryArrayAccessWitness = {
    Site: NodeId; Buffer: NodeId; Index: NodeId; Value: NodeId option
    Element: SettledSlot; Adaptation: Meet option; Bounds: MemoryBoundsWitness; Participants: Set<NodeId>
}
[<RequireQualifiedAccess>]
type MemoryResidence =
    | Stack of scope: NodeId * space: NodeId
    | Program of ProgramStorageIdentity
    | ImmutableProgram of space: NodeId
    /// The exact application's independently owned instance. The matching
    /// checked-result lifetime supplies policy, capacity and retirement.
    | Heap of application: NodeId * space: NodeId

type MemoryArrayLiteralWitness = {
    Site: NodeId; Elements: (NodeId * Meet option) list; Element: SettledSlot
    Length: int; Residence: MemoryResidence; Initializers: NativeLiteral list option
    Alignment: int; ElementBytes: int; Participants: Set<NodeId>
}
type MemoryArrayAllocationWitness = {
    Site: NodeId; Count: NodeId; CountCarrier: ScalarCarrier; IndexUnsigned: bool
    Element: SettledSlot; ElementBytes: int; Alignment: int; Residence: MemoryResidence
    MinimumCount: bigint; MaximumCount: bigint; Requirement: RequirementWitness
    Construction: ArrayAllocationConstruction; Participants: Set<NodeId>
}
type ArrayCopyConstruction = {
    Site: NodeId; Source: ArrayBoundOperand; SourceOffset: ArrayBoundOperand
    Destination: NodeId; DestinationOffset: ArrayBoundOperand; Count: ArrayBoundOperand
    Allocation: NodeId option; Index: NodeId option; IndexInitial: NodeId option
    Loop: NodeId option; Guard: NodeId option; Current: NodeId option
    SourceIndex: NodeId option; DestinationIndex: NodeId option
    Read: NodeId option; Write: NodeId option; Step: NodeId option; Advance: NodeId option
    Requirements: ArrayRangeGuard list; Participants: Set<NodeId>
}
type MemoryArrayCopyWitness = {
    Site: NodeId; Source: NodeId; SourceOffset: NodeId; Destination: NodeId; DestinationOffset: NodeId
    Count: NodeId; CountCarrier: ScalarCarrier; CountOperand: ArrayBoundOperand; Allocation: NodeId option; Loop: NodeId option
    Read: MemoryArrayAccessWitness option; Write: MemoryArrayAccessWitness option
    Requirements: RequirementWitness list; Participants: Set<NodeId>
}
[<RequireQualifiedAccess>]
type MemoryPlace =
    | MutableCell of binding: NodeId
    | ExistingReference of source: NodeId
    | ArrayElement of buffer: NodeId * index: NodeId * bounds: MemoryBoundsWitness
    | RecordField of receiver: NodeId * receiverBytes: int * field: SettledField
type MemoryAddressWitness = { Site: NodeId; Place: MemoryPlace; Element: SettledSlot option; ElementBytes: int option; PointerBits: int; Participants: Set<NodeId> }

[<RequireQualifiedAccess>]
type MemoryStringViewDirection = FromBytes | ToBytes
/// Source-authored return and retirement incidence for one checked-text call.
/// Capacity is a logical live-byte budget, not allocator availability or a
/// bound on physical alignment padding. Runtime allocation remains trusted.
type MemoryCheckedResultLifetime = {
    Application: NodeId
    Callee: NodeId
    Declaration: NodeId
    Implementation: NodeId
    Argument: NodeId
    Formal: NodeId
    Body: NodeId
    Caller: NodeId
    Actual: NodeId
    Elimination: NodeId
    SomeUse: NodeId
    NoneUse: NodeId
    SomeBackingRetirement: NodeId
    SomeCarrierRetirement: NodeId
    NoneCarrierRetirement: NodeId
    Uses: NodeId list
    Policy: ProjectMemoryPolicy
    Platform: NodeId
    Space: NodeId
    MaximumLiveBytes: int64
    Capacity: NodeId
}

/// Baker's exact snapshot, validator and native value-option outcome incidence.
/// UTF-8 validity supplies no element bounds or allocation permission.
type CheckedStringConstruction = {
    /// Exact emitted copy-input occurrence; original actual remains in the snapshot provenance row.
    Owner: NodeId; Input: NodeId; Snapshot: NodeId; Length: NodeId
    Validation: NodeId; Decision: NodeId; Text: NodeId
    Success: NodeId; Failure: NodeId; Retirement: NodeId
    Validator: string
    Returned: MemoryCheckedResultLifetime option
}

/// Affirmative nonallocation at the existing Array.sub value producer.
/// Snapshot and Owner retain their distinct source-construction roles.
type MemoryEmptySnapshotWitness = {
    Site: NodeId
    Snapshot: NodeId
    Owner: NodeId
    Count: NodeId
    SourceType: TypeIdentity
    Declaration: NodeId
}

[<RequireQualifiedAccess>]
type MemoryCheckedSnapshotStorage =
    | Allocated of MemoryArrayAllocationWitness
    | Empty of MemoryEmptySnapshotWitness

type MemoryUtf8ValidationWitness = {
    Site: NodeId
    Construction: CheckedStringConstruction
    Copy: MemoryArrayCopyWitness
    Storage: MemoryCheckedSnapshotStorage
    SourceCarrier: ValueRepresentation
}

/// Discards an unsuccessful private snapshot under its authored residence.
/// A stack residence does not authorize a heap free.
type MemorySnapshotRetirementWitness = {
    Site: NodeId
    Construction: CheckedStringConstruction
    Storage: MemoryCheckedSnapshotStorage
}

[<RequireQualifiedAccess>]
type MemoryCheckedRetirementTarget = Backing | Carrier | EmptyBacking

/// Value names the caller's actual payload or returned carrier, never a callee
/// allocation SSA. Baker owns the cleanup occurrence and its order.
type MemoryCheckedResultRetirementWitness = {
    Site: NodeId
    Value: NodeId
    Target: MemoryCheckedRetirementTarget
    Construction: CheckedStringConstruction
}

/// One exact constructed instance with source-authorized local stack storage.
/// SourceType references the existing settled layout; Uses closes its activation.
type MemoryConstructedValueWitness = {
    Site: NodeId
    Owner: NodeId
    SourceType: TypeIdentity
    Residence: MemoryResidence
    Uses: Set<NodeId>
    Construction: CheckedStringConstruction
    Platform: NodeId
    Layout: NodeId
    Capacity: NodeId
}

type MemoryStringViewWitness = {
    Site: NodeId
    Source: NodeId
    Owner: NodeId
    Snapshot: NodeId
    Direction: MemoryStringViewDirection
    Checked: CheckedStringConstruction option
    SourceCarrier: ValueRepresentation
    ResultCarrier: ValueRepresentation
    Element: SettledSlot
    Representation: NumericRepresentation
    Declaration: NodeId
    Extent: ScalarCarrier
    Participants: Set<NodeId>
}

type MemoryLocalScalarWitness = {
    Site: NodeId
    Initializer: NodeId
    Element: SettledSlot
    Bytes: int
    Alignment: int
    Residence: MemoryResidence
    Reads: Set<NodeId>
    Writes: (NodeId * NodeId) list
    Platform: NodeId
    Layout: NodeId
    Capacity: NodeId
}

[<RequireQualifiedAccess>]
type MemoryRegionKind = Create | Allocate | Release | CopyOut | CopyTo | RetireCopy

type MemoryRegionRuntime = {
    Declaration: NodeId
    Acquire: NodeId
    Release: NodeId
    Contract: BAREWire.Descriptors.RegionMemoryDescriptor
    Participants: Participant list
}

/// Complete source-selected geometry of one region memory occurrence.
/// Offset is a reservation in the owning region, never emitter allocator state.
type MemoryRegionWitness = {
    Site: NodeId; Region: NodeId; Kind: MemoryRegionKind
    Operand: NodeId option; Source: NodeId option; Count: NodeId option
    Element: SettledSlot; ElementBytes: int; Length: int; Offset: int64
    Capacity: int64; Alignment: int; Space: NodeId
    Runtime: MemoryRegionRuntime option
    CopyOwner: NodeId option
    Declarations: Map<NodeId,BoundaryDeclarationFact>
    Obligations: NodeId list; Participants: Participant list
}

/// Exact descriptor-only conversion; storage and element values are unchanged.
type MemoryReadOnlyArrayViewWitness = {
    Site: NodeId; Source: NodeId
    SourceCarrier: ValueRepresentation; ResultCarrier: ValueRepresentation
    Participants: Participant list
}

[<RequireQualifiedAccess>]
type MemoryWitnessOperation =
    | Region of MemoryRegionWitness
    | LocalScalar of MemoryLocalScalarWitness
    | BufferExtent of MemoryExtentWitness
    | ArrayExtent of MemoryArrayExtentWitness
    | ArrayAccess of MemoryArrayAccessWitness
    | ArrayLiteral of MemoryArrayLiteralWitness
    | ArrayAllocation of MemoryArrayAllocationWitness
    | Address of MemoryAddressWitness
    | StringView of MemoryStringViewWitness
    | Utf8Validation of MemoryUtf8ValidationWitness
    | SnapshotRetirement of MemorySnapshotRetirementWitness
    | ConstructedValue of MemoryConstructedValueWitness
    | CheckedResultRetirement of MemoryCheckedResultRetirementWitness
    | EmptySnapshot of MemoryEmptySnapshotWitness
    | ReadOnlyArrayView of MemoryReadOnlyArrayViewWitness

type MemoryProof = {
    Site: NodeId; Obligation: NodeId; Body: ObligationBody
    Participants: Set<NodeId>; Proven: bool
}

[<RequireQualifiedAccess>]
type MemoryStringPremise =
    | Snapshot
    | Checked of CheckedStringConstruction
    | ToBytesSnapshot
    | Copy
    | Storage of lower: bigint * upper: bigint * representation: string
    | Read
    | ReadRange of lower: bigint * upper: bigint
    | Ascii
    | Utf8Constant of byte list
    | ByteView of BoundaryByteView
    | Extent of BoundaryStringExtent

type MemoryStringRelation = {
    Class: EdgeClass
    Premise: MemoryStringPremise
    Ordinal: int
    Sources: NodeId list
    Target: NodeId
}

type MemoryDomain = {
    Premises: Map<NodeId, BoundarySourcePremise>
    Platform: BoundaryPlatformPremise option
    Meets: Map<NodeId, Meet list>
    Guards: (NodeId * NodeId list) list
    Requirements: (int * NodeId * NodeId list) list
    StringRelations: MemoryStringRelation list
    AllocationConstructions: ArrayAllocationConstruction list
    CopyConstructions: ArrayCopyConstruction list
    ArrayCopies: MemoryArrayCopyWitness list
    Proofs: MemoryProof list
    Required: Set<NodeId>
    Operations: (NodeId * MemoryWitnessOperation) list
    Unresolved: Map<NodeId, string>
}

type PinConstraint = { PortName: string; PackagePin: string; IOStandard: string; Direction: string }
type ClockConstraint = { PortName: string; PackagePin: string; IOStandard: string; FrequencyHz: int64 }
type ResetConstraint = { PortName: string; IsExternal: bool; PackagePin: string; IOStandard: string; ActiveHigh: bool }

/// Immutable declared pins shared by source spatial settlement and target realization.
type PinMapping = {
    Pins: PinConstraint list
    Clock: ClockConstraint
    Reset: ResetConstraint option
    DevicePart: string
    FieldPinAttrs: Map<string, string list>
}

type SpatialProof = {
    Site: NodeId; Obligation: NodeId; Body: ObligationBody
    Participants: Set<NodeId>; Proven: bool
}

type HardwarePortWitness = { Name: string; Path: string list; Representation: ValueRepresentation; Declaration: NodeId }

type HardwareStateFieldWitness = {
    Name: string; Literal: NodeId; Reset: bigint; Slot: SettledSlot
    Range: ValueRange; Capacity: ValueRange
}

type HardwareModuleWitness = {
    Site: NodeId; Scope: NodeId; Name: string
    StepBinding: NodeId; Implementation: NodeId
    Parameters: (string * NodeId) list; Result: NodeId
    StateRepresentation: ValueRepresentation
    InputRepresentation: ValueRepresentation option
    ResultRepresentation: ValueRepresentation
    InputPorts: HardwarePortWitness list; OutputPorts: HardwarePortWitness list
    ResetFields: HardwareStateFieldWitness list
    ClockReference: NodeId; ClockDeclaration: NodeId; ResetDeclaration: NodeId
    ClockPath: Set<NodeId>; Pins: PinMapping
    MetadataOnly: Set<NodeId>; Participants: Set<NodeId>; Obligations: NodeId list
}

/// A complete ordered scalar computation, including actual argument identity.
/// Operations retain the numeric owner's exact construction and adaptations.
[<RequireQualifiedAccess>]
type KernelScalarLiteral = Integer of bigint | Boolean of bool | Character of char

[<RequireQualifiedAccess>]
type KernelScalarStep =
    | Parameter of site: NodeId * ordinal: int * carrier: ScalarCarrier
    | Literal of site: NodeId * value: KernelScalarLiteral * carrier: ScalarCarrier
    | Alias of site: NodeId * source: NodeId * carrier: ScalarCarrier * adaptation: Meet option
    | Operation of NumericOperationWitness

type KernelTargetPlan = {
    Declaration: NodeId; Device: string; Columns: int
    ShimRow: int; ComputeRow: int; FifoDepth: int; Iterations: bigint
    Participants: Set<NodeId>
}

type KernelTileSlice = { Column: int; ShimRow: int; ComputeRow: int; Offset: int; Elements: int }

type KernelModuleWitness = {
    Site: NodeId; Scope: NodeId; Name: string
    ComputeBinding: NodeId; Implementation: NodeId
    Parameters: (string * NodeId) list; Result: NodeId
    Steps: KernelScalarStep list
    Ingress: KernelIngress
    ElementsSite: NodeId; GrainSite: NodeId; Elements: int; Grain: int
    Target: KernelTargetPlan; Tiles: KernelTileSlice list
    MetadataOnly: Set<NodeId>; Participants: Set<NodeId>; Obligations: NodeId list
}

[<RequireQualifiedAccess>]
type SpatialModuleWitness = Hardware of HardwareModuleWitness | Kernel of KernelModuleWitness

type SpatialModuleDomain = {
    Premises: Map<NodeId, BoundarySourcePremise>
    SourceFiles: Map<NodeId, string>
    Platform: BoundaryPlatformPremise option
    Meets: Map<NodeId, Meet list>
    Representations: Map<NodeId, Result<ValueRepresentation, string>>
    Carriers: Map<NodeId, ScalarCarrier>
    NumericOperations: Map<NodeId, NumericOperationWitness>
    FieldRanges: Map<NominalTypeIdentity, Map<string, ValueRange>>
    Pins: PinMapping option
    Required: Set<NodeId>
    Hardware: HardwareModuleWitness list
    Kernels: KernelModuleWitness list
    Proofs: SpatialProof list
    Unresolved: Map<NodeId, string>
}

/// Exact relation observations used by the bounded lazy/captured string-origin owner.
/// Named roles are nullary cases only; payload-bearing observations stay typed.
[<RequireQualifiedAccess>]
type StringOriginRelationKind =
    | Named of string
    | ContinuationCase of int
    | EnvironmentCapture of bool
    | SequenceCaptureInitializer of bool
    | LazyCapture of bool
    | EagerDemand of EagerFrontier
    | BoundaryImplementation of NodeId

type StringOriginRelation = {
    Recorded: bool
    Class: EdgeClass
    Flavor: StringOriginRelationKind
    Ordinal: int
    Sources: NodeId list
    Target: NodeId
}

type BoundaryDomain = {
    ResourceEvidence: BoundaryResourceEvidence option
    Premises: Map<NodeId, BoundarySourcePremise>
    Platform: BoundaryPlatformPremise option
    Meets: Map<NodeId, Meet list>
    Declarations: BoundaryDeclaration list
    ResultHypotheses: ForeignResultHypothesis list
    WritableBufferDeclarations: NodeId list
    WritableBufferUses: (NodeId * int) list
    ReadOnlyBufferDeclarations: NodeId list
    ReadOnlyBufferUses: (NodeId * int) list
    BorrowedResultViewDeclarations: NodeId list
    BorrowedResultViewUses: NodeId list
    BufferAbsences: NodeId list
    CountedEntryArrays: NodeId list
    SharedBufferPlacements: BoundarySharedBufferPlacementDeclaration list
    SharedBufferViewUses: BoundarySharedBufferViewUse list
    ResourceDeclarations: NodeId list
    ResourceAccesses: NodeId list
    ResourceEvaluationRoots: (NodeId * NodeId * NodeId) list
    ResourceEvaluationRelations: ResourceEvaluationRelation list
    Imports: NodeId list
    Loading: BoundaryLoading option
    Entries: NodeId list
    Calls: NodeId list
    CallbackInvocations: NodeId list
    CallbackAbsences: NodeId list
    ClosedEntries: NodeId list
    ByteViews: BoundaryByteView list
    StringExtents: BoundaryStringExtent list
    /// Present only when Baker consumed a validated lazy or captured string origin.
    /// None grants no such origin authority; Some retains exact relation membership.
    StringOriginRelations: StringOriginRelation list option
    StringOriginRoots: (NodeId * DeclRoot) list option
    StringComparisons: (NodeId * bool * NodeId list) list
    StringLengthComparisons: (NodeId * bool * NodeId list) list
    StringComparisonReads: MemoryArrayAccessWitness list
    StringBorrowSnapshots: MemoryStringViewWitness list
    StringBorrowCopies: MemoryArrayCopyWitness list
    StringBorrowAllocations: MemoryArrayAllocationWitness list
    IntrinsicDeclarations: (NodeId * IntrinsicWriteImport) list
    IntrinsicImports: IntrinsicWriteImport list
    IntrinsicCalls: IntrinsicWriteCall list
    IntrinsicProofs: IntrinsicWriteProof list
    /// Exact immutable pool facts consulted by the borrow proof, including
    /// bytes and declaration authority. Publication may not substitute a pool.
    StringStorage: (string * byte list * int * int * int * string * int64 * int * int * NodeId * (NodeId list * string * int * int * int) list) option
    DeclarationLeaves: Set<NodeId>
    DeclarationOnly: Set<NodeId>
    Links: Set<string>
    Failures: (NodeId * Set<NodeId> * string) list
}

type BoundaryCoverage = {
    Site: NodeId
    Operand: NodeId
    Ordinal: int
    Input: ValueRange
    Destination: ValueRange
    Obligation: NodeId
}

[<RequireQualifiedAccess>]
type BoundaryProofOutcome = Proven | Refuted

/// The role the source plays relative to the target -- the edge label.
/// Generalises Traversal.RegionKind, which named the same thing but was
/// handed to a callback and discarded instead of being stored.
[<RequireQualifiedAccess>]
type EdgeRole =
    | NumericDomain of NumericDomain
    | NumericCarrier of ScalarCarrier
    | NumericProof of BoundaryProofOutcome
    | NumericOperation of NumericOperationWitness
    | NumericOperationProof of NumericOperationProof
    | NumericIndexTransport of NumericIndexTransport
    | MemoryDomain of MemoryDomain
    | MemoryOperation of MemoryWitnessOperation
    | MemoryArrayCopy of MemoryArrayCopyWitness
    | ArrayAllocationConstruction of ArrayAllocationConstruction
    | ArrayCopyConstruction of ArrayCopyConstruction
    | MemoryProof of MemoryProof
    | MemoryAccessGuard
    | SpatialModuleDomain of SpatialModuleDomain
    | HardwareModule of HardwareModuleWitness
    | KernelModule of KernelModuleWitness
    | KernelIngress of KernelIngress
    | SpatialProof of SpatialProof
    | BoundaryDeclaration of BoundaryDeclaration
    | BoundaryDomain of BoundaryDomain
    | BoundaryResourceDeclaration of BoundaryResourceDeclaration
    | BoundaryWritableBufferDeclaration of BoundaryWritableBufferDeclaration
    | BoundaryWritableBufferUse of BoundaryWritableBufferUse
    | BoundaryReadOnlyBufferDeclaration of BoundaryReadOnlyBufferDeclaration
    | BoundaryReadOnlyBufferUse of BoundaryReadOnlyBufferUse
    | BoundaryBorrowedResultViewDeclaration of BoundaryBorrowedResultViewDeclaration
    | BoundaryBorrowedResultViewUse of BoundaryBorrowedResultViewUse
    | BoundaryBufferAbsence of BoundaryBufferAbsence
    | BoundaryCountedEntryArray of BoundaryCountedEntryArray
    | BoundaryResourceAccess of BoundaryResourceAccess
    | BoundaryImport of BoundaryImport
    | BoundaryCall of BoundaryCall
    | BoundaryOperand of BoundaryOperand
    | BoundaryAdaptation of Meet
    | BoundaryCoverage of BoundaryCoverage
    | BoundaryProof of BoundaryProofOutcome
    | StringByteView of BoundaryByteView
    | StringExtent of BoundaryStringExtent
    /// [nodes of the early derivation] -> the borrow site. What was derived for the
    /// borrow before the final demand rows; not a current premise.
    | StringBorrowHistory of BorrowHistory
    /// [site and actual of each early omission] -> the literal. The omissions read for
    /// the literal's storage before the final demand rows; not a current premise.
    | LiteralStorageHistory of StoragePremiseHistory
    | StringComparisonConstruction of negated: bool
    | StringLengthComparison of negated: bool
    | IntrinsicWriteAbi of IntrinsicWriteImport
    | IntrinsicWriteImport of IntrinsicWriteImport
    | IntrinsicWriteCall of IntrinsicWriteCall
    | IntrinsicWriteOperand of NodeId
    | IntrinsicWriteProof of IntrinsicWriteProof
    /// [marker; operand; transparent wrapper path; first-boundary alternatives
    /// and their real formals; callee for Actual] -> the activated frontier.
    /// Ordinal identifies the component/actual in that current owning node.
    | EagerDemand of EagerFrontier
    /// A malformed local marker/wrapper retains its owning unresolved premise.
    | EagerDemandPending
    /// [conversion; input; allocation; complete alias/write/value premises]
    /// -> exact array occurrence. Byte units, not UTF-8 sequence validity.
    | StringByteStorage of lower: bigint * upper: bigint * representation: string
    /// [allocation; array occurrence; complete write/value premises] -> element read.
    | StringByteRead
    /// The exact read enclosure derived from complete encoding storage premises.
    | StringByteRange of lower: bigint * upper: bigint
    /// [original input; fresh copy] -> conversion; copy preserves string immutability.
    | StringByteSnapshot
    /// Exact private-copy/validator/native-outcome/retirement incidence.
    | StringCheckedConstruction of CheckedStringConstruction
    /// [immutable string; internal byte view; fresh copy] -> public array conversion.
    | StringToBytesSnapshot
    /// Complete storage range establishes ASCII text.
    | StringAscii
    /// The exact immutable byte sequence passed strict UTF-8 decoding.
    | StringUtf8Constant of bytes: byte list
    /// [owner; guard; induction cell; initial value; limit; step; update; store]
    /// -> loop. Direction and strictness describe the actual comparison.
    | LoopInduction of ascending: bool * inclusive: bool
    /// [loop; induction cell; accumulator initial; store; update; delta]
    /// -> accumulator cell. Both cell and exact update acquire its enclosure.
    | LoopAccumulation
    /// Target: exact current read. Sources begin with producer owner,
    /// generator, input, enumerator, acquisition, guard and consuming loop,
    /// followed by direct support/navigation identities. Full current source
    /// revalidation remains required; this is not a scoped proof-cache key.
    | SequencePullBound
    /// Range-class correspondence for one finite product-model state. Ordinal
    /// is the model label; sourceLabel names an actual outer control occurrence.
    /// Sources are outer producer, inner producer, fresh enumerator, acquisition,
    /// guard, loop and actual control-step origin; target is the consumer current.
    /// The remaining budget belongs to that enumerator. Complete source control
    /// and iterator-census revalidation remain required for the certificate.
    | SequencePullComposition of sourceLabel: int * remainingPulls: bigint
    /// Target: accumulator cell. Sources begin with ordinary lambda, loop,
    /// seed, store, update, delta and current read, then direct support identities.
    /// Complete write/effect authority comes from current source revalidation.
    | SequenceAccumulation
    /// [owner; loop] -> cell whose recurrence remains outside admission.
    | LoopRangePending of LoopRangeResidual
    // structural
    | Callee
    | Argument
    | Parameter
    | Body
    | Scrutinee
    | CaseBinding
    | CaseGuard
    | CaseBody
    | Guard
    | ThenBranch
    | ElseBranch
    | LoopStart
    | LoopFinish
    | Collection
    | Handler
    | Cleanup
    | Element
    | FieldValue
    | CopyFrom
    | Payload
    | ArenaHint
    | AssignTarget
    | AssignValue
    | Subject
    | Index
    | Member
    | Operand
    | InterpolationPart
    /// A child attached by the builder rather than derived from the kind
    /// payload -- a Binding's value, an Intrinsic's arguments.
    | Attached
    // reference
    | Definition
    | TypeDefinition
    | IntrinsicImplementation
    | Symbol
    // provenance
    | EnrichedWith
    /// Ordered startup, its preserved source entry, and the actual execution spine.
    | ProgramInitialization
    /// Source entry and its declaration constrain an unsettled initializer.
    | ProgramInitializationPending of reason: string
    /// [module; source binding; initializer; startup lambda] -> ordered spine.
    | ProgramInitializer
    /// Startup, source entry and exact owned-unit or demanded-value premises
    /// activate this module's implementation unit before the source call.
    | ProgramUnitActivation
    /// [startup binding; source binding; source lambda; startup lambda] -> call.
    | ProgramEntryCall
    /// [startup lambda; spine; initializer] -> runtime value binding.
    | ProgramValueIntent
    /// Runtime value intent joined with the exact writable program designation.
    | ProgramValue
    /// [covering activation; caller activation; callee occurrence; implementation] -> call.
    | ProgramActivationCall
    /// A covering activation and complete finite callable uses cover the implementation.
    | ProgramActivationCoverage
    /// [allocation; covering activation; actual argument; formal; callee lambda]
    /// -> exact complete call. Full formal use remains inside the covering region.
    | SequenceInputBorrow
    /// [allocation; covering activation; callee; every complete target's
    /// implementation, formals, actuals and body] -> invocation. This proves
    /// bounded callee consumption, not a physical calling convention.
    | CallableInvocationBorrow
    /// An elaborated expression's distinct mutually exclusive branch occurrence.
    /// Sources retain the original expression and its original branch body.
    | BranchOccurrence
    /// Direct capture origin: ordered sources [lambda; captured declaration]
    /// produce the hidden formal target. The declaration may itself be a
    /// hidden formal; source tooling follows this specific relation by identity.
    | CaptureOrigin
    /// Exact environment formation inputs; the flag retains shared-cell mode.
    /// [owner; source declaration; initializer] -> environment creation.
    | EnvironmentCapture of isMutable: bool
    | EnvironmentInitializer
    | EnvironmentFormal
    /// [thunk; body; environment; formal; computed; cache; false] -> formation.
    /// This proves source structure, not residence or concurrent force safety.
    | LazyInstance
    /// [formation; captured declaration; actual initializer] -> environment.
    | LazyCapture of isMutable: bool
    /// Exact force participants, validated against the real conditional and
    /// invocation/store/publication sequence before any cached read is admitted.
    | LazyMemoization
    /// [factory; lazy formation; destination formal] -> environment constructor.
    | LazyResultDestination
    /// [factory; constructor; formal; allocation; actual destination] -> call.
    | LazyResultCall
    /// Actual allocation, covering activation, complete uses and retained inputs
    /// jointly cover one lazy instance's storage. Layout remains a separate proof.
    | LazyResidence
    /// Joint source instance, exact slot placement and complete storage uses.
    /// The thunk remains a function value; it is not an environment field.
    | LazyLayout
    /// Complete-use covering activation and retained source cells.
    | EnvironmentResidence
    /// Required reservation at its Baker firing, including rejected proposals.
    /// Target is the obligation; Sources are the participant occurrences in order.
    | EnvironmentReservation of participants: Participant list
    /// Current startup/read-order premises. Target is the required obligation.
    | ProgramInitializationOrder of participants: Participant list
    /// The scope present when the requirement was born, separate from current premises.
    | ProgramInitializationOrderHistory of participants: Participant list
    /// Required caller destination: [factory implementation; closure owner;
    /// destination formal] -> exact EnvironmentCreate constructor.
    | EnvironmentResultDestination
    /// Exact prepared invocation: [factory implementation; constructor;
    /// destination formal; allocation; actual destination] -> call.
    | EnvironmentResultCall
    /// Exact source closure, implementation and formal supplying a child constructor.
    | SequenceCaptureFormation
    /// Original child slot and its eager value/cell initializer; never a new slot identity.
    | SequenceCaptureInitializer of isMutable: bool
    /// Joint environment coverage, actual call and caller-owned child destination.
    | SequenceEnvironmentBorrow
    /// A pending retained-view requirement, never a residence proof. Ordered
    /// [slot; initializer; factory lambda; formal; call; actual;
    /// destination actual; allocation] target the returned sequence constructor.
    /// The call's actual is an eager snapshot at the formal's exact position.
    | SequenceResultCapture
    /// Ordered sources [sequence owner; its generator] constrain the target
    /// Yield/YieldBang site. Ordinal is zero, not a resumption state number.
    | Delimiter
    /// Ordered sources [delegation expression; supplied sequence operand]
    /// produce the target owner-local yield after Baker expands yield!.
    | DelegationOrigin
    /// [immutable enumerator binding; successful pull guard; iteration loop]
    /// admits the target current read at that loop's first body action.
    | IteratorCurrentAdmitted
    /// [enumerator binding; successful pull guard; iteration loop] retains the
    /// current-admission dependency of the target current call's element facts.
    | SequenceElementAdmission
    /// [iterator operand; sequence owner] contributes a finite known origin.
    | SequenceElementOwner
    /// [sequence owner; exact yielded payload] contributes to the target
    /// admitted current call's range fixed point, through its delimiter.
    | SequenceElementPayload
    /// [iterator operand; unknown origin site] prevents finite narrowing.
    | SequenceElementUnknown
    /// [iterator operand; source sequence owner; generator; deferred body]
    /// supplies one possible body's source-cell writes to the target pull.
    | SequencePullBody
    /// [sequence operand; source owner; generator] establishes fresh iterator
    /// formation without invoking that deferred body at the target acquisition.
    | SequenceInitialize
    /// Exact family members, generator/formal/field identities and layout
    /// obligations establish one shared invocation/current-access convention.
    | SequenceFamilyLayout
    /// Source payloads and their owner current identities constrain the common
    /// current representation; this does not admit a current read.
    | SequenceFamilyCurrent
    /// Exact source template and fresh acquisition preserve capture identities
    /// and the uninitialized status of current/internal representation bytes.
    | SequenceTemplateCopy
    /// [operand; unresolved origin site] prevents a closed effect summary for
    /// the target iterator operation, even alongside other known origins.
    | SequenceEffectUnknown
    /// [owner; generator; payload] enumerates the target source cut's state.
    | SuspensionCut of int
    /// [owner; generator; source cut] retains an exact live-across value.
    | SuspensionLiveAcross
    /// [owner; generator; source cut] selects the generated resume entry;
    /// state zero has only owner/generator because it precedes every cut.
    | SuspensionResume of int
    /// [owner; generator; generated entry; source cut when positive] selects
    /// the actual first dispatch action after pass-through control is skipped.
    | SuspensionResumeAction of int
    /// [owner; generator; state slot] selects the completed-entry body.
    | SuspensionCompleted
    /// [owner; operand] constrains a container's indexed operand demand.
    | EvaluationOperand of EvaluationAccess
    /// Port transfer within the target container. Sources retain the owner
    /// and the operands named by the two ports; identities never hide in beta.
    | EvaluationFlow of EvaluationPort * EvaluationPort * EvaluationTransfer
    /// [owner; captured declaration] constrains deferred value formation.
    | EvaluationCapture
    /// [owner; generator] selects that generator's own body as a local root.
    | EvaluationRoot
    /// [owner; resident related sites] constrains an unsettled local contract.
    | EvaluationPending of EvaluationResidual
    | ContinuationCase of int
    /// Ordered match requirement frontier. Ordinal 0 retains the exact boolean
    /// pattern test and selected decision; ordinal 1 retains a terminal boolean
    /// condition (a source guard or a typed literal equality).
    | MatchRequirement
    | ContinuationDefault
    | FrameSlot
    /// Exact source-value identity retained by continuation realization.
    | ContinuationValue
    /// [owner; generator; actual storage root; source slot; writer; value; ...]
    /// authorizes a generated FrameRead, including its complete slot writer set.
    /// The root is the generator formal or its exact activation-local storage;
    /// immutable captures have no writers. Current storage uses and each actual
    /// writer's value correspondence must validate before retaining identity.
    | ContinuationSlotAccess
    | ContinuationRegion
    | ContinuationBorrow
    /// Source value, destination, discriminant and selected case initialization.
    | AggregateCopy
    /// Successful current read, owned snapshot and its finite activation uses.
    | AggregateSnapshot
    /// [source allocation; covering activation; captured declaration;
    /// capturing generator] proves the target sequence template's complete
    /// bounded use is covered by its captured source allocation's residence.
    | SequenceTemplateBorrow
    /// [allocation; covering entry; program binding; exact read; generator;
    /// use occurrence; complete startup/order/declaration support] proves the
    /// target constructor's bounded program read. Ordinal is the source
    /// initializer ordinal; the current target initializer must follow it.
    | SequenceProgramBorrow
    /// [allocation; covering activation; owner; generator; storage root;
    /// retained slot; writer; complete current access support] proves the
    /// target FrameRead's bounded use after validating every writer/read and
    /// excluding escaped or metadata-captured storage. A persistent formal
    /// slot additionally retains its live-across/cut and current acquisition
    /// correspondence to an exact iterator region owned by that frame.
    | SequenceSlotBorrow
    // declared platform (BAREWire docs/11: cross-applied with the code it governs)
    /// A declared memory space or buffer schema constrains the value that
    /// resides in it: source = the declaration node, target = the value.
    | Resides
    /// The structure an obligation constrains -> the obligation node.
    | Constrains
    /// [source declaration; promoted code binding] retains the original
    /// definition of one rewritten callable reference occurrence.
    | CallableReferenceOrigin
    /// [owning captured value; original declaration] -> the same source VarRef
    /// occurrence rewritten to environment access. Generated initializer/cache
    /// accesses do not carry this source-navigation relation.
    | CaptureReferenceOrigin
    /// Complete finite recurrence participants: owner, loop/guard/induction,
    /// seeds, actual ordered stores/RHS values, and demand/ordering authorities.
    /// The target is one actual cell or intermediate covered by the same proof.
    | LoopLinearRecurrence
    /// [original callable; physical implementation; environment extraction;
    /// ordered original arguments] -> the exact rewritten source invocation.
    | EnvironmentInvocation
    /// Actual sequence template allocation, owner/generator/formal and one
    /// program initializer with exact family/layout and writable-space inputs.
    /// This grants template residence, never acquisition or current validity.
    | SequenceProgramStorage
    /// Historical specialization: frozen [source declaration; source node;
    /// original clone declaration; original clone node; requesting occurrences]
    /// -> current replacement. Only the target follows subsequent fold-in.
    /// Snapshots describe an applied derivation, not current admission facts.
    | SchemeSpecialization
    /// Current finite lazy effect premises, including actual formation/call
    /// multiplicity, memoization protocol, all writes and original cell type.
    | LazyEffectRange
    /// Exact closed implementation and unused logical formal, followed by all
    /// current absence, type, invocation and hidden-convention participants.
    | OrdinaryUnusedFormal
    /// Exact invocation/formal/actual correspondence for an omitted physical
    /// operand. Direct explicit eager demand remains independently required.
    | OrdinaryUnusedActual
    | OrdinaryUnusedBindingInitializer
    /// An ordinary implementation's complete current use family proves no
    /// entry activation. This excludes execution, never physical arguments.
    | OrdinaryInactiveImplementation
    /// Complete local mutable-read/immutable-alias family at its dominating demand.
    | OrdinaryBindingDemand of BindingDemandEvidence
    /// A recognized ordinary snapshot whose complete demand schedule is unresolved.
    | OrdinaryBindingDemandPending of reason: string * evidence: BindingDemandEvidence
    /// Original source order retained by the scheduling recipe; never current authority.
    | OrdinaryBindingDemandHistory of BindingDemandEvidence
    /// Complete rooted activation census and typed affine transitions for a
    /// finite program cell. The arithmetic certificate supplies no lifetime.
    | FiniteCellRange
    | BoundaryEntry of BoundaryEntry
    | BoundaryCallbackInvocation of BoundaryCallbackInvocation
    | BoundaryCallbackAbsence of BoundaryCallbackAbsence
    | BoundaryClosedEntry of BoundaryClosedEntry

module EdgeRole =
    [<Struct>]
    type private DescriptionDetail =
        | NameOnly
        | StateLabel of state: int
        | PendingEvaluation of residual: EvaluationResidual

    let private classify = function
        | EdgeRole.NumericDomain _ -> struct ("NumericDomain", true, NameOnly)
        | EdgeRole.NumericCarrier _ -> struct ("NumericCarrier", true, NameOnly)
        | EdgeRole.NumericProof _ -> struct ("NumericProof", true, NameOnly)
        | EdgeRole.NumericOperation _ -> struct ("NumericOperation", true, NameOnly)
        | EdgeRole.NumericOperationProof _ -> struct ("NumericOperationProof", true, NameOnly)
        | EdgeRole.NumericIndexTransport _ -> struct ("NumericIndexTransport", true, NameOnly)
        | EdgeRole.MemoryDomain _ -> struct ("MemoryDomain", true, NameOnly)
        | EdgeRole.MemoryOperation _ -> struct ("MemoryOperation", true, NameOnly)
        | EdgeRole.MemoryArrayCopy _ -> struct ("MemoryArrayCopy", true, NameOnly)
        | EdgeRole.ArrayAllocationConstruction _ -> struct ("ArrayAllocationConstruction", true, NameOnly)
        | EdgeRole.ArrayCopyConstruction _ -> struct ("ArrayCopyConstruction", true, NameOnly)
        | EdgeRole.MemoryProof _ -> struct ("MemoryProof", true, NameOnly)
        | EdgeRole.MemoryAccessGuard -> struct ("MemoryAccessGuard", false, NameOnly)
        | EdgeRole.SpatialModuleDomain _ -> struct ("SpatialModuleDomain", true, NameOnly)
        | EdgeRole.HardwareModule _ -> struct ("HardwareModule", true, NameOnly)
        | EdgeRole.KernelModule _ -> struct ("KernelModule", true, NameOnly)
        | EdgeRole.KernelIngress _ -> struct ("KernelIngress", true, NameOnly)
        | EdgeRole.SpatialProof _ -> struct ("SpatialProof", true, NameOnly)
        | EdgeRole.BoundaryDeclaration _ -> struct ("BoundaryDeclaration", true, NameOnly)
        | EdgeRole.BoundaryDomain _ -> struct ("BoundaryDomain", true, NameOnly)
        | EdgeRole.BoundaryResourceDeclaration _ -> struct ("BoundaryResourceDeclaration", true, NameOnly)
        | EdgeRole.BoundaryWritableBufferDeclaration _ -> struct ("BoundaryWritableBufferDeclaration", true, NameOnly)
        | EdgeRole.BoundaryWritableBufferUse _ -> struct ("BoundaryWritableBufferUse", true, NameOnly)
        | EdgeRole.BoundaryReadOnlyBufferDeclaration _ -> struct ("BoundaryReadOnlyBufferDeclaration", true, NameOnly)
        | EdgeRole.BoundaryReadOnlyBufferUse _ -> struct ("BoundaryReadOnlyBufferUse", true, NameOnly)
        | EdgeRole.BoundaryBorrowedResultViewDeclaration _ -> struct ("BoundaryBorrowedResultViewDeclaration", true, NameOnly)
        | EdgeRole.BoundaryBorrowedResultViewUse _ -> struct ("BoundaryBorrowedResultViewUse", true, NameOnly)
        | EdgeRole.BoundaryBufferAbsence _ -> struct ("BoundaryBufferAbsence", true, NameOnly)
        | EdgeRole.BoundaryCountedEntryArray _ -> struct ("BoundaryCountedEntryArray", true, NameOnly)
        | EdgeRole.BoundaryResourceAccess _ -> struct ("BoundaryResourceAccess", true, NameOnly)
        | EdgeRole.BoundaryImport _ -> struct ("BoundaryImport", true, NameOnly)
        | EdgeRole.BoundaryCall _ -> struct ("BoundaryCall", true, NameOnly)
        | EdgeRole.BoundaryOperand _ -> struct ("BoundaryOperand", true, NameOnly)
        | EdgeRole.BoundaryAdaptation _ -> struct ("BoundaryAdaptation", true, NameOnly)
        | EdgeRole.BoundaryCoverage _ -> struct ("BoundaryCoverage", true, NameOnly)
        | EdgeRole.BoundaryProof _ -> struct ("BoundaryProof", true, NameOnly)
        | EdgeRole.StringByteView _ -> struct ("StringByteView", true, NameOnly)
        | EdgeRole.StringExtent _ -> struct ("StringExtent", true, NameOnly)
        | EdgeRole.StringBorrowHistory _ -> struct ("StringBorrowHistory", true, NameOnly)
        | EdgeRole.LiteralStorageHistory _ -> struct ("LiteralStorageHistory", true, NameOnly)
        | EdgeRole.StringComparisonConstruction _ -> struct ("StringComparisonConstruction", true, NameOnly)
        | EdgeRole.StringLengthComparison _ -> struct ("StringLengthComparison", true, NameOnly)
        | EdgeRole.IntrinsicWriteAbi _ -> struct ("IntrinsicWriteAbi", true, NameOnly)
        | EdgeRole.IntrinsicWriteImport _ -> struct ("IntrinsicWriteImport", true, NameOnly)
        | EdgeRole.IntrinsicWriteCall _ -> struct ("IntrinsicWriteCall", true, NameOnly)
        | EdgeRole.IntrinsicWriteOperand _ -> struct ("IntrinsicWriteOperand", true, NameOnly)
        | EdgeRole.IntrinsicWriteProof _ -> struct ("IntrinsicWriteProof", true, NameOnly)
        | EdgeRole.EagerDemand _ -> struct ("EagerDemand", true, NameOnly)
        | EdgeRole.EagerDemandPending -> struct ("EagerDemandPending", false, NameOnly)
        | EdgeRole.StringByteStorage _ -> struct ("StringByteStorage", true, NameOnly)
        | EdgeRole.StringByteRead -> struct ("StringByteRead", false, NameOnly)
        | EdgeRole.StringByteRange _ -> struct ("StringByteRange", true, NameOnly)
        | EdgeRole.StringByteSnapshot -> struct ("StringByteSnapshot", false, NameOnly)
        | EdgeRole.StringCheckedConstruction _ -> struct ("StringCheckedConstruction", true, NameOnly)
        | EdgeRole.StringToBytesSnapshot -> struct ("StringToBytesSnapshot", false, NameOnly)
        | EdgeRole.StringAscii -> struct ("StringAscii", false, NameOnly)
        | EdgeRole.StringUtf8Constant _ -> struct ("StringUtf8Constant", true, NameOnly)
        | EdgeRole.LoopInduction _ -> struct ("LoopInduction", true, NameOnly)
        | EdgeRole.LoopAccumulation -> struct ("LoopAccumulation", false, NameOnly)
        | EdgeRole.SequencePullBound -> struct ("SequencePullBound", false, NameOnly)
        | EdgeRole.SequencePullComposition _ -> struct ("SequencePullComposition", true, NameOnly)
        | EdgeRole.SequenceAccumulation -> struct ("SequenceAccumulation", false, NameOnly)
        | EdgeRole.LoopRangePending _ -> struct ("LoopRangePending", true, NameOnly)
        | EdgeRole.Callee -> struct ("Callee", false, NameOnly)
        | EdgeRole.Argument -> struct ("Argument", false, NameOnly)
        | EdgeRole.Parameter -> struct ("Parameter", false, NameOnly)
        | EdgeRole.Body -> struct ("Body", false, NameOnly)
        | EdgeRole.Scrutinee -> struct ("Scrutinee", false, NameOnly)
        | EdgeRole.CaseBinding -> struct ("CaseBinding", false, NameOnly)
        | EdgeRole.CaseGuard -> struct ("CaseGuard", false, NameOnly)
        | EdgeRole.CaseBody -> struct ("CaseBody", false, NameOnly)
        | EdgeRole.Guard -> struct ("Guard", false, NameOnly)
        | EdgeRole.ThenBranch -> struct ("ThenBranch", false, NameOnly)
        | EdgeRole.ElseBranch -> struct ("ElseBranch", false, NameOnly)
        | EdgeRole.LoopStart -> struct ("LoopStart", false, NameOnly)
        | EdgeRole.LoopFinish -> struct ("LoopFinish", false, NameOnly)
        | EdgeRole.Collection -> struct ("Collection", false, NameOnly)
        | EdgeRole.Handler -> struct ("Handler", false, NameOnly)
        | EdgeRole.Cleanup -> struct ("Cleanup", false, NameOnly)
        | EdgeRole.Element -> struct ("Element", false, NameOnly)
        | EdgeRole.FieldValue -> struct ("FieldValue", false, NameOnly)
        | EdgeRole.CopyFrom -> struct ("CopyFrom", false, NameOnly)
        | EdgeRole.Payload -> struct ("Payload", false, NameOnly)
        | EdgeRole.ArenaHint -> struct ("ArenaHint", false, NameOnly)
        | EdgeRole.AssignTarget -> struct ("AssignTarget", false, NameOnly)
        | EdgeRole.AssignValue -> struct ("AssignValue", false, NameOnly)
        | EdgeRole.Subject -> struct ("Subject", false, NameOnly)
        | EdgeRole.Index -> struct ("Index", false, NameOnly)
        | EdgeRole.Member -> struct ("Member", false, NameOnly)
        | EdgeRole.Operand -> struct ("Operand", false, NameOnly)
        | EdgeRole.InterpolationPart -> struct ("InterpolationPart", false, NameOnly)
        | EdgeRole.Attached -> struct ("Attached", false, NameOnly)
        | EdgeRole.Definition -> struct ("Definition", false, NameOnly)
        | EdgeRole.TypeDefinition -> struct ("TypeDefinition", false, NameOnly)
        | EdgeRole.IntrinsicImplementation -> struct ("IntrinsicImplementation", false, NameOnly)
        | EdgeRole.Symbol -> struct ("Symbol", false, NameOnly)
        | EdgeRole.EnrichedWith -> struct ("EnrichedWith", false, NameOnly)
        | EdgeRole.ProgramInitialization -> struct ("ProgramInitialization", false, NameOnly)
        | EdgeRole.ProgramInitializationPending _ -> struct ("ProgramInitializationPending", true, NameOnly)
        | EdgeRole.ProgramInitializer -> struct ("ProgramInitializer", false, NameOnly)
        | EdgeRole.ProgramUnitActivation -> struct ("ProgramUnitActivation", false, NameOnly)
        | EdgeRole.ProgramEntryCall -> struct ("ProgramEntryCall", false, NameOnly)
        | EdgeRole.ProgramValueIntent -> struct ("ProgramValueIntent", false, NameOnly)
        | EdgeRole.ProgramValue -> struct ("ProgramValue", false, NameOnly)
        | EdgeRole.ProgramActivationCall -> struct ("ProgramActivationCall", false, NameOnly)
        | EdgeRole.ProgramActivationCoverage -> struct ("ProgramActivationCoverage", false, NameOnly)
        | EdgeRole.SequenceInputBorrow -> struct ("SequenceInputBorrow", false, NameOnly)
        | EdgeRole.CallableInvocationBorrow -> struct ("CallableInvocationBorrow", false, NameOnly)
        | EdgeRole.BranchOccurrence -> struct ("BranchOccurrence", false, NameOnly)
        | EdgeRole.CaptureOrigin -> struct ("CaptureOrigin", false, NameOnly)
        | EdgeRole.EnvironmentCapture _ -> struct ("EnvironmentCapture", true, NameOnly)
        | EdgeRole.EnvironmentInitializer -> struct ("EnvironmentInitializer", false, NameOnly)
        | EdgeRole.EnvironmentFormal -> struct ("EnvironmentFormal", false, NameOnly)
        | EdgeRole.LazyInstance -> struct ("LazyInstance", false, NameOnly)
        | EdgeRole.LazyCapture _ -> struct ("LazyCapture", true, NameOnly)
        | EdgeRole.LazyMemoization -> struct ("LazyMemoization", false, NameOnly)
        | EdgeRole.LazyResultDestination -> struct ("LazyResultDestination", false, NameOnly)
        | EdgeRole.LazyResultCall -> struct ("LazyResultCall", false, NameOnly)
        | EdgeRole.LazyResidence -> struct ("LazyResidence", false, NameOnly)
        | EdgeRole.LazyLayout -> struct ("LazyLayout", false, NameOnly)
        | EdgeRole.EnvironmentResidence -> struct ("EnvironmentResidence", false, NameOnly)
        | EdgeRole.EnvironmentReservation _ -> struct ("EnvironmentReservation", true, NameOnly)
        | EdgeRole.ProgramInitializationOrder _ -> struct ("ProgramInitializationOrder", true, NameOnly)
        | EdgeRole.ProgramInitializationOrderHistory _ -> struct ("ProgramInitializationOrderHistory", true, NameOnly)
        | EdgeRole.EnvironmentResultDestination -> struct ("EnvironmentResultDestination", false, NameOnly)
        | EdgeRole.EnvironmentResultCall -> struct ("EnvironmentResultCall", false, NameOnly)
        | EdgeRole.SequenceCaptureFormation -> struct ("SequenceCaptureFormation", false, NameOnly)
        | EdgeRole.SequenceCaptureInitializer _ -> struct ("SequenceCaptureInitializer", true, NameOnly)
        | EdgeRole.SequenceEnvironmentBorrow -> struct ("SequenceEnvironmentBorrow", false, NameOnly)
        | EdgeRole.SequenceResultCapture -> struct ("SequenceResultCapture", false, NameOnly)
        | EdgeRole.Delimiter -> struct ("Delimiter", false, NameOnly)
        | EdgeRole.DelegationOrigin -> struct ("DelegationOrigin", false, NameOnly)
        | EdgeRole.IteratorCurrentAdmitted -> struct ("IteratorCurrentAdmitted", false, NameOnly)
        | EdgeRole.SequenceElementAdmission -> struct ("SequenceElementAdmission", false, NameOnly)
        | EdgeRole.SequenceElementOwner -> struct ("SequenceElementOwner", false, NameOnly)
        | EdgeRole.SequenceElementPayload -> struct ("SequenceElementPayload", false, NameOnly)
        | EdgeRole.SequenceElementUnknown -> struct ("SequenceElementUnknown", false, NameOnly)
        | EdgeRole.SequencePullBody -> struct ("SequencePullBody", false, NameOnly)
        | EdgeRole.SequenceInitialize -> struct ("SequenceInitialize", false, NameOnly)
        | EdgeRole.SequenceFamilyLayout -> struct ("SequenceFamilyLayout", false, NameOnly)
        | EdgeRole.SequenceFamilyCurrent -> struct ("SequenceFamilyCurrent", false, NameOnly)
        | EdgeRole.SequenceTemplateCopy -> struct ("SequenceTemplateCopy", false, NameOnly)
        | EdgeRole.SequenceEffectUnknown -> struct ("SequenceEffectUnknown", false, NameOnly)
        | EdgeRole.SuspensionCut state -> struct ("SuspensionCut", true, StateLabel state)
        | EdgeRole.SuspensionLiveAcross -> struct ("SuspensionLiveAcross", false, NameOnly)
        | EdgeRole.SuspensionResume state -> struct ("SuspensionResume", true, StateLabel state)
        | EdgeRole.SuspensionResumeAction state -> struct ("SuspensionResumeAction", true, StateLabel state)
        | EdgeRole.SuspensionCompleted -> struct ("SuspensionCompleted", false, NameOnly)
        | EdgeRole.EvaluationOperand _ -> struct ("EvaluationOperand", true, NameOnly)
        | EdgeRole.EvaluationFlow _ -> struct ("EvaluationFlow", true, NameOnly)
        | EdgeRole.EvaluationCapture -> struct ("EvaluationCapture", false, NameOnly)
        | EdgeRole.EvaluationRoot -> struct ("EvaluationRoot", false, NameOnly)
        | EdgeRole.EvaluationPending residual -> struct ("EvaluationPending", true, PendingEvaluation residual)
        | EdgeRole.ContinuationCase state -> struct ("ContinuationCase", true, StateLabel state)
        | EdgeRole.MatchRequirement -> struct ("MatchRequirement", false, NameOnly)
        | EdgeRole.ContinuationDefault -> struct ("ContinuationDefault", false, NameOnly)
        | EdgeRole.FrameSlot -> struct ("FrameSlot", false, NameOnly)
        | EdgeRole.ContinuationValue -> struct ("ContinuationValue", false, NameOnly)
        | EdgeRole.ContinuationSlotAccess -> struct ("ContinuationSlotAccess", false, NameOnly)
        | EdgeRole.ContinuationRegion -> struct ("ContinuationRegion", false, NameOnly)
        | EdgeRole.ContinuationBorrow -> struct ("ContinuationBorrow", false, NameOnly)
        | EdgeRole.AggregateCopy -> struct ("AggregateCopy", false, NameOnly)
        | EdgeRole.AggregateSnapshot -> struct ("AggregateSnapshot", false, NameOnly)
        | EdgeRole.SequenceTemplateBorrow -> struct ("SequenceTemplateBorrow", false, NameOnly)
        | EdgeRole.SequenceProgramBorrow -> struct ("SequenceProgramBorrow", false, NameOnly)
        | EdgeRole.SequenceSlotBorrow -> struct ("SequenceSlotBorrow", false, NameOnly)
        | EdgeRole.Resides -> struct ("Resides", false, NameOnly)
        | EdgeRole.Constrains -> struct ("Constrains", false, NameOnly)
        | EdgeRole.CallableReferenceOrigin -> struct ("CallableReferenceOrigin", false, NameOnly)
        | EdgeRole.CaptureReferenceOrigin -> struct ("CaptureReferenceOrigin", false, NameOnly)
        | EdgeRole.LoopLinearRecurrence -> struct ("LoopLinearRecurrence", false, NameOnly)
        | EdgeRole.EnvironmentInvocation -> struct ("EnvironmentInvocation", false, NameOnly)
        | EdgeRole.SequenceProgramStorage -> struct ("SequenceProgramStorage", false, NameOnly)
        | EdgeRole.SchemeSpecialization -> struct ("SchemeSpecialization", false, NameOnly)
        | EdgeRole.LazyEffectRange -> struct ("LazyEffectRange", false, NameOnly)
        | EdgeRole.OrdinaryUnusedFormal -> struct ("OrdinaryUnusedFormal", false, NameOnly)
        | EdgeRole.OrdinaryUnusedActual -> struct ("OrdinaryUnusedActual", false, NameOnly)
        | EdgeRole.OrdinaryUnusedBindingInitializer -> struct ("OrdinaryUnusedBindingInitializer", false, NameOnly)
        | EdgeRole.OrdinaryInactiveImplementation -> struct ("OrdinaryInactiveImplementation", false, NameOnly)
        | EdgeRole.OrdinaryBindingDemand _ -> struct ("OrdinaryBindingDemand", true, NameOnly)
        | EdgeRole.OrdinaryBindingDemandPending _ -> struct ("OrdinaryBindingDemandPending", true, NameOnly)
        | EdgeRole.OrdinaryBindingDemandHistory _ -> struct ("OrdinaryBindingDemandHistory", true, NameOnly)
        | EdgeRole.FiniteCellRange -> struct ("FiniteCellRange", false, NameOnly)
        | EdgeRole.BoundaryEntry _ -> struct ("BoundaryEntry", true, NameOnly)
        | EdgeRole.BoundaryCallbackInvocation _ -> struct ("BoundaryCallbackInvocation", true, NameOnly)
        | EdgeRole.BoundaryCallbackAbsence _ -> struct ("BoundaryCallbackAbsence", true, NameOnly)
        | EdgeRole.BoundaryClosedEntry _ -> struct ("BoundaryClosedEntry", true, NameOnly)

    let internal caseAndPayload role =
        let struct (caseName, hasPayload, _) = classify role
        struct (caseName, hasPayload)

    let describe role =
        let struct (caseName, _, detail) = classify role
        match detail with
        | NameOnly -> caseName
        | StateLabel state -> sprintf "%s(%d)" caseName state
        | PendingEvaluation residual -> sprintf "%s(%s)" caseName (EvaluationResidual.describe residual)

/// One directed relation. Sources retain ordered participant occurrences;
/// structural projections may be single-source while joint facts are n-ary.
[<NoComparison; NoEquality>]
type Hyperedge = {
    /// I_f -- ordered occurrences that produce or constrain the target.
    Sources: NodeId list
    /// t_f -- what they produce or constrain.
    Target: NodeId
    /// beta: which projections this edge belongs to.
    Class: EdgeClass
    /// beta: the role the sources play.
    Role: EdgeRole
    /// beta: position among same-role siblings (argument 0, 1, ...); 0 if unique.
    Ordinal: int
}

/// Canonical edge construction and projection.
[<RequireQualifiedAccess>]
module Hyperedge =

    /// A degenerate edge: `source` produces or constrains `target`.
    let edge1 (cls: EdgeClass) (role: EdgeRole) (ordinal: int) (source: NodeId) (target: NodeId) : Hyperedge =
        { Sources = [source]; Target = target; Class = cls; Role = role; Ordinal = ordinal }

    /// The single source of a degenerate edge.
    let soleSource (e: Hyperedge) : NodeId = List.head e.Sources

    let isStructural (e: Hyperedge) = (e.Class = EdgeClass.Structural)
    let isReference (e: Hyperedge) = (e.Class = EdgeClass.Reference)

/// Every edge implied by a node's SemanticKind payload.
///
/// THIS IS THE SINGLE DEFINITION OF THE KIND-DERIVED RELATION. It replaces the
/// three hand-maintained case-per-kind matches that each re-derived it:
///   Builder.extractImpliedChildren      -- the structural projection
///   Reachability.getSemanticReferences  -- structural + reference projection
///   FoldIn.updateKindRefs               -- the rewriting direction
///
/// Those three had drifted. Lambda parameters appeared in the first and not the
/// second; Binding and Intrinsic fell back to node.Children in the second and
/// were leaves in the first; and InterpolatedString's ExprParts were missing
/// from the structural projection entirely, so interpolation sub-expressions
/// never became children and survived only because the other projection caught
/// them. One table cannot drift against itself.
///
/// `target` is the node whose kind this is; every returned edge points at it.
let kindEdges (target: NodeId) (kind: SemanticKind) : Hyperedge list =
    // one structural edge
    let st role src = Hyperedge.edge1 EdgeClass.Structural role 0 src target
    // an ordered run of same-role structural edges
    let sts role srcs = srcs |> List.mapi (fun i src -> Hyperedge.edge1 EdgeClass.Structural role i src target)
    // one reference edge
    let rf role src = Hyperedge.edge1 EdgeClass.Reference role 0 src target

    match kind with
    | SemanticKind.Application (func, args) ->
        st EdgeRole.Callee func :: sts EdgeRole.Argument args

    | SemanticKind.Lambda (parameters, body, _, _, _) ->
        sts EdgeRole.Parameter (parameters |> List.map (fun (_, _, nodeId) -> nodeId))
        @ [ st EdgeRole.Body body ]

    | SemanticKind.Match (scrutinee, cases) ->
        st EdgeRole.Scrutinee scrutinee
        :: (cases |> List.mapi (fun ordinal c ->
                sts EdgeRole.CaseBinding c.PatternBindings
                @ (c.Guard |> Option.toList |> List.map (fun source -> Hyperedge.edge1 EdgeClass.Structural EdgeRole.CaseGuard ordinal source target))
                @ [ Hyperedge.edge1 EdgeClass.Structural EdgeRole.CaseBody ordinal c.Body target ]) |> List.concat)

    | SemanticKind.CaseElimination (scrutinee, arms) ->
        st EdgeRole.Scrutinee scrutinee
        :: (arms |> List.mapi (fun ordinal arm ->
                sts EdgeRole.CaseBinding arm.Bindings
                @ (arm.Guard |> Option.toList |> List.map (fun source -> Hyperedge.edge1 EdgeClass.Structural EdgeRole.CaseGuard ordinal source target))
                @ [ Hyperedge.edge1 EdgeClass.Structural EdgeRole.CaseBody ordinal arm.Body target ]) |> List.concat)

    | SemanticKind.Sequential nodes -> sts EdgeRole.Element nodes
    | SemanticKind.WhileLoop (guard, body) -> [ st EdgeRole.Guard guard; st EdgeRole.Body body ]
    | SemanticKind.Require(condition, _) -> [st EdgeRole.Guard condition]
    | SemanticKind.ContinuationDispatch (selector, cases, otherwise) ->
        st EdgeRole.Scrutinee selector :: st EdgeRole.ContinuationDefault otherwise
        :: (cases |> List.map (fun (state, body) -> st (EdgeRole.ContinuationCase state) body))
    | SemanticKind.FrameRead (frame, slot) -> [ st EdgeRole.Subject frame; Hyperedge.edge1 EdgeClass.Provenance EdgeRole.FrameSlot 0 slot target ]
    | SemanticKind.FrameBorrow (frame, slot) -> [ st EdgeRole.Subject frame; Hyperedge.edge1 EdgeClass.Provenance EdgeRole.FrameSlot 0 slot target ]
    | SemanticKind.FrameWrite (frame, slot, value) ->
        [ st EdgeRole.Subject frame; Hyperedge.edge1 EdgeClass.Provenance EdgeRole.FrameSlot 0 slot target; st EdgeRole.AssignValue value ]
    | SemanticKind.ContinuationStorage owner
    | SemanticKind.ContinuationAllocate owner
    | SemanticKind.EnvironmentAllocate owner
    | SemanticKind.LazyAllocate owner
    | SemanticKind.AggregateStorage owner ->
        [ Hyperedge.edge1 EdgeClass.Provenance EdgeRole.Definition 0 owner target ]
    | SemanticKind.ClosureValue (implementation, environment) ->
        [ st EdgeRole.Body implementation; st EdgeRole.Subject environment ]
    | SemanticKind.EnvironmentCreate (owner, initializers) ->
        Hyperedge.edge1 EdgeClass.Provenance EdgeRole.Definition 0 owner target
        :: (initializers |> List.mapi (fun ordinal (_, value) ->
            Hyperedge.edge1 EdgeClass.Reference EdgeRole.EnvironmentInitializer ordinal value target))
    | SemanticKind.EnvironmentReference value -> [st EdgeRole.Subject value]
    | SemanticKind.EnvironmentRead (environment, slot)
    | SemanticKind.EnvironmentBorrow (environment, slot) ->
        [st EdgeRole.Subject environment; Hyperedge.edge1 EdgeClass.Provenance EdgeRole.FrameSlot 0 slot target]
    | SemanticKind.EnvironmentWrite (environment, slot, value) ->
        [st EdgeRole.Subject environment; st EdgeRole.AssignValue value
         Hyperedge.edge1 EdgeClass.Provenance EdgeRole.FrameSlot 0 slot target]
    | SemanticKind.ForLoop (_, start, finish, _, body) ->
        [ st EdgeRole.LoopStart start; st EdgeRole.LoopFinish finish; st EdgeRole.Body body ]
    | SemanticKind.ForEach (_, formal, collection, body) ->
        [ st EdgeRole.Collection collection; st EdgeRole.Parameter formal; st EdgeRole.Body body ]
    | SemanticKind.IfThenElse (guard, thenB, elseB) ->
        [ st EdgeRole.Guard guard; st EdgeRole.ThenBranch thenB ]
        @ (elseB |> Option.toList |> List.map (st EdgeRole.ElseBranch))
    | SemanticKind.TryWith (body, handler) -> [ st EdgeRole.Body body; st EdgeRole.Handler handler ]
    | SemanticKind.TryFinally (body, cleanup) -> [ st EdgeRole.Body body; st EdgeRole.Cleanup cleanup ]

    | SemanticKind.RecordExpr (fields, copyFrom) ->
        (copyFrom |> Option.toList |> List.map (st EdgeRole.CopyFrom))
        @ sts EdgeRole.FieldValue (fields |> List.map snd)
    | SemanticKind.UnionCase (_, _, payload) ->
        payload |> Option.toList |> List.map (st EdgeRole.Payload)
    | SemanticKind.DUGetTag (duValue, _) -> [ st EdgeRole.Subject duValue ]
    | SemanticKind.DUEliminate (duValue, _, _, _) -> [ st EdgeRole.Subject duValue ]
    | SemanticKind.DUInitialize (destination, _, _, payload) ->
        st EdgeRole.Subject destination :: (payload |> Option.toList |> List.map (st EdgeRole.Payload))
    | SemanticKind.DUConstruct (_, _, payload, arenaHint) ->
        (payload |> Option.toList |> List.map (st EdgeRole.Payload))
        @ (arenaHint |> Option.toList |> List.map (st EdgeRole.ArenaHint))

    | SemanticKind.TupleExpr elements -> sts EdgeRole.Element elements
    | SemanticKind.ArrayExpr elements -> sts EdgeRole.Element elements
    | SemanticKind.ArrayAllocate count -> [st EdgeRole.Argument count]
    | SemanticKind.ListExpr elements -> sts EdgeRole.Element elements
    | SemanticKind.TupleGet (tuple, _) -> [ st EdgeRole.Subject tuple ]

    | SemanticKind.FieldGet (expr, _) -> [ st EdgeRole.Subject expr ]
    | SemanticKind.StringByteBorrow source -> [ st EdgeRole.Subject source ]
    | SemanticKind.FieldSet (expr, _, value) ->
        [ st EdgeRole.Subject expr; st EdgeRole.AssignValue value ]
    | SemanticKind.IndexGet (expr, index) ->
        [ st EdgeRole.Subject expr; st EdgeRole.Index index ]
    | SemanticKind.IndexSet (expr, index, value) ->
        [ st EdgeRole.Subject expr; st EdgeRole.Index index; st EdgeRole.AssignValue value ]
    | SemanticKind.NamedIndexedPropertySet (expr, _, index, value) ->
        [ st EdgeRole.Subject expr; st EdgeRole.Index index; st EdgeRole.AssignValue value ]

    | SemanticKind.TypeAnnotation (expr, _) -> [ st EdgeRole.Operand expr ]
    | SemanticKind.Upcast (expr, _) -> [ st EdgeRole.Operand expr ]
    | SemanticKind.Downcast (expr, _) -> [ st EdgeRole.Operand expr ]
    | SemanticKind.TypeTest (expr, _) -> [ st EdgeRole.Operand expr ]
    | SemanticKind.AddressOf (expr, _) -> [ st EdgeRole.Operand expr ]
    | SemanticKind.CellAddress binding -> [ rf EdgeRole.Definition binding ]
    | SemanticKind.ElementAddress(buffer, index) -> [ st EdgeRole.Subject buffer; st EdgeRole.Index index ]
    | SemanticKind.FieldAddress(receiver, _) -> [ st EdgeRole.Subject receiver ]
    | SemanticKind.Reborrow reference -> [ st EdgeRole.Operand reference ]
    | SemanticKind.Deref expr -> [ st EdgeRole.Operand expr ]
    | SemanticKind.Set (target', value) ->
        [ st EdgeRole.AssignTarget target'; st EdgeRole.AssignValue value ]
    | SemanticKind.TraitCall (_, _, arg) -> [ st EdgeRole.Argument arg ]
    | SemanticKind.Quote (expr, _) -> [ st EdgeRole.Operand expr ]

    | SemanticKind.ObjectExpr (_, members) -> sts EdgeRole.Member members
    | SemanticKind.ModuleDef (_, members) ->
        members |> List.mapi (fun ordinal memberId -> Hyperedge.edge1 EdgeClass.Reference EdgeRole.Member ordinal memberId target)
    | SemanticKind.TypeDef (_, _, members) -> sts EdgeRole.Member members
    | SemanticKind.MemberDef (_, _, body) ->
        body |> Option.toList |> List.map (st EdgeRole.Body)

    | SemanticKind.LazyExpr (body, _) -> [ st EdgeRole.Body body ]
    | SemanticKind.LazyForce lazyValue -> [ st EdgeRole.Subject lazyValue ]
    | SemanticKind.EagerExpr operand -> [ st EdgeRole.Subject operand ]
    | SemanticKind.LazyValue (thunk, environment) ->
        [ st EdgeRole.Body thunk; st EdgeRole.Subject environment ]
    | SemanticKind.LazyEnvironment (owner, initializers) ->
        Hyperedge.edge1 EdgeClass.Provenance EdgeRole.Definition 0 owner target ::
        (initializers |> List.mapi (fun ordinal (_, value) -> Hyperedge.edge1 EdgeClass.Reference EdgeRole.EnvironmentInitializer ordinal value target))
    | SemanticKind.LazyEnvironmentReference value -> [ st EdgeRole.Subject value ]
    | SemanticKind.LazyRead (environment, slot)
    | SemanticKind.LazyBorrow (environment, slot) ->
        [ st EdgeRole.Subject environment; Hyperedge.edge1 EdgeClass.Provenance EdgeRole.FrameSlot 0 slot target ]
    | SemanticKind.LazyWrite (environment, slot, value) ->
        [ st EdgeRole.Subject environment; Hyperedge.edge1 EdgeClass.Provenance EdgeRole.FrameSlot 0 slot target; st EdgeRole.AssignValue value ]
    | SemanticKind.SeqExpr (body, _) -> [ st EdgeRole.Body body ]
    | SemanticKind.Yield value -> [ st EdgeRole.Operand value ]
    | SemanticKind.YieldBang seq -> [ st EdgeRole.Operand seq ]

    // Interpolation parts ARE structural. The previous structural projection
    // treated this kind as a leaf, so these never became children.
    | SemanticKind.InterpolatedString parts ->
        sts EdgeRole.InterpolationPart
            (parts |> List.choose (function
                | InterpolatedPart.ExprPart id -> Some id
                | InterpolatedPart.StringPart _ -> None))

    // A resolved VarRef names the binding that produces its value. This is a
    // relation, not containment: the definition is not part of the reference.
    | SemanticKind.VarRef (_, Some defId) -> [ rf EdgeRole.Definition defId ]
    | SemanticKind.VarRef (_, None) -> []

    // Kinds whose children are attached by the builder rather than carried in
    // the payload: a Binding's value, an Intrinsic's arguments. Their edges
    // come from `attachedEdges` below, which reads node.Children.
    | SemanticKind.Binding _
    | SemanticKind.Intrinsic _ -> []

    // Obligation nodes: their edges are minted by the obligation pass, in F,
    // with an enumerated source set. Nothing is derived from the payload.
    | SemanticKind.Obligation _ -> []

    // Genuine leaves.
    | SemanticKind.Literal _
    | SemanticKind.PlatformBinding _
    | SemanticKind.PatternBinding _
    | SemanticKind.Error _ -> []

//-------------------------------------------------------------------------
// Typed Metadata
//-------------------------------------------------------------------------

/// Immutable rendering at a specialization boundary. NativeType contains
/// checker cells, so a historical snapshot deliberately records text instead
/// of presenting a later mutable substitution as the original checked type.
type SpecializationNodeSnapshot = {
    Kind: string
    Type: string
    Children: NodeId list
    Parent: NodeId option
}

/// One applied source-to-clone derivation. CodeArguments retain symbolic
/// measure binders when native code is shared; Requests record the actual
/// occurrence types separately. This is history, never a typing authority.
type SpecializationTrace = {
    SourceDeclaration: NodeId
    SourceNode: NodeId
    CloneDeclaration: NodeId
    CloneNode: NodeId
    Scheme: string
    Parameters: (int * string) list
    CodeArguments: string list
    Requests: (NodeId * string) list
    /// Decision at this applied rewrite, not a claim about later reachability.
    RetiresSource: bool
    Input: SpecializationNodeSnapshot
    Output: SpecializationNodeSnapshot
}

/// Typed metadata values for semantic nodes.
[<RequireQualifiedAccess>]
type MetadataValue =
    | String of string
    | Int of int
    | Int64 of int64
    | Bool of bool
    | Float of float
    | RealLiteral of sourceText: string * value: ExactRational
    | Type of NativeType
    | NodeId of NodeId
    | SourceRange of SourceRange
    | StringList of string list
    | NodeIdList of NodeId list
    | Specialization of SpecializationTrace

//-------------------------------------------------------------------------
// Elaboration Metadata Keys
//-------------------------------------------------------------------------

/// Metadata keys for tracking compiler-elaborated nodes.
///
/// PSG nodes fall into categories:
///   - Source-based: Direct from user's AST (no elaboration metadata)
///   - Elaborated: Synthesized by compiler (has elaboration metadata)
///
/// A for-loop is structurally identical whether from source or elaboration.
/// The ONLY distinction is the presence of these metadata keys.
[<RequireQualifiedAccess>]
module ElaborationMetadata =
    /// What kind of elaboration created this node.
    /// Values: "Intrinsic" | "Baker" | "Coeffect"
    ///   - Intrinsic: Elaborated to implement an intrinsic's semantics
    ///   - Baker: Added during HOF decomposition (List.map → recursion)
    ///   - Coeffect: Added during PSGElaboration nanopasses
    [<Literal>]
    let Kind = "Elaboration.Kind"

    /// What construct triggered the elaboration.
    /// Examples: "List.map", "Console.write", "lazy", "seq"
    [<Literal>]
    let For = "Elaboration.For"

    /// Links related nodes from the same elaboration expansion (int).
    /// All nodes created for a single elaboration share the same ID.
    [<Literal>]
    let Id = "Elaboration.Id"

/// Metadata keys for a declared buffer's facts, projected onto the program
/// site that reads into it. This is the hyperedge's consequence on alpha
/// (PHG paper 2.4): the site carries the capacity as a saturated annotation,
/// and the lowering reads it. Nothing below the graph authors the number.
[<RequireQualifiedAccess>]
module BufferMetadata =
    /// Declared capacity in bytes (MetadataValue.Int64)
    [<Literal>]
    let Capacity = "Buffer.Capacity"
    /// The declaration cited, `<platform id>:<buffer name>` (MetadataValue.String)
    [<Literal>]
    let Declaration = "Buffer.Declaration"
    /// Whether the framing delimiter is trimmed from the value (MetadataValue.Bool)
    [<Literal>]
    let TrimDelimiter = "Buffer.TrimDelimiter"

/// Metadata keys for the obligations a node is constrained by: the anchor
/// names of every obligation hyperedge this node is a source of, projected
/// onto the node at saturation. This is the transport rule's first carrier
/// (PHG paper 2.4a) -- a saturated annotation the witness reads as codata --
/// and the witness reifies it as the second (2.4b): an attribute on the op it
/// emits, so the artifact carries the correspondence explicitly.
[<RequireQualifiedAccess>]
module ObligationMetadata =
    /// Anchor names, in obligation-node order (MetadataValue.StringList)
    [<Literal>]
    let Anchors = "Obligation.Anchors"

/// Metadata keys for the generalisation of let-bound schemes (design b.4 step 4).
[<RequireQualifiedAccess>]
module SchemeMetadata =
    /// Frozen specialization history (MetadataValue.Specialization). Unlike
    /// Definition/ImplementationDeclaration, its identities are not remapped.
    [<Literal>]
    let Specialization = "Scheme.Specialization"
    /// Live specialized occurrence identity, independent of the historical trace.
    [<Literal>]
    let SpecializationSite = "Source.SpecializationObligationSite"

    /// Validate a source stamp and return its address without the lifetime fields.
    let checkedSourceAddress (site: string) =
        let size = String.length site
        let digit c = c >= '0' && c <= '9'
        let lowerHex c = digit c || (c >= 'a' && c <= 'f')
        let upperHex c = digit c || (c >= 'A' && c <= 'F')
        let rec scan (accepts: char -> bool) index =
            if index < size && accepts site[index] then scan accepts (index + 1) else index
        let canonicalNumber first last =
            last > first && (last = first + 1 || site[first] <> '0')
        let rec occurrenceSuffix index =
            if index = size then true
            elif site[index] <> '/' then false
            else
                let last = scan digit (index + 1)
                canonicalNumber (index + 1) last && occurrenceSuffix last
        if size <= 40 || site[..4] <> "decl_" || site[37] <> '_' ||
           not (String.forall lowerHex site[5..36]) then None
        else
            let birthEnd = scan digit 38
            if not (canonicalNumber 38 birthEnd) || birthEnd = size || site[birthEnd] <> '_' then None
            else
                let address = birthEnd + 1
                let addressEnd = scan upperHex address
                if addressEnd = address || (addressEnd - address) % 2 <> 0 || not (occurrenceSuffix addressEnd) then None
                else Some site[address..]

    /// Current graph attachment for the specialization stamp.
    [<Literal>]
    let SpecializationSiteOwner = "Source.SpecializationObligationOwner"

    let trySpecializationSite (occurrence: NodeId) (metadata: Map<string, MetadataValue>) =
        match metadata.TryFind Specialization, metadata.TryFind SpecializationSite, metadata.TryFind SpecializationSiteOwner with
        | Some (MetadataValue.Specialization _), Some (MetadataValue.StringList (origin :: key :: rest)), Some (MetadataValue.NodeId owner)
            when owner = occurrence -> Some (origin :: key :: rest)
        | _ -> None

    let bindSpecializationSite occurrence path metadata =
        metadata
        |> Map.add SpecializationSite (MetadataValue.StringList path)
        |> Map.add SpecializationSiteOwner (MetadataValue.NodeId occurrence)

    /// A derived operation has a separate site under its checked producer.
    let deriveSpecializationSite role source target metadata =
        let derived =
            metadata
            |> Map.remove "Source.ObligationSite"
            |> Map.remove "Source.DeclarationIncarnation"
            |> Map.remove SpecializationSite
            |> Map.remove SpecializationSiteOwner
        match trySpecializationSite source metadata with
        | Some path -> bindSpecializationSite target (path @ ["derived:" + role]) derived
        | None -> derived

    /// This node is retained solely for historical correspondence after its
    /// executable membership was replaced. Its Children no longer establish
    /// current parent linkage. Unreachable library declarations lack this flag.
    [<Literal>]
    let HistoricalOnly = "Scheme.HistoricalOnly"

    /// Original quantified declaration, retained when one measure-polymorphic
    /// implementation is shared by differently instantiated source occurrences.
    [<Literal>]
    let Declaration = "Scheme.Declaration"

    /// Actual source declaration referenced at this instantiation occurrence.
    [<Literal>]
    let Definition = "Scheme.Definition"

    /// Declaration whose quantified body this physical implementation realizes.
    [<Literal>]
    let ImplementationDeclaration = "Scheme.ImplementationDeclaration"

    /// Checker-minted arguments, in the declaration's quantified parameter order.
    /// Each entry is MetadataValue.Type, so ordinary type substitution retains it.
    let argument ordinal = "Scheme.Argument." + string ordinal

    /// On an Application node whose function is a use of a generalised binding: the instance
    /// of the scheme at this use (MetadataValue.Type), so hover shows the instance while the
    /// binding keeps its scheme.
    [<Literal>]
    let Instantiation = "Scheme.Instantiation"

/// Metadata keys for closure pair construction decisions.
/// Baker marks zero-capture lambdas in value position with these keys,
/// signaling to SSAAssignment that a closure pair must be constructed
/// even when the captures list is empty.
[<RequireQualifiedAccess>]
module ClosureMetadata =
    /// The source-visible callable type before hidden capture parameters are
    /// made explicit. Semantic Type remains the fully saturated signature.
    [<Literal>]
    let SourceSignature = "Closure.SourceSignature"

    /// An anonymous function expression (`fun` or `function`), distinguished from
    /// the Lambda used to represent a named function declaration. Synthetic subsequent
    /// parameter groups of one `fun` are not separate expression boundaries.
    [<Literal>]
    let LambdaExpression = "Closure.LambdaExpression"

    /// When true, indicates this Lambda requires closure pair construction
    /// ({code_ptr, env_ptr}) even with zero captures. The env_ptr will be null.
    /// Set by Baker when a Lambda is discovered in value position (e.g., as
    /// an argument to an Application).
    [<Literal>]
    let RequiresClosurePair = "Closure.RequiresClosurePair"

//-------------------------------------------------------------------------
// Semantic Node
//-------------------------------------------------------------------------

/// A node in the semantic graph - the unified representation with types attached
[<NoComparison; NoEquality>]
type SemanticNode = {
    Id: NodeId
    Kind: SemanticKind
    Range: SourceRange
    Type: NativeType
    SRTPResolution: WitnessResolution option
    ArenaAffinity: ArenaAffinity
    LayoutHint: TypeLayout option
    Children: NodeId list
    Parent: NodeId option
    Metadata: Map<string, MetadataValue>
    IsReachable: bool
    EmissionStrategy: EmissionStrategy
    /// The analysed range of an integer value (Dimensional_Range_Design.md §1; Horizon C3): a
    /// coeffect beside the type, written once by RangeAnalysis at saturation and read by every
    /// later pass. `None`: not a numeric node, or not analysed (unreachable). `Some r`: analysed;
    /// `r` is the range, and the width is derived from it on read (`ValueRange.width`), never
    /// stored beside it. An unobservable `r` (no width) is CCS8011 at the node.
    ValueRange: ValueRange option
}

//-------------------------------------------------------------------------
// Settled layouts (Dimensional_Range_Design.md §3.3, ruling 2; Layout_As_Joint_Constraint.md §3)
//-------------------------------------------------------------------------

//-------------------------------------------------------------------------
// Semantic Graph
//-------------------------------------------------------------------------

//-------------------------------------------------------------------------
// Codata read by emission (CCS_Architecture.md, "Coeffects Computed During Elaboration")
//-------------------------------------------------------------------------
//
// Facts about the saturated graph that Composer's witnesses read and never compute. Each row
// below was once computed in Composer's PSGElaboration layer; that layer is gone, and the graph
// is the one authority (Alex observes, it does not compute, infer or decide). The values these
// facts give rise to at emission are emission's own to name.

/// How a constructed value escapes its defining scope: the four-point lifetime lattice
/// (closure-representation.md §3.3). Read by the allocation site's witness to place the value on
/// the stack, in static storage, or in the arena.
[<RequireQualifiedAccess>]
type EscapeKind =
    | StackScoped
    | EscapesViaClosure of target: NodeId
    | EscapesViaReturn
    | EscapesViaByRef
    | StaticLifetime

/// A partial application of a flattened curried function.
type PartialApplication = { TargetBindingId: NodeId; SuppliedArgNodes: NodeId list; TotalParams: int }

/// A call that saturates a partial application: the target and every argument in order.
type SaturatedCall = { TargetBindingId: NodeId; AllArgNodes: NodeId list }

/// The curried structure of the graph once nested lambdas are flattened (Curry.fs).
type CurryInfo = {
    PartialApplications: Map<NodeId, PartialApplication>
    SaturatedCalls: Map<NodeId, SaturatedCall>
    /// Bindings that hold a partial application (their witnesses emit nothing).
    PartialAppBindings: Set<NodeId>
    /// Lambdas absorbed by flattening (unreachable now).
    AbsorbedLambdas: Set<NodeId>
}

/// What a closure environment slot holds.
[<RequireQualifiedAccess>]
type CaptureSlotKind =
    /// The actual environment of a separately known callable implementation.
    /// No function address, runtime type tag or legacy closure pair is stored.
    | EnvironmentView of owner: NodeId
    /// A complete rank-one memref descriptor for a captured mutable cell.
    /// Its payload type is retained; no address-to-view reconstruction occurs.
    | CellView of NativeType
    /// A complete rank-one descriptor for a buffer-backed value. Bounds and
    /// stride travel with the value rather than being reconstructed from an address.
    | ValueView of NativeType
    /// Owned aggregate bytes, never a descriptor to separately lived storage.
    | InlineValue of NativeType
    /// One word: the base address of a buffer-backed value (a record, tuple, union, lazy, seq,
    /// function value's pair) or of a mutable cell; construction extracts the base pointer first.
    | Address
    /// One word held as it arrives, such as an opaque handle.
    | Handle
    /// A string or array, decomposed into its base address and its extent: two words.
    | Decomposed
    /// A scalar at its settled slot.
    | Scalar of SettledSlot

/// One settled slot of a closure environment.
type CaptureSlot = {
    Capture: string
    Index: int
    Holds: CaptureSlotKind
    /// The byte offset after the environment's prefix.
    ByteOffset: int
    Bytes: int
    Mutable: bool
    SourceNode: NodeId option
}

/// The prefix an environment carries before its capture slots.
[<RequireQualifiedAccess>]
type ClosurePrefix =
    /// The code pointer.
    | RegularClosure
    /// A lazy thunk: the computed flag, the value at its slot, the code pointer.
    | LazyThunk of value: SettledSlot * valueBytes: int
    /// A seq generator: the state, the current value's address, the code pointer.
    | SeqGenerator

/// The settled placement of a closure's environment (Layout_As_Joint_Constraint.md §2.1, the
/// closure aggregate). Composer reads offsets and sizes here and computes none.
type ClosurePlacement = {
    Lambda: NodeId
    Prefix: ClosurePrefix
    PrefixBytes: int
    Captures: CaptureSlot list
    /// The captures alone.
    CapturesBytes: int
    /// One word for the code pointer, then the captures.
    WithCodePointerBytes: int
    /// The prefix, then the captures.
    WithPrefixBytes: int
}

/// A continuation slot retains the declaration/value identity used by Baker's
/// liveness relation and the exact representation chosen by placement.
type ContinuationSlot = {
    Source: NodeId
    ValueType: NativeType
    Field: SettledField
    Holds: CaptureSlotKind
    IsCapture: bool
}

/// Shared typed slot placement for one materialized closure environment.
/// Empty captures have a real zero-byte, alignment-one environment.
type EnvironmentLayout = {
    Owner: NodeId
    Implementation: NodeId
    Formal: NodeId
    Slots: ContinuationSlot list
    Bytes: int
    Alignment: int
    Obligations: NodeId list
}

/// One explicit lazy schema's typed storage. Each runtime formation/allocation
/// retains its own environment operand; a shared schema never shares a cache.
/// The computed bit and cached result are source declarations, and the cache
/// is uninitialized until the admitted force stores a result before publication.
type LazyLayout = {
    Owner: NodeId
    Thunk: NodeId
    Formal: NodeId
    Computed: NodeId
    Cached: NodeId
    Slots: ContinuationSlot list
    Bytes: int
    Alignment: int
    Obligations: NodeId list
}

/// This proves only the function half and layout. The environment itself is
/// always the value at the queried occurrence, including aliases/frame reads.
type KnownCallable = { Implementation: NodeId; EnvironmentOwner: NodeId }

/// The environment portion of a settled callable convention. The layout stays
/// in EnvironmentLayouts; this relation identifies its actual leading formal.
type CallableEnvironment = { Owner: NodeId; Formal: NodeId }

/// Ordinary closure storage and native code lifetime remain distinct contracts.
[<RequireQualifiedAccess>]
type CallableKind = OrdinaryFlatClosure | NativeEntry

[<RequireQualifiedAccess>]
type CallableConversion = Identity of ValueRepresentation

type CompilerOwnedCallableConvention = {
    Target: BoundaryPlatformPremise
    ParameterConversions: (int * CallableConversion) list
    ResultConversion: CallableConversion
    CodeLifetime: ProgramImageCodeLifetime
}

[<RequireQualifiedAccess>]
type CallableConvention =
    | Ordinary
    | CompilerOwnedPortable of CompilerOwnedCallableConvention

/// Source-settled receiving convention, independent of a particular implementation.
type CallableContract = {
    Identity: NodeId
    Kind: CallableKind
    Convention: CallableConvention
    ParameterTypes: TypeIdentity list
    OmittedParameters: int list
    ParameterRepresentations: (int * ValueRepresentation) list
    ResultType: TypeIdentity
    ResultRepresentation: ValueRepresentation
    EnvironmentBytes: int option
    /// Exact source-owned proof facts, never additional executable occurrences.
    SourcePremises: Map<NodeId, BoundarySourcePremise>
    Participants: Participant list
}

/// A physical boundary retains each value participant. Callable components
/// refer to that occurrence's settled carrier, so code/environment expansion
/// cannot be guessed from the source type or a different formation's layout.
[<RequireQualifiedAccess>]
type CallableValueShape = Data of NodeId | Callable of NodeId | Sequence of NodeId | Lazy of NodeId

/// One callable occurrence's settled physical boundary. Parameter identities,
/// rather than the source type's arrow count, determine native arity. SourceType
/// remains the public type; hidden formals belong only to Parameters.
/// None denotes code alone, never an invented empty environment.
type CallableCarrier = {
    Occurrence: NodeId
    Kind: CallableKind
    Formation: NodeId
    EnvironmentValue: NodeId option
    Contract: Result<NodeId, string>
    Lifetime: Participant list
    SourceType: NativeType
    Implementation: NodeId
    Parameters: (string * NativeType * NodeId) list
    ParameterShapes: CallableValueShape list
    /// Logical formals whose physical components are absent under current,
    /// source-owned unused-formal evidence. Their source types remain intact.
    OmittedParameters: Set<NodeId>
    Result: NodeId
    ResultShape: CallableValueShape
    Environment: CallableEnvironment option
}

/// A finite source dispatch retains every possible callable, rather than
/// assigning a representative implementation to a mutable read. Read identifies
/// the snapshot frontier; aliases retain that frontier after later writes.
type CallableJoin = {
    Occurrence: NodeId
    SourceType: NativeType
    Storage: NodeId
    Read: NodeId
    Alternatives: NodeId list
}

/// A complete semantic invocation retains every formal/actual participant.
/// This row is value-flow evidence, not a physical code/environment choice.
type CallableFlowCall = {
    Call: NodeId
    Implementation: NodeId
    Parameters: NodeId list
    Arguments: NodeId list
    Result: NodeId
}

/// Ordinary callable transport across formals, results and immutable aliases.
/// Unlike CallableJoin it has no mutable storage or read-snapshot frontier.
type CallableFlow = {
    Occurrence: NodeId
    SourceType: NativeType
    Alternatives: NodeId list
    Dependencies: Map<NodeId, NodeId list>
    Calls: CallableFlowCall list
}

/// Resolved declaration identity and ordinal at each nested aggregate step.
[<RequireQualifiedAccess>]
type CallableAggregatePathStep =
    | RecordField of ordinal: int
    | UnionPayload of caseOrdinal: int * payloadOrdinal: int

[<RequireQualifiedAccess>]
type CallableAggregateDeclarationDefinition =
    | RecordDef of fields: (string * TypeIdentity) list
    | UnionDef of cases: (string * (string option * TypeIdentity) list) list

/// Immutable declaration evidence: no retained checker substitution cells.
type CallableAggregateDeclarationFact = {
    Identity: NodeId
    DeclaredType: TypeIdentity
    Definition: CallableAggregateDeclarationDefinition
}

type CallableAggregateSlot = {
    Identity: NodeId
    AggregateType: TypeIdentity
    Declaration: NodeId option
    DeclarationFacts: CallableAggregateDeclarationFact list
    Path: CallableAggregatePathStep list
    SourceType: TypeIdentity
    Contract: Result<NodeId, string>
    Participants: Participant list
}

/// Logical selector bounds and source-settled physical placement are distinct.
type CallableAggregateSelector = {
    Lower: int
    UpperExclusive: int
    Storage: NodeId option
    Slot: SettledSlot option
    ByteOffset: int option
}

[<RequireQualifiedAccess>]
type CallableAggregateEnvironmentSource = EnvironmentValue | CallableEnvironmentView

type CallableAggregateEnvironmentPlacement = {
    Source: CallableAggregateEnvironmentSource
    Value: NodeId
    Owner: NodeId
    ViewBytes: int
    ByteOffset: int
    StorageBytes: int
    Alignment: int
    Adaptation: NodeId option
}

type CallableAggregateAlternative = {
    Ordinal: int
    Carrier: NodeId
    Formation: NodeId
    EnvironmentValue: NodeId option
    Contract: NodeId
    Adapter: NodeId option
    EnvironmentPlacement: CallableAggregateEnvironmentPlacement option
}

type CallableAggregateTag = {
    Constructor: NodeId
    TagRead: NodeId option
    CaseOrdinal: int
    PayloadOrdinal: int option
    Payload: NodeId option
    Participants: Participant list
}

[<RequireQualifiedAccess>]
type CallableAggregateOperation = Construct | Project | Assign | Snapshot | Transport | Result | Select

/// Exact source condition and its direct constructor children.
type CallableAggregateSelection = { Condition: NodeId; WhenTrue: NodeId; WhenFalse: NodeId }

type CallableAggregateValue = {
    Occurrence: NodeId
    Aggregate: NodeId
    Slot: NodeId
    Alternatives: CallableAggregateAlternative list
    Selector: CallableAggregateSelector option
    /// Inherited record component: ordered copy/immutable transport path to
    /// its supplying constructor, followed by the actual stored callable.
    FormationInputs: NodeId list
    Value: NodeId option
    SelectedAlternative: int option
    Operation: CallableAggregateOperation
    ResultRetirement: Result<CallableAggregateResultRetirement, string> option
    Frontier: NodeId option
    Tag: CallableAggregateTag option
    Selection: CallableAggregateSelection option
    Bytes: int
    Alignment: int
    Participants: Participant list
}

/// Current source incidence consumed by the aggregate account, not a retained graph.
type CallableAggregateSourceIncidence = {
    Node: NodeId
    Kind: SemanticKind
    Type: TypeIdentity
    Children: NodeId list
    Anchors: string list
}

[<RequireQualifiedAccess>]
type CallableSymbolName =
    | ModuleBinding of moduleName: string * name: string
    | LocalBinding of declaration: NodeId * name: string
    | RootBinding of name: string
    | Anonymous of implementation: NodeId

/// Complete source-owned zero-activation premise. Physical callable transport
/// remains governed by its receiving contract; these rows exclude execution only.
type OrdinaryInactivityProjection = {
    Implementation: NodeId
    Entry: NodeId
    Body: NodeId
    Parameters: NodeId list
    Roots: Set<NodeId>
    Excluded: Set<NodeId>
    Calls: Set<NodeId>
    /// The complete participant inventory is the map's keys, including entries
    /// with no uses. Every recorded use retains its class, role and ordinal.
    Uses: Map<NodeId, (EdgeClass * EdgeRole * int * NodeId list * NodeId) list>
    SourcePremises: Map<NodeId, BoundarySourcePremise>
}

type CallableAggregateDependencyAccount = {
    Occurrence: NodeId
    Slots: CallableAggregateSlot list
    Values: CallableAggregateValue list
    Carriers: CallableCarrier list
    Contracts: CallableContract list
    Flows: CallableFlow list
    Joins: CallableJoin list
    Participants: Participant list
    Sources: CallableAggregateSourceIncidence list
    Claims: (NodeId * ObligationInfo) list
    Symbols: (NodeId * CallableSymbolName) list
    Inactivity: (NodeId * OrdinaryInactivityProjection) list
    MemoryPolicy: ProjectMemoryPolicy option
}

/// A write updates the finite alternative discriminator and the actual
/// environment descriptor together. The discriminator is not a code address.
type MutableCallableWrite = { Site: NodeId; Destination: NodeId; Value: NodeId; Alternative: int }

/// Source-owned mutable callable protocol. Code remains a function value, never
/// a cell field. Captures name the original shared cell; this semantic protocol
/// does not itself prove its allocation or any retained environment's lifetime.
type MutableCallableStorage = {
    Binding: NodeId
    SourceType: NativeType
    Initializer: MutableCallableWrite
    Writes: MutableCallableWrite list
    Reads: Set<NodeId>
    Alternatives: NodeId list
    AlternativeCarriers: CallableCarrier list
    EnvironmentBytes: int option
    Captures: Set<NodeId>
    Borrows: Set<NodeId>
}

/// Source construction, fresh enumeration and generator access share this
/// single settled frame contract. The callable identity is separate from its
/// storage; no slot carries a function address.
type ContinuationRegion = {
    ParentOwner: NodeId
    ParentFormal: NodeId
    ChildOwner: NodeId
    Offset: int
    Bytes: int
    Alignment: int
}

type ContinuationFrame = {
    Owner: NodeId
    Generator: NodeId
    Formal: NodeId
    State: NodeId
    Current: NodeId
    Slots: ContinuationSlot list
    Bytes: int
    Alignment: int
    ScratchSlots: ContinuationSlot list
    ScratchBytes: int
    ScratchAlignment: int
    Initializers: (NodeId * NodeId) list
    ResumeStates: int list
    Obligations: NodeId list
}

/// Settled deferred async formation (A-01). The formation is a coexponential
/// carrier: captures, frame, result storage, lifetime and completion protocol
/// are settled here, apart from any activation of the computation.
type AsyncFormation = {
    Formation: NodeId
    Callable: NodeId
    Body: NodeId
    CapturedBindings: NodeId list
    ResultType: NativeType
    ResultStorage: NodeId
    Frame: NodeId
    LifetimeScope: NodeId
    CompletionProtocol: NodeId
    Obligations: NodeId list
    Participants: Participant list
}

/// Settled async activation site (A-01) referencing a distinct formation.
type AsyncActivation = {
    Site: NodeId
    Formation: NodeId
    ResultTarget: NodeId
    CompletionTarget: NodeId
    Obligations: NodeId list
    Participants: Participant list
}

/// Retention premise for a borrowed binding live across a suspension cut
/// (A-02, Farscape #220 CCS8424 RetainedUntil / CCS8425 InvalidatedBy).
type AsyncSuspensionSpanningRetention = {
    Binding: NodeId
    BackingRegion: NodeId
    RetainedUntil: NodeId
    InvalidatedBy: NodeId list
    RetirementCheck: NodeId
}

/// Settled let!/do! suspension cut (A-02): state ordinal, delimiter,
/// continuation, frame liveness and bind/resume/completion/cleanup targets.
type AsyncSuspension = {
    Site: NodeId
    Formation: NodeId
    Frame: NodeId
    StateOrdinal: int
    Delimiter: NodeId
    Continuation: NodeId
    AwaitedSource: NodeId
    LiveSlots: NodeId list
    InitializedSlots: Set<NodeId>
    BindResumeTarget: NodeId
    CompletionTarget: NodeId
    CleanupTarget: NodeId
    SpanningRetentions: AsyncSuspensionSpanningRetention list
    Obligations: NodeId list
    Participants: Participant list
}

[<RequireQualifiedAccess>]
type AsyncOrchestrationMode =
    | Parallel
    | Sequential

/// Settled Async.Parallel / Async.Sequential orchestration (A-03).
type AsyncOrchestration = {
    Site: NodeId
    Mode: AsyncOrchestrationMode
    Children: NodeId list
    WorkDependencies: (NodeId * NodeId) list
    ResultOrdering: (int * NodeId) list
    JoinCondition: NodeId
    ResultStorage: NodeId
    ResultCapacity: int
    ElementStride: int
    LifetimeScope: NodeId
    SynchronizationObligations: NodeId list
    Participants: Participant list
}

/// Settled region allocation authority and scope-exit releases (A-04).
type RegionAllocation = {
    Region: NodeId
    SpacePlacement: NodeId
    ByteExtent: int64
    Capacity: int64
    Alignment: int
    LifetimeScope: NodeId
    LifetimeDepth: int
    AllocatedValues: NodeId list
    ScopeExitPaths: NodeId list
    ScopeExitReleases: (NodeId * NodeId) list
    Obligations: NodeId list
    Participants: Participant list
}

[<RequireQualifiedAccess>]
type RegionOwnershipMode =
    | Owned
    | Borrowed

/// Settled per-call region ownership and borrowing provenance (A-05).
type RegionCallPassing = {
    Site: NodeId
    Call: NodeId
    ParameterOrdinal: int
    Region: NodeId
    Mode: RegionOwnershipMode
    AllocationProvenance: NodeId
    CallerLifetimeScope: NodeId
    CallerLifetimeDepth: int
    CalleeLifetimeScope: NodeId
    CalleeLifetimeDepth: int
    PermitCalleeRelease: bool
    CalleeReleases: NodeId list
    Obligations: NodeId list
    Participants: Participant list
}

[<RequireQualifiedAccess>]
type RegionCopyKind =
    | CopyOut
    | CopyTo

/// Settled region escape copyOut/copyTo transfer endpoint (A-06).
type RegionCopyLifetime = {
    Application: NodeId
    Implementation: NodeId
    Caller: NodeId
    Binding: NodeId
    Uses: Set<NodeId>
    Retirements: (NodeId * NodeId) list
    Space: NodeId
    Policy: ProjectMemoryPolicy
}

type RegionCopyEndpoint = {
    Site: NodeId
    Kind: RegionCopyKind
    EscapingValue: NodeId
    SourceRegion: NodeId
    SourceView: NodeId
    SourceByteExtent: int64
    SourceCapacity: int64
    SourceAlignment: int
    SourceLifetimeScope: NodeId
    SourceLifetimeDepth: int
    DestinationRegion: NodeId option
    DestinationStorage: NodeId
    DestinationByteExtent: int64
    DestinationCapacity: int64
    DestinationAlignment: int
    DestinationLifetimeScope: NodeId
    DestinationLifetimeDepth: int
    EscapeDischargeObligation: NodeId
    Returned: RegionCopyLifetime option
    Participants: Participant list
}

/// Complete source alternatives at one sequence value occurrence. This is
/// flow evidence, not permission to substitute an environment instance or an
/// admitted common physical carrier. Unknown alternatives prevent elision.
type SequenceFlow = {
    Occurrence: NodeId
    ElementType: NativeType
    IsEnumerator: bool
    Owners: Set<NodeId>
    Unknown: Set<NodeId>
}

/// One member of a source-settled sequence transport family. Every field keeps
/// its own source identity; a common byte extent does not select a generator.
type SequenceFamilyMember = {
    Generator: NodeId
    Formal: NodeId
    Signature: NativeType
    State: NodeId
    Current: NodeId option
    Slots: ContinuationSlot list
    Captures: Set<NodeId>
    Uninitialized: Set<NodeId>
    Obligations: NodeId list
}

/// A finite, connected set of exact sequence alternatives with one physical
/// invocation/current-access convention. Code and the actual environment are
/// still separate values. Empty members supply no current success premise.
type SequenceFamily = {
    Identity: NodeId
    ElementType: NativeType
    Participants: Set<NodeId>
    Members: Map<NodeId, SequenceFamilyMember>
    Bytes: int
    Alignment: int
    StateField: SettledField
    CurrentField: SettledField option
    CurrentRepresentation: (NativeType * CaptureSlotKind) option
}

/// A fresh enumeration copies representation from this exact template. Capture
/// identities can themselves retain deferred computations; copying never forces
/// them or grants source definite assignment or a successful-current premise.
type SequenceTemplateCopy = {
    Family: NodeId
    Template: NodeId
    SourceAcquisition: NodeId
    StorageSite: NodeId
    Residence: EscapeKind
    Region: ContinuationRegion option
    Bytes: int
    Alignment: int
    AddressSpace: NTUMemorySpace
    /// Exhaustive actual backing allocations for each possible constructor.
    /// The fresh destination is proved disjoint from every one of these.
    TemplateStorage: Map<NodeId, Set<NodeId>>
    /// Snapshot/deferred value identities are retained; copying cannot invoke
    /// an initializer or clone a referenced mutable cell.
    Initializers: Map<NodeId, (NodeId * NodeId) list>
    /// Owned child regions have no live interior views in the template. Their
    /// contents become meaningful only under the generator's later stores.
    UninitializedRegions: Map<NodeId, NodeId list>
    Captures: Map<NodeId, Set<NodeId>>
    Uninitialized: Map<NodeId, Set<NodeId>>
}

/// Where a union's values live on a core: a heterogeneous union in the arena, a homogeneous one
/// inline.
[<RequireQualifiedAccess>]
type UnionResidence = Arena | Inline

/// A native callback keeps a resolved declaration edge, without a closure environment.
type FunctionPointerPlan =
    | Address of symbol: string * lambda: NodeId
    | Invoke of pointer: NodeId * arguments: NodeId list * parameters: NativeType list * result: NativeType
    | ExternAddress of formation: NodeId

/// A quoted source condition's standing at its declaration dependencies.
type PredicateStatus = Established | Contradicted | Pending

type PredicateEvidence = {
    Name: string
    Declaration: NodeId
    Expression: NodeId
    Dependencies: NodeId list
    Status: PredicateStatus
    Message: string
    Source: string
}

type MmioBindingEvidence = {
    Plan: string
    Grant: string
    Register: string
    Region: string
    Mapping: string
    AddressSpace: string
    DeclarationNodes: NodeId list
    Predicates: PredicateEvidence list
    /// Platform/loader assertions. Arithmetic checks do not prove hardware.
    Premises: string list
}

type MmioAccessEvidence = {
    Operation: string
    Address: bigint
    Bits: int
    Binding: MmioBindingEvidence option
}

/// `CallableCell` is the program-long residence of one module-level mutable callable
/// binding: its discriminator cell, then the retained environment of its published
/// mutable callable storage when that contract carries one.
[<RequireQualifiedAccess>]
type ProgramStorageShape =
    | Bytes
    | Scalar of SettledSlot
    | ValueView of NativeType
    | NativeEntry of formation: NodeId
    | CallableCell of environmentBytes: int option

/// One source-owned writable object. No linker section, address or pooled
/// offset is implied: those belong to the selected backend's commitment.
type ProgramStorageEntry = {
    Identity: ProgramStorageIdentity
    SourceType: NativeType
    Shape: ProgramStorageShape
    Bytes: int
    Alignment: int
    SpaceNode: NodeId
    Space: BAREWire.Platform.MemorySpace
    Participants: Set<NodeId>
}

type ProgramStorageInventory = {
    Entries: Map<ProgramStorageIdentity, ProgramStorageEntry>
    Reservations: Map<NodeId, BAREWire.Platform.WritableReservation>
    Unresolved: Map<ProgramStorageIdentity, string>
}

module ProgramStorageInventory =
    let empty = { Entries = Map.empty; Reservations = Map.empty; Unresolved = Map.empty }

/// Source-settled physical projection of one logical call. The source retains
/// every actual and its type, including computations that remain deferred.
type OrdinaryCallProjection = {
    Implementation: NodeId
    Actuals: NodeId list
    Omitted: Set<int>
    Eager: Set<int>
}

/// Materialized before emission. Witness traversal reads these consequences;
/// use census, dependency closure and proof discharge belong to CCS/Baker.
/// Resolved source declaration identity. The witness formats this admitted name;
/// it does not recover declaration scope by following parent pointers.
[<RequireQualifiedAccess>]
type WitnessProjectionFailureKind =
    | Settlement
    | LibraryNativeInterfaceLoading
    | ForeignBufferExtent
    | ForeignBufferRetention
    | ForeignBufferExclusivity
    | ForeignBufferAbsence
    | SharedBufferLayoutInvalid
    | SharedBufferExtentInvalid
    | SharedBufferLifetimeInvalid
    | SharedBufferConflictingAccess

type WitnessProjectionFailure = {
    Kind: WitnessProjectionFailureKind
    Occurrence: NodeId option
    Reason: string
    Participants: Set<NodeId>
}

type CallableEmissionDeclaration = {
    Lookup: NodeId
    Implementation: NodeId
    Parameters: (string * NativeType * NodeId) list
    Result: NodeId
    Context: LambdaContext
    Captures: CaptureInfo list
    Name: CallableSymbolName
    /// None is an observed absence, not permission to search for another owner.
    Parent: NodeId option
    Participants: Set<NodeId>
}

type CallableEmissionCall = {
    Site: NodeId
    Implementation: NodeId
    Parameters: (string * NativeType * NodeId) list
    Arguments: NodeId list
    Result: NodeId
    SignatureData: Set<NodeId>
    Participants: Set<NodeId>
}

type CallableProgramInstance = {
    Carrier: CallableCarrier
    Allocation: NodeId option
    Participants: Set<NodeId>
}

/// Logical source comparison; no representation/ABI selection is implied.
[<RequireQualifiedAccess>]
type CallableBranchComparison = Equal | NotEqual

/// This authority includes all current reachable origin inputs, relation/capture
/// membership, and absence/uniqueness tests. Participants below are navigation;
/// they are not a complete dependency key or permission for selective reuse.
[<RequireQualifiedAccess>]
type CallableBranchScope = WholeRevision

/// An exact zero-offset constructor alternative in the final origin fixed point.
type CallableBranchAlternative = {
    Constructor: NodeId
    Tag: int
    Payloads: NodeId list
}

/// A unanimous final logical guard observation authored by Baker. Both source
/// arms remain in the graph; selection neither erases effects nor proves reachability.
type CallableBranchObservation = {
    Choice: NodeId
    Guard: NodeId
    Operator: NodeId
    Comparison: CallableBranchComparison
    TagRead: NodeId
    Subject: NodeId
    Literal: NodeId
    ExpectedTag: int
    UnionType: TypeIdentity
    TrueArm: NodeId
    FalseArm: NodeId
    SelectedArm: NodeId
    Alternatives: CallableBranchAlternative list
    /// Ordered direct observations with explicit roles; WholeRevision remains
    /// the joint authority, including transitive inputs and negative premises.
    Participants: Participant list
}

/// Conservative joint authority for callable facts. Each listed occurrence
/// depends on every observation in this revision. Empty observation inventory
/// has empty use sets. Current full source revalidation is mandatory; a new
/// origin/opaque path can invalidate a row without removing any participant ID.
type CallableBranchAuthority = {
    Scope: CallableBranchScope
    Observations: Map<NodeId, CallableBranchObservation>
    CarrierUses: Set<NodeId>
    FlowUses: Set<NodeId>
    CallUses: Set<NodeId>
}

module CallableBranchAuthority =
    let empty = {
        Scope = CallableBranchScope.WholeRevision
        Observations = Map.empty
        CarrierUses = Set.empty
        FlowUses = Set.empty
        CallUses = Set.empty
    }

/// Eager source-owned observations for passive callable witnessing. No field
/// contains an analysis callback or a deferred semantic computation. These are
/// snapshot observations; source revision/worklist authority is a separate
/// contract, and the immutable leaf emission model additionally freezes types.
type CallableEmissionProjection = {
    Branches: CallableBranchAuthority
    Contracts: Map<NodeId, CallableContract>
    Carriers: Map<NodeId, CallableCarrier>
    Joins: Map<NodeId, CallableJoin>
    Flows: Map<NodeId, CallableFlow>
    MutableStorage: Map<NodeId, MutableCallableStorage>
    AggregateSlots: Map<NodeId, CallableAggregateSlot>
    AggregateValues: Map<NodeId, CallableAggregateValue list>
    AggregateDependencies: Map<NodeId, CallableAggregateDependencyAccount>
    ValueShapes: Map<NodeId, CallableValueShape>
    SignatureData: Map<NodeId, Set<NodeId>>
    Calls: Map<NodeId, CallableEmissionCall>
    /// Only actual source instance paths appear here, not all pairs of nodes.
    Transports: Map<NodeId, Set<NodeId>>
    Declarations: Map<NodeId, CallableEmissionDeclaration>
    Symbols: Map<NodeId, CallableSymbolName>
    IntrinsicAliases: Set<NodeId>
    DirectCallees: Map<NodeId, NodeId>
    ForeignCalls: Set<NodeId>
    MutableRetentions: Set<NodeId>
    ProgramInstances: Map<NodeId, CallableProgramInstance>
    VoidCallbacks: Set<NodeId>
    VoidPointers: Set<NodeId>
    NativeEntries: Map<NodeId, string>
    FunctionBindings: Set<NodeId>
    DefinitionOnlyBindings: Set<NodeId>
    DefinitionOnlyLambdas: Set<NodeId>
    /// Physical components of each logical formal, indexed by its actual code
    /// declaration. Empty components mean source-proven omitted transport.
    /// A shared formal can occupy different positions in different occurrences.
    Arguments: Map<NodeId, Map<NodeId, int list>>
    AliasTargets: Map<NodeId, NodeId>
    TakesEnvironment: Set<NodeId>
    UnitNodes: Set<NodeId>
    ClosedData: Set<NodeId>
    Supports: Map<NodeId, Set<NodeId>>
}

module CallableEmissionProjection =
    let empty = {
        Branches = CallableBranchAuthority.empty
        Contracts = Map.empty; Carriers = Map.empty; Joins = Map.empty; Flows = Map.empty; MutableStorage = Map.empty
        AggregateSlots = Map.empty; AggregateValues = Map.empty; AggregateDependencies = Map.empty
        ValueShapes = Map.empty; SignatureData = Map.empty; Calls = Map.empty; Transports = Map.empty
        Declarations = Map.empty; Symbols = Map.empty; IntrinsicAliases = Set.empty
        DirectCallees = Map.empty; ForeignCalls = Set.empty; MutableRetentions = Set.empty
        ProgramInstances = Map.empty; VoidCallbacks = Set.empty; VoidPointers = Set.empty; NativeEntries = Map.empty
        FunctionBindings = Set.empty; DefinitionOnlyBindings = Set.empty; DefinitionOnlyLambdas = Set.empty
        Arguments = Map.empty; AliasTargets = Map.empty; TakesEnvironment = Set.empty
        UnitNodes = Set.empty; ClosedData = Set.empty; Supports = Map.empty
    }

type OrdinaryDemandProjection = {
    Parameters: Map<NodeId, Set<NodeId>>
    Calls: Map<NodeId, OrdinaryCallProjection>
    DeferredOnly: Set<NodeId>
    Inactivity: Map<NodeId, OrdinaryInactivityProjection>
}

module OrdinaryDemandProjection =
    let empty = { Parameters = Map.empty; Calls = Map.empty; DeferredOnly = Set.empty; Inactivity = Map.empty }

/// Source-validated storage contracts. These are completed values, never lazy
/// analyses or readers over a graph. Witnesses preserve the actual operands
/// against these identities and cannot reconstruct missing source authority.
type LazyWitnessContract = { Layout: LazyLayout; ElementType: NativeType; ThunkBody: NodeId }
type LazyProgramWitness = { Owner: NodeId; Allocation: NodeId }
type SequenceWitnessContract = { Flow: SequenceFlow; Family: SequenceFamily }
type SequenceProgramWitness = { Owner: NodeId; Generator: NodeId; Allocation: NodeId; Participants: Set<NodeId> }
type StartupInitializerWitness = { Module: NodeId; Binding: NodeId; Initializer: NodeId; Ordinal: int }
type StartupWitness = {
    EntryBinding: NodeId
    EntryLambda: NodeId
    SourceBinding: NodeId
    SourceLambda: NodeId
    OriginalBody: NodeId
    Spine: NodeId
    EntryCall: NodeId
    Symbol: string
    Initializers: StartupInitializerWitness list
    ValueBindings: Set<NodeId>
}
/// Source-authored artifact correspondence. Ordered role occurrences retain
/// their complete premises; these records grant no solver or execution verdict.
type EnvironmentReservationAccount = {
    Claim: NodeId
    Allocation: NodeId
    Binding: NodeId
    Initializer: NodeId
    Participants: Participant list
}
type EnvironmentFactoryResultAccount = {
    Call: NodeId
    Ordinal: int
    Factory: NodeId
    Constructor: NodeId
    Formal: NodeId
    Allocation: NodeId
    Destination: NodeId
}
type EnvironmentResidenceAccount = {
    Allocation: NodeId
    Binding: NodeId
    Owner: NodeId
    Implementation: NodeId
    Formal: NodeId
    ReservationClaim: NodeId
    AuthorityInputs: NodeId list
    BindingPath: NodeId list
    LayoutClaims: NodeId list
    DeclarationInputs: NodeId list
}
type ProgramInitializationOrderAccount = {
    Binding: NodeId
    Claim: NodeId
    Participants: Participant list
}
type StorageWitnessProjection = {
    Lazies: Map<NodeId, LazyWitnessContract>
    LazyOccurrences: Map<NodeId, NodeId>
    LazyValues: Set<NodeId>
    DefinitionOnlyThunks: Set<NodeId>
    LazyPrograms: Map<NodeId, LazyProgramWitness>
    Sequences: Map<NodeId, SequenceWitnessContract>
    SequenceCopies: Map<NodeId, SequenceTemplateCopy>
    SequencePrograms: Map<NodeId, SequenceProgramWitness>
    Startup: StartupWitness option
    SlotAuthorities: Set<NodeId>
    Requirements: Map<NodeId, RequirementWitness>
    PatternRequirements: Map<NodeId, NodeId>
    ProgramStorage: ProgramStorageInventory
    LiteralPoolAnchors: string list
    EnvironmentReservations: Map<NodeId, EnvironmentReservationAccount>
    EnvironmentFactoryResults: Map<NodeId, EnvironmentFactoryResultAccount>
    EnvironmentResidences: Map<NodeId, EnvironmentResidenceAccount>
    ProgramInitializationOrders: Map<NodeId, ProgramInitializationOrderAccount>
}

module StorageWitnessProjection =
    let empty = {
        Lazies = Map.empty; LazyOccurrences = Map.empty; LazyValues = Set.empty; DefinitionOnlyThunks = Set.empty; LazyPrograms = Map.empty
        Sequences = Map.empty; SequenceCopies = Map.empty; SequencePrograms = Map.empty
        Startup = None; SlotAuthorities = Set.empty; Requirements = Map.empty
        PatternRequirements = Map.empty; ProgramStorage = ProgramStorageInventory.empty
        LiteralPoolAnchors = []
        EnvironmentReservations = Map.empty; EnvironmentFactoryResults = Map.empty
        EnvironmentResidences = Map.empty; ProgramInitializationOrders = Map.empty
    }

type BoundaryEmissionProjection = {
    ResourceEvidence: BoundaryResourceEvidence option
    WritableBufferDeclarations: Map<NodeId, BoundaryWritableBufferDeclaration>
    WritableBufferUses: Map<NodeId * int, BoundaryWritableBufferUse>
    ReadOnlyBufferDeclarations: Map<NodeId, BoundaryReadOnlyBufferDeclaration>
    ReadOnlyBufferUses: Map<NodeId * int, BoundaryReadOnlyBufferUse>
    BorrowedResultViewDeclarations: Map<NodeId, BoundaryBorrowedResultViewDeclaration>
    BorrowedResultViewUses: Map<NodeId, BoundaryBorrowedResultViewUse>
    BufferAbsences: Map<NodeId, BoundaryBufferAbsence>
    CountedEntryArrays: Map<NodeId, BoundaryCountedEntryArray>
    SharedBufferPlacements: Map<NodeId, BoundarySharedBufferPlacementDeclaration>
    SharedBufferViewUses: Map<NodeId, BoundarySharedBufferViewUse>
    ResourceDeclarations: Map<NodeId, BoundaryResourceDeclaration>
    ResourceAccesses: Map<NodeId, BoundaryResourceAccess>
    Imports: Map<NodeId, BoundaryImport>
    Loading: BoundaryLoading option
    Entries: Map<NodeId, BoundaryEntry>
    ResultHypotheses: ForeignResultHypothesis list
    ByScope: Map<NodeId, NodeId list>
    Calls: Map<NodeId, BoundaryCall>
    CallbackInvocations: Map<NodeId, BoundaryCallbackInvocation>
    CallbackAbsences: Map<NodeId, BoundaryCallbackAbsence>
    ClosedEntries: Map<NodeId, BoundaryClosedEntry>
    ByteViews: Map<NodeId, BoundaryByteView>
    StringExtents: Map<NodeId, BoundaryStringExtent>
    IntrinsicWriteImports: Map<NodeId, IntrinsicWriteImport>
    IntrinsicWrites: Map<NodeId, IntrinsicWriteCall>
    IntrinsicWriteProofs: Map<NodeId, IntrinsicWriteProof list>
    /// Exact source declaration bindings whose bodies are placeholders, not
    /// executable ordinary function definitions.
    DeclarationLeaves: Set<NodeId>
    /// Exclusive structural declaration nodes retained for source proof. They
    /// have no executable coverage obligation and cannot justify an SSA value.
    DeclarationOnly: Set<NodeId>
    /// Link requirements come from this admitted source boundary domain.
    Links: Set<string>
}

/// Complete emission-domain facts published by their source owners. Absence is
/// distinct from a valid publication whose domain maps happen to be empty.
type NumericWitnessProjection = {
    Values: Map<NodeId, ScalarCarrier>
    ForeignResultUses: ForeignResultUse list
    Operations: Map<NodeId, NumericOperationWitness>
    OperationRequired: Set<NodeId>
    IndexTransports: Map<NodeId, NumericIndexTransport>
    Required: Set<NodeId>
    ResultSites: Set<NodeId>
    Unresolved: Map<NodeId, string>
    SourceTypes: Map<NodeId, TypeIdentity>
    Layouts: Map<TypeIdentity, SettledLayout>
    Elements: Map<NodeId, SettledSlot>
    ElementTypes: Map<TypeIdentity, SettledSlot>
    DeclaredScalars: Map<NTUKind, SettledSlot>
    OccurrenceRepresentations: Map<NodeId, Result<ValueRepresentation, string>>
    TypeRepresentations: Map<TypeIdentity, Result<ValueRepresentation, string>>
}

type MemoryWitnessProjection = {
    Operations: Map<NodeId, MemoryWitnessOperation>
    ArrayCopies: Map<NodeId, MemoryArrayCopyWitness>
    Required: Set<NodeId>
    Unresolved: Map<NodeId, string>
}

type SpatialModuleProjection = {
    Hardware: Map<NodeId, HardwareModuleWitness>
    Kernels: Map<NodeId, KernelModuleWitness>
    Required: Set<NodeId>
    MetadataOnly: Set<NodeId>
    ByScope: Map<NodeId, NodeId list>
    CodeRoots: Set<NodeId>
}

type WitnessEmissionProjection = {
    Ordinary: OrdinaryDemandProjection
    Callable: CallableEmissionProjection
    Storage: StorageWitnessProjection
    Boundary: BoundaryEmissionProjection
    Numeric: NumericWitnessProjection
    Memory: MemoryWitnessProjection
    Spatial: SpatialModuleProjection
}

[<RequireQualifiedAccess>]
type WitnessOccurrencePort = StructuralChild | ModuleDeclaration

/// Original source position within a Baker-stamped port. The extent and stamp
/// retain source membership correspondence without a dormant sibling census.
type WitnessOccurrenceBreadcrumb = {
    Parent: NodeId
    Port: WitnessOccurrencePort
    Ordinal: int
    Extent: int
    Stamp: string
}

/// Until precise source support is recorded, recheck the complete owner. This
/// account grants neither body residency nor authority under another revision.
[<RequireQualifiedAccess>]
type WitnessScopeSupportPolicy = WholePreparedOwner

type WitnessScopeSupport = { Identity: string; Policy: WitnessScopeSupportPolicy }

/// Baker's independently witnessed source domains. Unsupported shared structure
/// remains in Common; a consumer cannot split it by guessing dependencies.
[<RequireQualifiedAccess>]
type WitnessRegionKind = Common | ScalarCallable

/// Settled callable-interface boundary digest: signature TypeIdentity, parameter
/// and return ValueRepresentation, PassBy ABI, escape/arena summary, and callable
/// contract boundary. Downstream callers depend on this digest so body-only
/// callee edits cut off.
type CallableInterfaceDigest =
    | CallableInterfaceDigest of digest: string
    member this.Value =
        let (CallableInterfaceDigest v) = this
        v

module CallableInterfaceDigest =
    [<Literal>]
    let DomainPrefix = "callable-interface:"

    let value (CallableInterfaceDigest digest) = digest

/// Range-invariant semantic realization digest: region body, referenced
/// CallableInterfaceDigest values, and scoped TypeIdentity representations with
/// SourceRange line/column offsets and doc-comment trivia excluded. Governs
/// selective Baker cone saturation and Alex witnessing.
type SemanticRealizationDigest =
    | SemanticRealizationDigest of digest: string
    member this.Value =
        let (SemanticRealizationDigest v) = this
        v

module SemanticRealizationDigest =
    [<Literal>]
    let DomainPrefix = "semantic-realization:"

    let value (SemanticRealizationDigest digest) = digest

/// Canonical proof-support digest: complete obligation premises, participant
/// roles/ordinals, and closed-world platform uniqueness/absence censuses with
/// volatile elaboration IDs, process-local NodeId values, and SourceRange
/// offsets excluded. Governs gate D10 ProofReuse.
type CanonicalProofSupportDigest =
    | CanonicalProofSupportDigest of digest: string
    member this.Value =
        let (CanonicalProofSupportDigest v) = this
        v

module CanonicalProofSupportDigest =
    [<Literal>]
    let DomainPrefix = "proof-support:"

    let value (CanonicalProofSupportDigest digest) = digest

/// Canonical proof-support participant occurrence normalized away from
/// process-local NodeId and Elaboration.Id values.
[<RequireQualifiedAccess>]
type ProofSupportParticipant = {
    Address: string
    Role: ParticipantRole
    Ordinal: int
    Group: string
}

/// Closed-world domain uniqueness or absence census category contributing to
/// canonical proof support.
[<RequireQualifiedAccess>]
type ProofSupportCensusKind =
    | NumericInterface
    | PlatformLayout
    | PlatformSpace
    | BoundaryAbsence
    | DomainUniqueness

/// One canonical closed-world platform, uniqueness, or absence census dependency
/// row read by proof support.
type ProofSupportCensus = {
    Identity: string
    Kind: ProofSupportCensusKind
    Entries: Set<string>
}

/// Scope and canonical participant/census account of a region's proof support.
/// Unclassified coverage must state a nonempty reason and a nonempty canonical
/// support set; it never serializes or validates as an empty support set.
[<RequireQualifiedAccess>]
type ProofSupportCoverage =
    | Local of participants: ProofSupportParticipant list * censuses: ProofSupportCensus list
    | Shared of sharedRegions: Set<string> * participants: ProofSupportParticipant list * censuses: ProofSupportCensus list
    | Global of participants: ProofSupportParticipant list * censuses: ProofSupportCensus list
    | Unclassified of reason: string * supports: Set<string>

type WitnessRegion = {
    Identity: string
    Flavor: WitnessRegionKind
    Root: NodeId option
    Anchor: NodeId option
    /// Actual structural breadcrumbs, nearest parent first.
    Path: WitnessOccurrenceBreadcrumb list
    Members: Set<NodeId>
    /// Complete source observations underlying the bounded reuse admission.
    Supports: Set<NodeId>
    OwnerSupport: WitnessScopeSupport
    CallableInterfaceDigest: CallableInterfaceDigest
    SemanticRealizationDigest: SemanticRealizationDigest
    CanonicalProofSupportDigest: CanonicalProofSupportDigest
    ProofSupportCoverage: ProofSupportCoverage
    Dependencies: Set<string>
}

type WitnessSegmentation = { Version: int; Regions: WitnessRegion list }

[<RequireQualifiedAccess>]
type WitnessChildTraversal =
    | SourceLive of NodeId
    | SourceOmitted of WitnessScopeSupport * NodeId

type WitnessChildDisposition = { Ordinal: int; Traversal: WitnessChildTraversal }

[<RequireQualifiedAccess>]
type WitnessBindingClass = Formal | ImmutableValue | MutableCell

/// A variable use reads this settled classification rather than demanding its
/// declaration body. Slot intent and physical authority remain distinct facts.
type WitnessBindingUseContract = {
    Binding: NodeId
    Name: string
    Class: WitnessBindingClass
    IsProgramSlotIntent: bool
    HasProgramSlotAuthority: bool
    IsFunctionBinding: bool
    IsCallableDeclaration: bool
    IsPartialApplication: bool
}

[<RequireQualifiedAccess>]
type WitnessEntryReason = ExecutableRoot | DetachedDefinition | BoundaryScope | SpatialRoot

type WitnessSourceEntry = {
    Focus: NodeId
    Reason: WitnessEntryReason
    Context: WitnessOccurrenceBreadcrumb list
}

/// Lexical containers establish positional context without becoming live
/// bodies. Each port carries its original source extent and membership stamp.
type WitnessSourcePortAccount = {
    Extent: int
    Stamp: string
    /// Only authorized positions, retaining original ordinals and identities.
    Positions: Map<int, NodeId>
}

type WitnessSourceContextHeader = {
    Identity: NodeId
    Name: string
    Ports: Map<WitnessOccurrencePort, WitnessSourcePortAccount>
}

[<NoComparison; NoEquality>]
type WitnessLiveOccurrence = {
    Body: SemanticNode
    Children: WitnessChildDisposition list
    /// Actual paths, nearest parent first. A DAG occurrence keeps each path;
    /// an empty path denotes a source-plan root, not an executable entry point.
    Contexts: WitnessOccurrenceBreadcrumb list list
}

/// A Baker-authored live body inventory, not a filtered SemanticGraph/Revision.
/// Identity candidates below grant no settled boundary or lookup authority.
[<NoComparison; NoEquality>]
type WitnessLiveScopePlan = {
    Occurrences: Map<NodeId, WitnessLiveOccurrence>
    Entries: WitnessSourceEntry list
    ContextHeaders: Map<NodeId, WitnessSourceContextHeader>
    Ports: Map<NodeId * WitnessOccurrencePort, WitnessSourcePortAccount>
    /// Complete actual contexts for bodies and the headers anchoring them.
    Contexts: Map<NodeId, WitnessOccurrenceBreadcrumb list list>
    BindingUses: Map<NodeId, WitnessBindingUseContract>
    ContextIdentities: Set<NodeId>
    InterfaceIdentityCandidates: Set<NodeId>
    HistoricalIdentities: Set<NodeId>
    Support: WitnessScopeSupport
}

/// Baker's complete current dispatch inventory. This is not a proof-support
/// completeness certificate and grants no authority to reuse a solver result.
type ProofDispatchPlan = {
    Required: (NodeId * ObligationInfo) list
    Constrains: Hyperedge list
    SourceGroups: Map<NodeId, NodeId list list>
    Query: Result<string, (NodeId * string list) list>
}

/// Native source rows settled by Baker before passive PSG publication.
type WitnessBorrowedViewLayout = {
    Schema: string
    ElementBits: int
    Range: ValueRange
    Alignment: int
    Access: string
}

type WitnessBorrowedViewOperation = {
    Site: NodeId
    Operation: string
    View: NodeId
    Arguments: NodeId list
    Layout: Result<WitnessBorrowedViewLayout, string>
    Span: Result<MappedSpanModel, string>
}

type WitnessMmioOperation = { Site: NodeId; Operation: string; Arguments: NodeId list }

type WitnessForeignStorage = {
    BorrowedViews: Map<NodeId, WitnessBorrowedViewOperation>
    Mmio: Map<NodeId, WitnessMmioOperation>
    MappedCalls: Set<NodeId>
}

type WitnessEagerDemandRelation = {
    Sources: NodeId list
    Ordinal: int
    Frontier: EagerFrontier option
    IsDemand: bool
}

type WitnessExplicitDemand = {
    Operands: Map<NodeId, NodeId>
    Relations: Map<NodeId, WitnessEagerDemandRelation list>
}

/// Complete owner preparation, not a source-selected transport scope. Layout
/// errors remain explicit rows; publication supplies neither premises nor repair.
type WitnessPreparedRows = {
    Foreign: WitnessForeignStorage
    Demand: WitnessExplicitDemand
    Edges: Hyperedge list
}

/// A source string's view into the BAREWire-owned static byte pool.
type StaticStringEntry = {
    NodeIds: NodeId list
    Content: string
    Offset: int
    Length: int
    StorageLength: int
}

/// One immutable allocation plan shared by obligations and native emission.
/// Offsets are pool-relative; the linker assigns its aligned absolute origin.
type StaticStringPool = {
    Symbol: string
    Bytes: byte list
    Alignment: int
    Size: int
    UsedSize: int
    Entries: StaticStringEntry list
    SpaceName: string
    Capacity: int64
    SpaceAlignment: int
    Granularity: int
    DeclarationNode: NodeId
}

[<RequireQualifiedAccess>]
type LiteralStorage =
    | Materialized of entry: int
    | NotMaterialized of premise: StoragePremise

/// Selected source-owned facts for passive witnessing. Analysis and preparation
/// products have no place in this record, and no field authorizes a node body.
type WitnessLiveCodata = {
    WitnessSegmentation: WitnessSegmentation option
    Escapes: Map<NodeId, EscapeKind>
    Curry: CurryInfo
    Meets: Map<NodeId, Meet list>
    ReturnMeets: Map<NodeId, Meet>
    Closures: Map<NodeId, ClosurePlacement>
    EnvironmentLayouts: Map<NodeId, EnvironmentLayout>
    EnvironmentDestinations: Map<NodeId, NodeId>
    EnvironmentOrigins: Map<NodeId, NodeId>
    LazyLayouts: Map<NodeId, LazyLayout>
    LazyOrigins: Map<NodeId, NodeId>
    LazyDestinations: Map<NodeId, NodeId>
    KnownCallables: Map<NodeId, KnownCallable>
    CallableContracts: Map<NodeId, CallableContract>
    CallableCarriers: Map<NodeId, CallableCarrier>
    CallableJoins: Map<NodeId, CallableJoin>
    CallableFlows: Map<NodeId, CallableFlow>
    CallableAggregateSlots: Map<NodeId, CallableAggregateSlot>
    CallableAggregateValues: Map<NodeId, CallableAggregateValue list>
    CallableAggregateDependencies: Map<NodeId, CallableAggregateDependencyAccount>
    CallableBranches: CallableBranchAuthority
    MutableCallableStorage: Map<NodeId, MutableCallableStorage>
    ContinuationFrames: Map<NodeId, ContinuationFrame>
    SequenceOrigins: Map<NodeId, NodeId>
    SequenceFlows: Map<NodeId, SequenceFlow>
    SequenceFamilies: Map<NodeId, SequenceFamily>
    SequenceTemplateCopies: Map<NodeId, SequenceTemplateCopy>
    ContinuationStorage: Map<NodeId, NodeId>
    ContinuationRegions: Map<NodeId, ContinuationRegion>
    AsyncFormations: Map<NodeId, AsyncFormation>
    AsyncActivations: Map<NodeId, AsyncActivation>
    AsyncSuspensions: Map<NodeId, AsyncSuspension>
    AsyncOrchestrations: Map<NodeId, AsyncOrchestration>
    RegionAllocations: Map<NodeId, RegionAllocation>
    RegionCallPassings: Map<NodeId, RegionCallPassing>
    RegionCopyEndpoints: Map<NodeId, RegionCopyEndpoint>
    SequenceInitializers: Map<NodeId, (NodeId * NodeId) list>
    SequenceDestinations: Map<NodeId, NodeId>
    SequenceCurrentReads: Set<NodeId>
    Pins: PinMapping option
    DeclarationRootLambdas: Map<NodeId, DeclRoot>
    FunctionPointers: Map<NodeId, FunctionPointerPlan>
    Mmio: Map<NodeId, MmioAccessEvidence>
    ProgramStorage: ProgramStorageInventory
}

/// The complete source-selected fact account. References preserve complete row
/// premises, but never promote support or historical identities into bodies.
type WitnessLiveRows = {
    FactIdentities: Set<NodeId>
    TypeIdentities: Set<TypeIdentity>
    Codata: WitnessLiveCodata
    Emission: WitnessEmissionProjection
    Foreign: WitnessForeignStorage
    Demand: WitnessExplicitDemand
    Edges: Hyperedge list
    DeclarationRoots: (NodeId * DeclRoot) list
    ModuleClassifications: Map<NodeId, ModuleClassification>
    StaticStringPool: StaticStringPool option
    LiteralStorage: Map<NodeId, LiteralStorage>
}

/// Baker's frozen leaf tables. No checker type, lazy computation, native graph,
/// revision value or source callback can enter this publication account.
[<NoComparison; NoEquality>]
type WitnessPublishedRows = {
    SourcePlatform: PlatformContext
    Nodes: Map<Fidelity.PSG.NodeId, Fidelity.PSG.SemanticNode>
    SourceReadings: Fidelity.PSG.WitnessSourceReadings
    Edges: Fidelity.PSG.Hyperedge list
    DeclarationRoots: (Fidelity.PSG.NodeId * Fidelity.PSG.DeclRoot) list
    ModuleClassifications: Map<Fidelity.PSG.NodeId, Fidelity.PSG.ModuleClassification>
    Platform: Fidelity.PSG.PlatformWidths
    StaticStringPool: Fidelity.PSG.StaticStringPool option
    LiteralStorage: Map<Fidelity.PSG.NodeId, Fidelity.PSG.LiteralStorage>
    Codata: Fidelity.PSG.Codata
    Emission: Fidelity.PSG.WitnessEmissionProjection
    Foreign: Fidelity.PSG.ForeignStorageProjection
    Demand: Fidelity.PSG.ExplicitDemandProjection
    Obligations: Fidelity.PSG.ObligationInfo list
    CurrentClaims: Map<Fidelity.PSG.NodeId, Fidelity.PSG.ObligationInfo>
    ObligationSources: Map<Fidelity.PSG.NodeId, Fidelity.PSG.NodeId list list>
    ObligationQuery: string
}

[<Struct>]
type SSAId =
    | SSAId of node: int * ordinal: int
    member this.Node = let (SSAId(n, _)) = this in n
    member this.Ordinal = let (SSAId(_, k)) = this in k

type SSAAssignmentPlan =
    { Assignments: Map<NodeId, SSAId list>
      NodeHighWater: int
      NodeRemap: Map<NodeId, NodeId>
      RetainedNodes: Set<NodeId>
      ReassignedNodes: Set<NodeId> }

/// The codata the graph carries for emission, settled once at the end of saturation.
type Codata = {
    Escapes: Map<NodeId, EscapeKind>
    Curry: CurryInfo
    /// Per consumer node, its meets in operand order.
    Meets: Map<NodeId, Meet list>
    /// Per lambda, the meet of its body's last value to the body's width.
    ReturnMeets: Map<NodeId, Meet>
    Closures: Map<NodeId, ClosurePlacement>
    EnvironmentLayouts: Map<NodeId, EnvironmentLayout>
    EnvironmentDestinations: Map<NodeId, NodeId>
    EnvironmentOrigins: Map<NodeId, NodeId>
    LazyLayouts: Map<NodeId, LazyLayout>
    /// Schema origin only, never equality of actual lazy instances.
    LazyOrigins: Map<NodeId, NodeId>
    LazyDestinations: Map<NodeId, NodeId>
    KnownCallables: Map<NodeId, KnownCallable>
    CallableContracts: Map<NodeId, CallableContract>
    CallableCarriers: Map<NodeId, CallableCarrier>
    CallableJoins: Map<NodeId, CallableJoin>
    CallableFlows: Map<NodeId, CallableFlow>
    CallableAggregateSlots: Map<NodeId, CallableAggregateSlot>
    CallableAggregateValues: Map<NodeId, CallableAggregateValue list>
    CallableAggregateDependencies: Map<NodeId, CallableAggregateDependencyAccount>
    CallableBranches: CallableBranchAuthority
    MutableCallableStorage: Map<NodeId, MutableCallableStorage>
    OrdinaryDemand: OrdinaryDemandProjection
    WitnessEmission: WitnessEmissionProjection option
    WitnessSegmentation: WitnessSegmentation option
    WitnessLiveScope: WitnessLiveScopePlan option
    ProofDispatch: ProofDispatchPlan option
    WitnessPreparedRows: WitnessPreparedRows option
    WitnessLiveRows: WitnessLiveRows option
    WitnessPublishedRows: WitnessPublishedRows option
    SSAAssignment: SSAAssignmentPlan option
    ContinuationFrames: Map<NodeId, ContinuationFrame>
    /// A unique sequence constructor at a use, established in Baker. This
    /// evidence permits elision of the known function half of (fn, env).
    SequenceOrigins: Map<NodeId, NodeId>
    /// Complete alternatives survive even when no unique origin can be elided.
    SequenceFlows: Map<NodeId, SequenceFlow>
    SequenceFamilies: Map<NodeId, SequenceFamily>
    SequenceTemplateCopies: Map<NodeId, SequenceTemplateCopy>
    /// Transient activation allocation/reference -> owning continuation.
    ContinuationStorage: Map<NodeId, NodeId>
    /// Exact allocation occurrence -> owned byte region within a parent frame.
    ContinuationRegions: Map<NodeId, ContinuationRegion>
    /// Settled A-01..A-06 async continuation and region ownership rows.
    AsyncFormations: Map<NodeId, AsyncFormation>
    AsyncActivations: Map<NodeId, AsyncActivation>
    AsyncSuspensions: Map<NodeId, AsyncSuspension>
    AsyncOrchestrations: Map<NodeId, AsyncOrchestration>
    RegionAllocations: Map<NodeId, RegionAllocation>
    RegionCallPassings: Map<NodeId, RegionCallPassing>
    RegionCopyEndpoints: Map<NodeId, RegionCopyEndpoint>
    SequenceInitializers: Map<NodeId, (NodeId * NodeId) list>
    /// Caller-owned destination for a known sequence factory constructor.
    SequenceDestinations: Map<NodeId, NodeId>
    SequenceCurrentReads: Set<NodeId>
    Pins: PinMapping option
    /// The lambda of each declaration root, with the root's flavour.
    DeclarationRootLambdas: Map<NodeId, DeclRoot>
    FunctionPointers: Map<NodeId, FunctionPointerPlan>
    Mmio: Map<NodeId, MmioAccessEvidence>
    ProgramStorage: ProgramStorageInventory
    EnvironmentReservations: Map<NodeId, EnvironmentReservationAccount>
    EnvironmentFactoryResults: Map<NodeId, EnvironmentFactoryResultAccount>
    EnvironmentResidences: Map<NodeId, EnvironmentResidenceAccount>
    ProgramInitializationOrders: Map<NodeId, ProgramInitializationOrderAccount>
}
with
    member this.CallableEmission =
        match this.WitnessEmission with
        | Some facts -> facts.Callable
        | None -> invalidOp "Callable witnessing requires source-published codata."
    member this.StorageWitness =
        match this.WitnessEmission with
        | Some facts -> facts.Storage
        | None -> invalidOp "Storage witnessing requires source-published codata."

module Codata =
    let empty : Codata = {
        EnvironmentReservations = Map.empty; EnvironmentFactoryResults = Map.empty
        EnvironmentResidences = Map.empty; ProgramInitializationOrders = Map.empty
        Escapes = Map.empty
        Curry = { PartialApplications = Map.empty; SaturatedCalls = Map.empty; PartialAppBindings = Set.empty; AbsorbedLambdas = Set.empty }
        Meets = Map.empty
        ReturnMeets = Map.empty
        Closures = Map.empty
        EnvironmentLayouts = Map.empty
        EnvironmentDestinations = Map.empty
        EnvironmentOrigins = Map.empty
        LazyLayouts = Map.empty
        LazyOrigins = Map.empty
        LazyDestinations = Map.empty
        KnownCallables = Map.empty
        CallableContracts = Map.empty
        CallableCarriers = Map.empty
        CallableJoins = Map.empty
        CallableFlows = Map.empty
        CallableAggregateSlots = Map.empty
        CallableAggregateValues = Map.empty
        CallableAggregateDependencies = Map.empty
        CallableBranches = CallableBranchAuthority.empty
        MutableCallableStorage = Map.empty
        OrdinaryDemand = OrdinaryDemandProjection.empty
        WitnessEmission = None
        WitnessSegmentation = None
        WitnessLiveScope = None
        ProofDispatch = None
        WitnessPreparedRows = None
        WitnessLiveRows = None
        WitnessPublishedRows = None
        SSAAssignment = None
        ContinuationFrames = Map.empty
        SequenceOrigins = Map.empty
        SequenceFlows = Map.empty
        SequenceFamilies = Map.empty
        SequenceTemplateCopies = Map.empty
        ContinuationStorage = Map.empty
        ContinuationRegions = Map.empty
        AsyncFormations = Map.empty
        AsyncActivations = Map.empty
        AsyncSuspensions = Map.empty
        AsyncOrchestrations = Map.empty
        RegionAllocations = Map.empty
        RegionCallPassings = Map.empty
        RegionCopyEndpoints = Map.empty
        SequenceInitializers = Map.empty
        SequenceDestinations = Map.empty
        SequenceCurrentReads = Set.empty
        Pins = None
        DeclarationRootLambdas = Map.empty
        FunctionPointers = Map.empty
        Mmio = Map.empty
        ProgramStorage = ProgramStorageInventory.empty
    }

/// The complete semantic graph output
[<NoComparison; NoEquality>]
type SemanticGraph = {
    Nodes: Map<NodeId, SemanticNode>
    DeclarationRoots: (NodeId * DeclRoot) list
    Modules: Map<ModulePath, NodeId list>
    Types: Lazy<Map<string, NodeId>>
    Platform: PlatformContext option
    ModuleClassifications: Lazy<Map<NodeId, ModuleClassification>>
    /// Per record type, per field: the join of the field's range over every reachable
    /// construction of that type (Dimensional_Range_Design.md §3.3: a record's field widths are
    /// one settled fact on the graph, the `hw.struct` of a module signature). Keyed by the type
    /// constructor's name; every integer field of every record type definition has an entry, the
    /// empty range where nothing reachable constructs it. Filled by RangeAnalysis.
    FieldRanges: Lazy<Map<NominalTypeIdentity, Map<string, ValueRange>>>
    /// Per array element type, the join of every value the program stores into an array of that
    /// element type (an array literal's elements, an indexer or `Array.set` assignment, the seed of
    /// `Array.create`, the zero of `Array.zeroCreate`, the result of `Array.init`'s function; a
    /// width-named element carrier met with its declared range): the range an element read has
    /// (Dimensional_Range_Design.md §3.3, CS-11). Type-level and sound: one range per element type
    /// over the whole program, coarse where two arrays of one type hold different ranges. Keyed by
    /// the element type's rendered form; a type nothing reachable stores into has no entry, and a
    /// read of it is unobservable. Filled by RangeAnalysis.
    ElementRanges: Lazy<Map<TypeIdentity, ValueRange>>
    /// Per aggregate type, its settled layout (Dimensional_Range_Design.md §3.3, ruling 2): every
    /// reachable non-generic record and union keyed by the type constructor's name (as
    /// `FieldRanges`), each generic record instance by RecordInstances.layoutKey,
    /// every reachable tuple, option and Result type keyed by its rendered form (as
    /// `ElementRanges`). Filled by Placement after RangeAnalysis; defaulted empty at every graph
    /// construction. The CPU leg reads a field's representation, offset and size here and computes
    /// none of them.
    Layouts: Lazy<Map<TypeIdentity, SettledLayout>>
    /// BAREWire static storage placement, settled after range/aggregate placement.
    StaticStringPool: StaticStringPool option
    /// Per reachable string literal, whether its storage was materialized in
    /// `StaticStringPool`. Settled with the pool and travels with it.
    LiteralStorage: Map<NodeId, LiteralStorage>
    /// Per escaping lambda (Dimensional_Range_Design.md ruling 1; CS-11 slice 1): the reason it
    /// escapes as a value, keyed by the Lambda node. A lambda here has its parameters and its
    /// result at the declared Register width, the value-call boundary (§4.1's second row);
    /// `RangeAnalysis.escapes` reads it. Filled by RangeAnalysis.run; defaulted empty.
    Escaping: Lazy<Map<NodeId, string>>
    /// The codata emission reads (Codata): settled at the end of saturation, after the range
    /// pass and placement; defaulted empty at every construction.
    Codata: Lazy<Codata>
    /// F -- the relations enrichment mints explicitly, including joint
    /// obligations, evaluation, suspension and residence. Kind-derived structural and
    /// reference edges are projected on demand by `kindEdges` and are not
    /// duplicated here merely to support the structural traversal.
    /// The emission traversal never queries this set (PHG paper 2.4).
    Edges: Hyperedge list
    /// Source-owned transport provenance for the exact prepared input roots.
    /// This does not freeze checker cells or authorize an accepted revision.
    WitnessProvenance: WitnessProvenance option
    /// Source-owned finite-sequence proof transfer across continuation rewriting.
    SequenceRangeProvenance: SequenceRangeAuthority option
    /// RangeAnalysis-issued invocation facts with their exact source premises.
    RangeContextFacts: RangeContextFacts option
}

/// The retained source roots have no provenance of their own. Only the source
/// assembly can construct this evidence; witnesses validate it passively.
and [<NoComparison; NoEquality>] WitnessProvenance = internal {
    PreparedRoots: SemanticGraph
}
