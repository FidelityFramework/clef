module ClefCompilerService.CompilerTypes

open System
open System.Runtime.InteropServices
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgRevision

/// Diagnostic severity aligned with Clef.Compiler.PSGSaturation.SemanticGraph.Diagnostics.
module CompilerSeverity =
    let [<Literal>] Info    = 0uy
    let [<Literal>] Warning = 1uy
    let [<Literal>] Error   = 2uy

/// Complete CCS-aligned compiler diagnostic codes (syntax + NTU + measures + ranges + SRTP).
module CompilerDiagCode =
    let [<Literal>] TypeMismatch          = 1     // CCS0001: Type mismatch (classic)
    let [<Literal>] SyntaxError           = 10    // CCS0010: Syntax error
    let [<Literal>] UndefinedIdent        = 39    // CCS0039: Undefined value/type/module/field
    let [<Literal>] OperatorMismatch      = 43    // CCS0043: Operator type mismatch
    let [<Literal>] OffsideIndentation    = 58    // CCS0058: Indentation error
    let [<Literal>] TightApplication      = 597   // CCS0597: Successive args need space or tuple
    let [<Literal>] NotNumeric            = 8000  // CCS8000: Operand is not numeric
    let [<Literal>] ConversionNotNumeric  = 8002  // CCS8002: Conversion source is not numeric
    let [<Literal>] NtuTypeMismatch       = 8003  // CCS8003: NTU unification type mismatch
    let [<Literal>] ArityMismatch         = 8004  // CCS8004: Function/constructor arity mismatch
    let [<Literal>] InfiniteType          = 8005  // CCS8005: Occurs-check infinite type
    let [<Literal>] TupleMismatch         = 8006  // CCS8006: Tuple length/kind mismatch
    let [<Literal>] ByrefMismatch         = 8007  // CCS8007: Byref/inref kind mismatch
    let [<Literal>] NullLiteralForbidden  = 8010  // CCS8010: Null literal disallowed (Clef is null-free)
    let [<Literal>] UnresolvedMeasure     = 8045  // CCS8045: Unresolved measure
    let [<Literal>] RangeOverflow         = 8011  // CCS8011: Integer range coeffect overflow / unobservable range
    let [<Literal>] CoverageFailure       = 8012  // CCS8012: Numeric representation coverage failure (R_cov = ∅)
    let [<Literal>] LiteralSuffixForbidden = 8018 // CCS8018: Width-bearing numeric literal suffix forbidden (pure NTU)
    let [<Literal>] AccessWriteToReadOnly = 8020  // CCS8020: Cannot write to ReadOnly storage, view, projection, or register
    let [<Literal>] AccessReadFromWriteOnly = 8021 // CCS8021: Cannot read from WriteOnly storage, location, or register
    let [<Literal>] AccessKindWidening    = 8022  // CCS8022: Access kind widening or incompatible permission at boundary
    let [<Literal>] RegionUnavailableOnTarget = 8030 // CCS8030: Region/storage construct unavailable OR supervised RPC timeout notice
    let [<Literal>] RegionLifetimeEscape  = 8031  // CCS8031: View/region lifetime escape OR feasible synchronous RPC wait cycle
    let [<Literal>] RpcPriorityContradicted = 8032 // CCS8032: Explicit RpcPriority ordering obligation contradicted or unproved
    let [<Literal>] RpcBadSupervisedTimeout = 8033 // CCS8033: SupervisedRpc timeoutMs must be a positive integer
    let [<Literal>] MeasureMismatch       = 8040  // CCS8040: Measure dimension mismatch
    let [<Literal>] MeasureNoIntSolution  = 8041  // CCS8041: No integer measure solution
    let [<Literal>] MeasureNotInScope     = 8042  // CCS8042: Undeclared measure name
    let [<Literal>] CyclicMeasure         = 8043  // CCS8043: Cyclic measure abbreviation
    let [<Literal>] MeasureVarInLiteral   = 8044  // CCS8044: Measure variable on numeric literal
    let [<Literal>] MeasureExpOutOfRange  = 8048  // CCS8048: Rational or out-of-range measure exponent
    let [<Literal>] UnusedPlatformKey     = 8205  // CCS8205: Retired platform key
    let [<Literal>] InvalidPlatformWidth  = 8206  // CCS8206: Undeclared or invalid Register/Pointer bits
    let [<Literal>] InvalidAbiWidth       = 8207  // CCS8207: Extern ABI width <= 0 or malformed
    let [<Literal>] ExternDescriptorMismatch = 8208 // CCS8208: Extern boundary contract mismatch
    let [<Literal>] BoundaryContractViolation = 8209 // CCS8209: Boundary contract or platform predicate declaration malformed
    let [<Literal>] MmioAccessNotEstablished  = 8210 // CCS8210: Static MMIO access missing, false, or pending predicate/grant evidence
    let [<Literal>] ExceptionSyntaxDisallowed = 8300 // CCS8300: Exception-style error handling disallowed in native Clef
    let [<Literal>] ObligationCounterexampleSat = 8350 // CCS8350: Decidable obligation solver counterexample (sat) traps in front end
    let [<Literal>] UnsupportedSigFile    = 8401  // CCS8401: Signature file check unsupported
    let [<Literal>] FnPtrRequiresTopLevel = 8420  // CCS8420: FnPtr.ofFunction requires a closed top-level function
    let [<Literal>] OwnedHandleLeakOrDoubleFree = 8424 // CCS8424: Owned foreign handle leaked, double-released, or released on None
    let [<Literal>] BorrowedViewInvalidated = 8425 // CCS8425: Borrowed foreign view read after invalidator or owner release
    let [<Literal>] ReactiveStaticCycle   = 8430  // CCS8430: Static circular dependency in Ranvier reactive Incremental/Memo graph
    let [<Literal>] JsBoundaryGradeViolation = 8440 // CCS8440: Grade-0 pure Clef function transitively contacts foreign JsValue/JsRef
    let [<Literal>] JsForeignOperationForbidden = 8441 // CCS8441: Direct operation or implicit subsumption on JsValue/JsRef forbidden
    let [<Literal>] DurabilityCapabilityMissing = 8450 // CCS8450: Target lacks required non-volatile/atomic/sealing durability capability
    let [<Literal>] StorageEnvelopeExhausted = 8451 // CCS8451: Provisioned MBS/NSS fixed-slot envelope exhausted
    let [<Literal>] SignatureConformanceError = 8460 // CCS8460: Module implementation does not conform to its inline signature
    let [<Literal>] AbstractTypeOpaqueViolation = 8461 // CCS8461: Client attempted to access concealed fields/constructors of an abstract signature type
    let [<Literal>] SchedulerApiForbidden = 8465 // CCS8465: User code SHALL NOT address the Ariel scheduler API directly (scheduler-contract.md §1)
    let [<Literal>] FractionalShareWriteForbidden = 8470 // CCS8470: Mutation or disposal attempted while holding fractional share 0 < pi < 1
    let [<Literal>] FractionalShareLeakOrImbalance = 8471 // CCS8471: Fractional shares failed to recombine to 1 or resource escaped use/use! scope
    let [<Literal>] WriteOnlySplitForbidden = 8472 // CCS8472: Cannot fractionally split a WriteOnly capability without disjoint sub-slicing
    let [<Literal>] SequentialLaneConstraintViolation = 8473 // CCS8473: Parallel-lane region contains sequential-lane anchor or conflicting mutable alias
    let [<Literal>] LinearInverseMultiplicityError = 8475 // CCS8475: Neg<'A> or Frac<'A> binding dropped (0) or duplicated (>1)
    let [<Literal>] UncancelledNegativeResidual = 8476 // CCS8476: Uncancelled Neg<'A> or Frac<'A> escaped closed boundary
    let [<Literal>] FractionalValueDischargeUnsat = 8477 // CCS8477: Frac.discharge value equality proved unsatisfiable (front-end sat trap)
    let [<Literal>] NumericalReversalUnwitnessed = 8478 // CCS8478: Neg.adjoint applied to lossy floating-point/posit rounding without exactness witness
    let [<Literal>] ContractImpureExpr          = 8480 // CCS8480: Side-effecting or impure expression inside contract clause
    let [<Literal>] ContractUndefinedExpr       = 8481 // CCS8481: Unguarded partial operation (div/rem/index) in contract clause
    let [<Literal>] ContractRefuted             = 8482 // CCS8482: Contract predicate statically refuted (SMT sat / const false)
    let [<Literal>] ContractUnsettled           = 8483 // CCS8483: Contract predicate could not be discharged statically (add check/prove/require)
    let [<Literal>] ContractInvalidPlacement    = 8484 // CCS8484: Contract clause, Contract.old, or terminal check ... else in invalid position
    let [<Literal>] ErasedContractAtRuntime     = 8485 // CCS8485: Named require/prove declaration referenced from ordinary runtime code
    let [<Literal>] LemmaMissingDecreases       = 8486 // CCS8486: Recursive prove rec lemma missing mandatory decreases measure
    let [<Literal>] DecreasesNotWellFounded     = 8487 // CCS8487: Decreases measure not provably >= 0 and strictly decreasing
    let [<Literal>] WidthNamedTypeForbidden = 8706 // CCS8706: Width-named numeric type or conversion forbidden (pure NTU)
    let [<Literal>] UnresolvedSrtp        = 8711  // CCS8711: Unresolved SRTP / member constraint
    let [<Literal>] GradeParityMismatch   = 9620  // CLEF9620: Geometric algebra parity constraint mismatch (exact)
    let [<Literal>] GradeSupportExceeded  = 9621  // CLEF9621: Required blade support exceeded by inferred support
    let [<Literal>] GradeNegativeResidual = 9622  // CLEF9622: Formal negative grade failed to cancel before elaboration
    let [<Literal>] GradeSupportUnresolvable = 9624 // CLEF9624: Unresolvable blade support (never defaults to full support)
    let [<Literal>] GradeSupportWiderAdvisory = 9625 // CLEF9625: Declared support wider than derived support (advisory)

/// Source file ownership tier within a multi-file project compilation.
module FileOwnership =
    let [<Literal>] Owned    = 0uy
    let [<Literal>] Library  = 1uy
    let [<Literal>] Platform = 2uy

/// Compact 16-byte compiler diagnostic struct (zero string allocation on clean compiles!).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type CompilerDiag =
    val Code: int
    val FileIndex: int
    val NodeId: int
    val SeverityAndAux: int // bits 0..7: Severity, bits 8..31: TokIdx or ExpectedKind
    new(code: int, severity: byte, fileIndex: int, nodeId: int, aux: int) =
        { Code = code
          FileIndex = fileIndex
          NodeId = nodeId
          SeverityAndAux = int severity ||| (aux <<< 8) }
    member inline this.Severity : byte = byte (this.SeverityAndAux &&& 0xFF)
    member inline this.Aux : int = this.SeverityAndAux >>> 8

/// Target hardware substrate aligned with Clef.Compiler.Project.TargetPlatform.
[<Struct>]
type TargetSubstrate =
    | Cpu
    | Fpga
    | Gpu
    | Npu
    | Mcu
    | Library
    | Jsir

/// NTU platform width profile (Register and Pointer bit widths; never invented when invalid).
[<Struct>]
type PlatformProfile =
    val PlatformId: string
    val Substrate: TargetSubstrate
    val RegisterBits: int
    val PointerBits: int
    new(platformId, substrate, registerBits, pointerBits) =
        { PlatformId = platformId
          Substrate = substrate
          RegisterBits = registerBits
          PointerBits = pointerBits }
    static member Default64 = PlatformProfile("x86_64", TargetSubstrate.Cpu, 64, 64)
    static member Mcu32 = PlatformProfile("cortex-m", TargetSubstrate.Mcu, 32, 32)
    static member Jsir = PlatformProfile("jsir", TargetSubstrate.Jsir, 64, 64)
    static member Gpu = PlatformProfile("gpu-mlir", TargetSubstrate.Gpu, 64, 64)
    static member Fpga = PlatformProfile("circt-hw", TargetSubstrate.Fpga, 32, 32)
    member inline this.IsValid : bool =
        this.RegisterBits > 0 && this.RegisterBits % 8 = 0 &&
        this.PointerBits > 0 && this.PointerBits % 8 = 0

/// A single UTF-8 source unit submitted to ClefCompilerService.
[<Struct>]
type SourceUnit =
    val FileName: string
    val Bytes: byte[]
    val IsSignature: bool
    val Ownership: byte
    new(fileName, bytes, isSignature) =
        { FileName = fileName; Bytes = bytes; IsSignature = isSignature; Ownership = FileOwnership.Owned }
    new(fileName, bytes, isSignature, ownership) =
        { FileName = fileName; Bytes = bytes; IsSignature = isSignature; Ownership = ownership }

/// Summary counters for a checked & physically-saturated compilation unit.
[<Struct>]
type CheckStats =
    val FileCount: int
    val TotalSourceBytes: int64
    val SyntaxNodes: int
    val EnrichmentNodes: int
    val StructuralEdges: int
    val ReferenceEdges: int
    val SemanticEdges: int
    val TypedNodes: int
    val ReachableNodes: int
    val CapturedDefs: int
    val RangeResolvedNodes: int
    val IntrinsicSites: int
    val DeduplicatedStrings: int
    val NumericMeets: int
    val SrtpWitnesses: int
    val ClosureLayouts: int
    val CallableEntries: int
    val ContinuationFrames: int
    val DecisionNodes: int
    val RegionScopes: int
    val CollectionOps: int
    val ObligationsTotal: int
    val ObligationsDischarged: int
    new(fileCount, totalSourceBytes, syntaxNodes, enrichmentNodes, structuralEdges, referenceEdges, semanticEdges,
        typedNodes, reachableNodes, capturedDefs, rangeResolvedNodes,
        intrinsicSites, deduplicatedStrings, numericMeets, srtpWitnesses, closureLayouts,
        callableEntries, continuationFrames, decisionNodes, regionScopes, collectionOps,
        obligationsTotal, obligationsDischarged) =
        { FileCount = fileCount
          TotalSourceBytes = totalSourceBytes
          SyntaxNodes = syntaxNodes
          EnrichmentNodes = enrichmentNodes
          StructuralEdges = structuralEdges
          ReferenceEdges = referenceEdges
          SemanticEdges = semanticEdges
          TypedNodes = typedNodes
          ReachableNodes = reachableNodes
          CapturedDefs = capturedDefs
          RangeResolvedNodes = rangeResolvedNodes
          IntrinsicSites = intrinsicSites
          DeduplicatedStrings = deduplicatedStrings
          NumericMeets = numericMeets
          SrtpWitnesses = srtpWitnesses
          ClosureLayouts = closureLayouts
          CallableEntries = callableEntries
          ContinuationFrames = continuationFrames
          DecisionNodes = decisionNodes
          RegionScopes = regionScopes
          CollectionOps = collectionOps
          ObligationsTotal = obligationsTotal
          ObligationsDischarged = obligationsDischarged }

/// Full output of ClefCompilerService built directly on ClefArena + Fidelity.PHG.
[<Struct>]
type CheckResult =
    val Revision: PhgRevision
    val FileArenas: ParseArena[]
    val FileNames: string[]
    val Diagnostics: CompilerDiag[]
    val DiagCount: int
    val HasErrors: bool
    val Stats: CheckStats
    new(revision, fileArenas, fileNames, diagnostics, diagCount, hasErrors, stats) =
        { Revision = revision
          FileArenas = fileArenas
          FileNames = fileNames
          Diagnostics = diagnostics
          DiagCount = diagCount
          HasErrors = hasErrors
          Stats = stats }

    /// Format diagnostic `i` lazily with exact 1-based line and 1-based column from ParseArena.LineCol.
    member this.FormatDiag(i: int) : string =
        let d = this.Diagnostics.[i]
        let fileName =
            if d.FileIndex >= 0 && d.FileIndex < this.FileNames.Length then this.FileNames.[d.FileIndex]
            else "<unknown>"
        let struct (ln, col) =
            if d.FileIndex >= 0 && d.FileIndex < this.FileArenas.Length then
                let a = this.FileArenas.[d.FileIndex]
                if d.NodeId >= 0 && d.NodeId < a.NodeCount then
                    let t = a.Nodes.[d.NodeId].Token
                    if t >= 0 && t < a.TokenCount then a.LineCol(a.Tokens.[t].Start)
                    else struct (1, 0)
                elif d.Aux >= 0 && d.Aux < a.TokenCount then
                    a.LineCol(a.Tokens.[d.Aux].Start)
                else struct (1, 0)
            else struct (1, 0)
        let codePad = d.Code.ToString("D4")
        $"CCS{codePad}: {fileName}({ln},{col + 1}): severity={d.Severity}"
