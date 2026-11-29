namespace Clef.Compiler.Project

open System
open System.IO
open System.Threading
open Clef.Compiler.Syntax
open Clef.Compiler.NativeTypedTree.NativeTypes
open Clef.Compiler.NativeTypedTree.Infrastructure
open Fidelity.FSharp.Incremental
open Fidelity.FSharp.Incremental.Hosting
module ScopedRange = Clef.Compiler.PSGSaturation.SemanticGraph.Segmentation

[<RequireQualifiedAccess>]
type ProjectWorkspaceError =
    | Closed
    | Superseded
    | Released
    | InvalidRevision
    | ConflictingInputs
    | Busy
    | LifetimeLimitReached
    | CheckFailed of string
    | HostFailed of string

module private WorkspaceProtocol =
    let error = function
        | MailboxError.Closed -> ProjectWorkspaceError.Closed
        | MailboxError.QueueFull -> ProjectWorkspaceError.Busy
        | other -> ProjectWorkspaceError.HostFailed(sprintf "%A" other)

    let observe operation = async {
        let! receipt = AsyncMailbox.observe operation
        return receipt |> Result.map ignore |> Result.mapError error
    }

/// Retain this acknowledgement before changing project inputs. Cancelling an
/// observation does not undo reservation; the same receipt can be observed again.
type ProjectReservation internal (revision: int64, operation: AsyncMailbox.Operation) =
    member _.Revision = revision
    member _.ObserveAsync() = async {
        let! result = WorkspaceProtocol.observe operation
        return result |> Result.map (fun () -> revision)
    }

/// One consumer's interest. Observation cancellation never withdraws this handle.
/// ReleaseAsync is repeatable and owns the withdrawal independently of observers.
type ProjectDemand<'View> internal
    (revision: int64, identity: string, observe: unit -> Async<Result<'View, ProjectWorkspaceError>>,
     release: unit -> Async<Result<unit, ProjectWorkspaceError>>) =
    member _.Revision = revision
    member _.Identity = identity
    member _.ObserveAsync() = observe ()
    member _.ReleaseAsync() = release ()

type private ProjectGeneration<'View> = {
    Revision: int64
    Overrides: Map<string, string>
    mutable Prepared: PreparedProject option
    Setup: AsyncMailbox.Operation list
    mutable PriorRange: ScopedRange.AcceptedRangeScope option
    mutable Output: (ValueToken * Result<'View, ProjectWorkspaceError> * ScopedRange.AcceptedRangeScope option) option
}

/// Source addresses describe declarations, not their current graph allocation,
/// source coordinates, body or proof premises. Type members remain outside Q2.
type internal DeclarationAddress = {
    SourceUnit: string
    Owner: string list
    Name: string
}

type internal DeclarationLifetime = {
    BirthRevision: int64
    RetiredAt: int64 option
}

type internal DeclarationLineage = {
    Epoch: string
    Revision: int64
    Active: Map<DeclarationAddress, DeclarationLifetime>
    Tombstones: Map<DeclarationAddress * int64, DeclarationLifetime>
}

module internal DeclarationLineage =
    let empty epoch = { Epoch = epoch; Revision = 0L; Active = Map.empty; Tombstones = Map.empty }

    let private normalized path = Path.GetFullPath(path).Replace('\\', '/')

    /// Complete parsed input is required. Unsupported binding shapes cannot
    /// silently turn a declaration into an observed absence.
    let inventory (inputs: (string * ParsedInput) list) =
        let sourceRange path (range: Clef.Compiler.Text.range) : SourceRange =
            { File = path
              Start = { Line = range.StartLine; Column = range.StartColumn }
              End = { Line = range.EndLine; Column = range.EndColumn } }
        let rec names = function
            | SynPat.Named(SynIdent(ident, _), _, _, _) -> [ident]
            | SynPat.LongIdent(longId, _, _, _, _, _) ->
                match List.tryLast longId.LongIdent with
                | Some ident -> [ident]
                | None -> invalidOp "Declaration observation has an empty binding name."
            | SynPat.Paren(inner, _) | SynPat.Typed(inner, _, _) -> names inner
            | SynPat.Tuple(_, patterns, _, _) -> List.collect names patterns
            | SynPat.Wild _ | SynPat.Const(SynConst.Unit, _) -> []
            | _ -> invalidOp "Declaration observation cannot determine this binding's complete named inventory."
        let rec declarations (path: string) (owner: string list) (decls: SynModuleDecl list) =
            decls |> List.collect (function
                | SynModuleDecl.Let(bindings = bindings) ->
                    bindings |> List.collect (fun binding ->
                        Clef.Compiler.NativeTypedTree.Expressions.Bindings.getHeadPattern binding
                        |> names |> List.map (fun ident ->
                            { SourceUnit = path; Owner = owner; Name = ident.idText }, sourceRange path ident.idRange))
                | SynModuleDecl.NestedModule(moduleInfo = SynComponentInfo(longId = longId); decls = nested) ->
                    declarations path (owner @ (longId |> List.map _.idText)) nested
                | SynModuleDecl.NamespaceFragment fragment -> moduleDeclarations path fragment
                | _ -> [])
        and moduleDeclarations path (SynModuleOrNamespace(longId = longId; decls = decls)) =
            declarations path (longId |> List.map _.idText) decls
        let units = inputs |> List.map (fun (path, input) -> normalized path, input)
        if units |> List.map fst |> List.distinct |> List.length <> units.Length then
            invalidOp "Declaration observation contains duplicate source units."
        let entries = units |> List.collect (fun (path, input) ->
            if normalized input.FileName <> path then
                invalidOp "Declaration observation source identity does not match its parsed unit."
            match input with
            | ParsedInput.ImplFile file -> file.Contents |> List.collect (moduleDeclarations path)
            | ParsedInput.SigFile _ -> [])
        if entries |> List.map fst |> List.distinct |> List.length <> entries.Length then
            invalidOp "Declaration observation contains a duplicate canonical declaration address."
        if entries |> List.map snd |> List.distinct |> List.length <> entries.Length then
            invalidOp "Declaration observation contains an ambiguous declaration location."
        entries

    /// The workspace gate admits this transition before semantic checking. A
    /// parse or inventory error leaves the previous complete observation intact.
    let observe revision entries state =
        if revision < state.Revision then
            invalidOp "A superseded declaration observation cannot replace newer lineage."
        let addresses = entries |> List.map fst |> Set.ofList
        if revision = state.Revision && addresses <> (state.Active |> Map.keys |> Set.ofSeq) then
            invalidOp "One reserved revision cannot attest conflicting declaration inventories."
        let tombstones = state.Active |> Map.fold (fun retired address lifetime ->
            if addresses.Contains address then retired
            else retired |> Map.add (address, lifetime.BirthRevision) { lifetime with RetiredAt = Some revision }) state.Tombstones
        let active = addresses |> Set.fold (fun current address ->
            let lifetime = state.Active |> Map.tryFind address |> Option.defaultValue { BirthRevision = revision; RetiredAt = None }
            current |> Map.add address lifetime) Map.empty
        { state with Revision = revision; Active = active; Tombstones = tombstones }

/// A CCS-owned whole-project coordinator. A generation has one immutable
/// capture, shared checks and consumer demands. Its accepted range receipt
/// may authorize numeric work in the next check. Projectors freeze their public view
/// while the process-wide compiler gate is held. Close and create a new workspace
/// after 4,096 reservations or 65,536 demands; retained protocol identifiers are
/// never recycled within an epoch, and their lifetime storage is therefore bounded.
type ProjectWorkspace<'View> internal
    (projectPath: string, project: ProjectCheckResult -> 'View, configuration: PhaseConfig.ArtifactConfig,
     prepare: string -> Map<string, string> -> Result<PreparedProject, string>,
     ?observations: Clef.Compiler.ObservationPort.ObservationPort) =

    let gate = obj()
    let epoch = Guid.NewGuid()
    let identity = epoch.ToString("N")
    let capacity = 256
    let mutable revision = 0L
    let mutable nextDemand = 0UL
    // Reserve one command slot for every live consumer's eventual withdrawal.
    // Release admission therefore never needs a cancellable backpressure wait.
    let mutable activeDemands = 0
    let mutable closing = false
    let mutable generation: ProjectGeneration<'View> option = None
    let mutable pendingRange: (int64 * ScopedRange.AcceptedRangeScope) option = None
    let mutable declarations = DeclarationLineage.empty identity
    let observations = observations |> Option.map (ProjectChecker.containObservationPort None)
    let work value = WorkId(uint64 value)

    let evaluate invocation cancellation = async {
        match invocation with
        | StepInvocation.Resume _ ->
            return StepOutcome.Complete(Completion.Failed { Code = "ccs-resume"; Message = "Whole-project checks do not suspend." })
        | StepInvocation.Start request ->
            let (RevisionId requested) = request.Revision
            let captured = lock gate (fun () ->
                generation |> Option.filter (fun value -> uint64 value.Revision = requested && not closing))
            match captured with
            | None -> return StepOutcome.Complete Completion.Cancelled
            | Some captured ->
                // The synchronous checker cannot be interrupted. Explicit work
                // cancellation revokes eligibility; ownership continues through
                // checking, projection and configuration restoration.
                let prior = lock gate (fun () ->
                    let accepted = captured.PriorRange
                    captured.PriorRange <- None
                    accepted)
                let result =
                    if WorkCancellation.isRequested cancellation then None
                    else
                        // Capture is owned work too: close joins its synchronous
                        // I/O, while control admission never holds its state gate
                        // across a read. Every semantic input is frozen before
                        // checking; this explicit generation is never hash-reused.
                        let prepared =
                            match lock gate (fun () -> captured.Prepared) with
                            | Some prepared -> Ok prepared
                            | None ->
                                prepare projectPath captured.Overrides
                                |> Result.map (fun prepared ->
                                    // A withdrawn first attempt may still finish
                                    // capture. Keep those immutable bytes for a
                                    // later demand of this same generation.
                                    lock gate (fun () ->
                                        match captured.Prepared with
                                        | Some existing -> existing
                                        | None -> captured.Prepared <- Some prepared; prepared))
                        match prepared with
                        | Error message -> Some(Error(ProjectWorkspaceError.CheckFailed message), None)
                        | Ok _ when WorkCancellation.isRequested cancellation -> None
                        | Ok prepared ->
                            Clef.Compiler.CheckExecution.run configuration (fun () ->
                                if WorkCancellation.isRequested cancellation then None
                                else
                                    let identify inputs =
                                        let inventory = DeclarationLineage.inventory inputs
                                        lock gate (fun () ->
                                            if closing || captured.Revision <> revision || WorkCancellation.isRequested cancellation then
                                                raise (OperationCanceledException "Declaration observation was withdrawn before admission.")
                                            let observed = DeclarationLineage.observe captured.Revision inventory declarations
                                            let identities = inventory |> List.map (fun (address, range) ->
                                                let lifetime = observed.Active[address]
                                                range, Clef.Compiler.Baker.Ingredients.Obligations.declarationIdentity
                                                    epoch lifetime.BirthRevision address.SourceUnit (address.Owner @ [address.Name])) |> Map.ofList
                                            declarations <- observed
                                            identities)
                                    try
                                        let checkedProject, receipt =
                                            ProjectChecker.checkPreparedWithDeclarations identify observations prior prepared
                                        let accepted = if ProjectChecker.hasErrors checkedProject then None else receipt
                                        Some(Ok(project checkedProject), accepted)
                                    with
                                    | :? OperationCanceledException -> None
                                    | error -> Some(Error(ProjectWorkspaceError.CheckFailed error.Message), None))
                match result with
                | None -> return StepOutcome.Complete Completion.Cancelled
                | Some (result, receipt) ->
                    let (AttemptId attempt) = request.Attempt
                    let value = ValueToken attempt
                    lock gate (fun () ->
                        let accepted =
                            if closing || captured.Revision <> revision || WorkCancellation.isRequested cancellation then None
                            else receipt
                        captured.Output <- Some(value, result, accepted))
                    return StepOutcome.Complete(
                        match result with
                        | Ok _ -> Completion.Succeeded value
                        | Error(ProjectWorkspaceError.CheckFailed message) -> Completion.Failed { Code = "ccs-check"; Message = message }
                        | Error error -> Completion.Failed { Code = "ccs-check"; Message = sprintf "%A" error })
    }

    let host =
        AsyncMailbox.create { Epoch = EpochId 1UL; MaxConcurrency = 1; CommandCapacity = capacity } evaluate
        |> Result.defaultWith (fun error -> invalidOp (sprintf "%A" error))

    let admit action = AsyncMailbox.admit action host |> Result.mapError WorkspaceProtocol.error
    let start () = AsyncMailbox.start host |> Result.mapError WorkspaceProtocol.error
    let currentOutput () =
        match generation with
        | Some current when not closing ->
            match AsyncMailbox.tryResult (work current.Revision) host, current.Output with
            | Some handle, Some(token, Ok result, receipt) when handle.Value = token && AsyncMailbox.isEligible handle host ->
                Some(current.Revision, result, receipt)
            | _ -> None
        | _ -> None

    new(projectPath, project, ?configuration) =
        ProjectWorkspace(projectPath, project, defaultArg configuration PhaseConfig.defaultConfig, ProjectChecker.prepare)

    member _.Revision = lock gate (fun () -> revision)
    member _.Identity = identity
    /// Source-provenance history only. It conveys no discharge or reuse authority.
    member internal _.DeclarationLineage = lock gate (fun () -> declarations)
    member _.Current = lock gate (fun () -> currentOutput () |> Option.map (fun (revision, result, _) -> revision, result))
    /// Includes failures from withdrawn work; a successful close is a cleanup
    /// receipt and does not erase evaluation diagnostics.
    member _.DrainDiagnostics() = AsyncMailbox.drainDiagnostics host

    /// Immediate admission; never waits for a running checker. Observe the
    /// retained acknowledgement successfully before mutating disk/editor inputs.
    member _.BeginReserve() : Result<ProjectReservation, ProjectWorkspaceError> =
        lock gate (fun () ->
            if closing then Error ProjectWorkspaceError.Closed
            elif revision >= 4096L then Error ProjectWorkspaceError.LifetimeLimitReached
            elif (AsyncMailbox.snapshot host).QueuedCommands + activeDemands >= capacity then Error ProjectWorkspaceError.Busy
            else
                start () |> Result.bind (fun () ->
                    let requested = revision + 1L
                    let prior = currentOutput () |> Option.bind (fun (_, _, receipt) -> receipt)
                    admit (Action.ReserveScope(ScopeId 1UL, RevisionId(uint64 requested)))
                    |> Result.map (fun operation ->
                        revision <- requested
                        generation <- None
                        pendingRange <- prior |> Option.map (fun receipt -> requested, receipt)
                        ProjectReservation(requested, operation))))

    member this.ReserveAsync() = async {
        match this.BeginReserve() with
        | Error error -> return Error error
        | Ok reservation -> return! reservation.ObserveAsync()
    }

    /// Admits a retained consumer of this immutable revision/override request.
    /// The owned evaluator captures input bytes once before checking. Neither
    /// file reads nor the checker gate can block control admission.
    member _.BeginDemand(requested: int64, volatileContent: Map<string, string>) : Result<ProjectDemand<'View>, ProjectWorkspaceError> =
        let normalized = ProjectChecker.normalizeOverrides volatileContent |> Result.mapError ProjectWorkspaceError.CheckFailed
        match normalized with
        | Error error -> Error error
        | Ok overrides ->
            lock gate (fun () ->
                if closing then Error ProjectWorkspaceError.Closed
                elif requested <> revision || requested <= 0L then Error ProjectWorkspaceError.InvalidRevision
                elif nextDemand >= 65536UL then Error ProjectWorkspaceError.LifetimeLimitReached
                elif (AsyncMailbox.snapshot host).QueuedCommands + activeDemands > capacity - 4 then Error ProjectWorkspaceError.Busy
                else
                    let requestedGeneration =
                        match generation with
                        | Some value when value.Overrides <> overrides -> Error ProjectWorkspaceError.ConflictingInputs
                        | Some value -> Ok value
                        | None ->
                            let stamp = uint64 requested
                            admit (Action.SetInputs [{ Input = InputId 1UL; Stamp = InputStamp stamp; Value = ValueToken stamp }])
                            |> Result.bind (fun input ->
                                admit (Action.ReplaceScope(ScopeId 1UL, RevisionId stamp, [ScopeEntry.Define {
                                    Work = work requested; Stamp = DefinitionStamp stamp
                                    Reads = [{ Slot = ReadSlotId 1UL; Source = ReadSource.Input(InputId 1UL) }] }]))
                                |> Result.map (fun definition ->
                                    let prior =
                                        pendingRange |> Option.bind (fun (reserved, receipt) ->
                                            if reserved = requested then Some receipt else None)
                                    pendingRange <- None
                                    let value = { Revision = requested; Overrides = overrides; Prepared = None
                                                  Setup = [input; definition]; Output = None; PriorRange = prior }
                                    generation <- Some value
                                    value))
                    requestedGeneration |> Result.bind (fun captured ->
                        nextDemand <- nextDemand + 1UL
                        let id = DemandId nextDemand
                        admit (Action.Demand(id, work requested)) |> Result.map (fun demandOperation ->
                            activeDemands <- activeDemands + 1
                            let mutable released = false
                            let mutable releaseOperation = None
                            let release () = async {
                                let operation = lock gate (fun () ->
                                    if not released then
                                        released <- true
                                        activeDemands <- activeDemands - 1
                                    match releaseOperation with
                                    | Some operation -> Ok(Some operation)
                                    | None when closing -> Ok None
                                    | None -> admit (Action.Release id) |> Result.map (fun operation ->
                                        releaseOperation <- Some operation
                                        Some operation))
                                match operation with
                                | Error error -> return Error error
                                | Ok None -> return Ok ()
                                | Ok(Some operation) -> return! WorkspaceProtocol.observe operation
                            }
                            let rec observeResult () = async {
                                // Capture the wake-up with its state before checking
                                // owner data, so a publication cannot be missed.
                                let snapshot, changed = AsyncMailbox.watch host
                                let result = lock gate (fun () ->
                                    if released then Some(Error ProjectWorkspaceError.Released)
                                    elif requested <> revision then Some(Error ProjectWorkspaceError.Superseded)
                                    elif closing then Some(Error ProjectWorkspaceError.Closed)
                                    else
                                        match AsyncMailbox.tryResult (work requested) host, captured.Output with
                                        | Some handle, Some(token, result, _) when handle.Value = token && AsyncMailbox.isEligible handle host -> Some result
                                        | _ -> None)
                                match result with
                                | Some result -> return result
                                | None when snapshot.IsClosing ->
                                    let! closed = AsyncMailbox.close host
                                    return Error(match closed with
                                                 | Ok () -> ProjectWorkspaceError.Closed
                                                 | Error failure -> ProjectWorkspaceError.HostFailed failure.Message)
                                | None ->
                                    match snapshot.Graph.Works |> List.tryFind (fun value -> value.Work = work requested) with
                                    | Some { Status = WorkStatus.Failed failure } ->
                                        return Error(if failure.Code = "ccs-check" then ProjectWorkspaceError.CheckFailed failure.Message
                                                     else ProjectWorkspaceError.HostFailed failure.Message)
                                    | Some { Status = WorkStatus.Cancelled } -> return Error ProjectWorkspaceError.Released
                                    | _ ->
                                        do! changed
                                        return! observeResult ()
                            }
                            let observe () = async {
                                let mutable failure = None
                                for operation in captured.Setup @ [demandOperation] do
                                    let! result = WorkspaceProtocol.observe operation
                                    match result with Error error -> failure <- Some error | Ok () -> ()
                                match failure with
                                | Some error -> return Error error
                                | None -> return! observeResult ()
                            }
                            ProjectDemand(requested, identity + ":" + string nextDemand, observe, release))))

    /// Convenience owns its demand. Cancellation stops observation and begins
    /// release; CloseAsync remains the physical drain boundary for compiler work.
    member this.CheckAsync(volatileContent: Map<string, string>) = async {
        let! reserved = this.ReserveAsync()
        match reserved with
        | Error error -> return Error error
        | Ok requested ->
            match this.BeginDemand(requested, volatileContent) with
            | Error error -> return Error error
            | Ok demand ->
                try
                    let! result = demand.ObserveAsync()
                    let! released = demand.ReleaseAsync()
                    return match released with Ok () -> result | Error error -> Error error
                finally
                    Async.Start(async { let! _ = demand.ReleaseAsync() in return () }, cancellationToken = CancellationToken.None)
    }

    /// Seals immediately. All later observations join the same physical close.
    member _.BeginClose() = lock gate (fun () ->
        closing <- true
        generation <- None
        pendingRange <- None
        AsyncMailbox.beginClose host)

    member this.CloseAsync() = async {
        let operation = this.BeginClose()
        let! result = AsyncMailbox.awaitClose operation
        return result |> Result.mapError (fun failure -> ProjectWorkspaceError.HostFailed failure.Message)
    }
