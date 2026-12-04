module ClefCompilerService.ProjectService

open System
open System.Collections.Generic
open System.IO
open System.Text
open ClefArena.SyntaxKinds
open ClefArena.ClefParser
open ClefArena.IncrementalArena
open ClefArena.ParallelParser
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgBehavioralStores
open Fidelity.PHG.PhgRevision
open Fidelity.PHG.PhgScopeDelta
open ClefCompilerService.CompilerTypes
open ClefCompilerService.FidprojLoader
open ClefCompilerService.NativeTypeChecker
open ClefCompilerService.SaturationPasses
open ClefCompilerService.BehavioralLowering

/// Compute summary counters for a checked & physically-saturated Fidelity.PHG revision in one linear scan.
let private buildStats (arenas: ParseArena[]) (fileCount: int) (rev: PhgRevision) (capturedDefs: int) : CheckStats =
    let mutable srcBytes = 0L
    for f = 0 to fileCount - 1 do
        srcBytes <- srcBytes + int64 arenas.[f].Source.Length
    let n = rev.TotalNodeCount
    let ts = rev.Types
    let nt = rev.NodeType
    let itag = rev.IntrinsicTag
    let nmeet = rev.NumericMeet
    let mutable typed = 0
    let mutable intrinsicSites = 0
    let mutable numericMeets = 0
    for i = 0 to n - 1 do
        let tk = ts.KindOf(nt.[i])
        if tk <> PhgTypeKind.Unknown && tk <> PhgTypeKind.Error then
            typed <- typed + 1
        if itag.[i] <> 0us then
            intrinsicSites <- intrinsicSites + 1
        if nmeet.[i].Kind <> 0uy then
            numericMeets <- numericMeets + 1
    let reachCnt = Bitset.popCount rev.Reachable n
    let rangeCnt = Bitset.popCount rev.RangeValid n
    CheckStats(
        fileCount,
        srcBytes,
        rev.SyntaxNodeCount,
        n - rev.SyntaxNodeCount,
        rev.StructuralEdgeCount,
        rev.ReferenceEdgeCount,
        rev.SemanticEdgeCount,
        typed,
        reachCnt,
        capturedDefs,
        rangeCnt,
        intrinsicSites,
        rev.Strings.EntryCount,
        numericMeets,
        rev.SrtpWitnessCount,
        rev.Layouts.ClosureCount,
        rev.Callables.Count,
        rev.Continuations.FrameCount,
        rev.Decisions.NodeCount,
        rev.Regions.RegionCount,
        rev.Regions.OpCount,
        rev.Obligations.Count,
        rev.Obligations.DischargedCount
    )

/// Check, saturate (S1-S8), and behaviorally lower (B1-B5) pre-parsed arenas using a pooled CompilerWorkspace.
let checkArenasInto (ws: CompilerWorkspace) (arenas: ParseArena[]) (fileNames: string[]) (fileCount: int) (platform: PlatformProfile) : CheckResult =
    let rev0 = checkArenasIntoWorkspace ws arenas fileCount platform
    let struct (rev1, capturedDefs) = saturate ws arenas platform rev0
    let rev = lowerBehavioral ws arenas platform rev1
    let stats = buildStats arenas fileCount rev capturedDefs
    CheckResult(rev, arenas, fileNames, ws.Diags, ws.DiagCount, ws.HasErrors, stats)

/// Ultra-fast pooled single-file parse + HM/NTU typecheck + 8-pass vectorized saturation!
/// Reuses all arena, PHG SoA, CSR, layout, string, type pool, and symbol buffers inside `ws` (< 1.0 B/srcB after warmup!).
let parseAndCheckPooled (ws: CompilerWorkspace) (src: byte[]) (fileName: string) : CheckResult =
    let arena = parseImplementationFileWith ws.ArenaWs src
    ws.SingleArenaBuf.[0] <- arena
    ws.SingleNameBuf.[0] <- fileName
    checkArenasInto ws ws.SingleArenaBuf ws.SingleNameBuf 1 PlatformProfile.Default64

/// Fresh single-file parse + HM/NTU typecheck + 8-pass vectorized saturation (UTF-8 bytes, zero CCS dependency).
let parseAndCheck (src: byte[]) (fileName: string) : CheckResult =
    let ws = CompilerWorkspace(max 512 (src.Length / 4))
    parseAndCheckPooled ws src fileName

/// Fresh single-file parse + HM/NTU typecheck + 8-pass vectorized saturation with explicit target `PlatformProfile`.
let parseAndCheckWithPlatform (src: byte[]) (fileName: string) (platform: PlatformProfile) : CheckResult =
    let ws = CompilerWorkspace(max 512 (src.Length / 4))
    let arena = parseImplementationFileWith ws.ArenaWs src
    ws.SingleArenaBuf.[0] <- arena
    ws.SingleNameBuf.[0] <- fileName
    checkArenasInto ws ws.SingleArenaBuf ws.SingleNameBuf 1 platform

/// Fresh single-file parse + HM/NTU typecheck + 8-pass vectorized saturation from a .NET string
/// (drop-in ergonomic counterpart to `Clef.Compiler.NativeService.parseAndCheck`).
let parseAndCheckString (src: string) (fileName: string) : CheckResult =
    parseAndCheck (Encoding.UTF8.GetBytes src) fileName

/// Multi-file parse + cross-file HM/NTU typecheck + 8-pass vectorized saturation reusing a pooled `CompilerWorkspace`.
/// Automatically parallelizes parsing via `ClefArena.ParallelParser` when `units.Length >= 4`!
let checkFilesPooled (ws: CompilerWorkspace) (units: SourceUnit[]) (platform: PlatformProfile option) : CheckResult =
    let prof = defaultArg platform PlatformProfile.Default64
    let n = units.Length
    if n = 0 then
        checkArenasInto ws Array.empty Array.empty 0 prof
    else
        let fileNames = Array.init n (fun i -> units.[i].FileName)
        let arenas =
            if n >= 4 then
                let hasSig = units |> Array.exists (fun u -> u.IsSignature)
                if not hasSig then
                    let buffers = Array.init n (fun i -> units.[i].Bytes)
                    parseBatchParallelFresh buffers Environment.ProcessorCount
                else
                    Array.init n (fun i ->
                        if units.[i].IsSignature then parseSignatureFile units.[i].Bytes
                        else parseImplementationFile units.[i].Bytes)
            else
                Array.init n (fun i ->
                    if units.[i].IsSignature then parseSignatureFile units.[i].Bytes
                    else parseImplementationFile units.[i].Bytes)
        checkArenasInto ws arenas fileNames n prof

/// Multi-file parse + cross-file HM/NTU typecheck + 8-pass vectorized saturation (fresh workspace).
/// Automatically parallelizes parsing via `ClefArena.ParallelParser` when `units.Length >= 4`!
let checkFiles (units: SourceUnit[]) (platform: PlatformProfile option) : CheckResult =
    let prof = defaultArg platform PlatformProfile.Default64
    let n = units.Length
    if n = 0 then
        let ws = CompilerWorkspace(64)
        checkArenasInto ws Array.empty Array.empty 0 prof
    else
        let fileNames = Array.init n (fun i -> units.[i].FileName)
        let arenas =
            if n >= 4 then
                let hasSig = units |> Array.exists (fun u -> u.IsSignature)
                if not hasSig then
                    let buffers = Array.init n (fun i -> units.[i].Bytes)
                    parseBatchParallelFresh buffers Environment.ProcessorCount
                else
                    Array.init n (fun i ->
                        if units.[i].IsSignature then parseSignatureFile units.[i].Bytes
                        else parseImplementationFile units.[i].Bytes)
            else
                Array.init n (fun i ->
                    if units.[i].IsSignature then parseSignatureFile units.[i].Bytes
                    else parseImplementationFile units.[i].Bytes)

        let mutable totalNodes = 0
        for i = 0 to n - 1 do totalNodes <- totalNodes + arenas.[i].NodeCount
        let ws = CompilerWorkspace(max 512 (totalNodes + max 64 (totalNodes >>> 4)))
        checkArenasInto ws arenas fileNames n prof

/// Resolve a `.fidproj` source entry (falling back from `.fs` -> `.clef` or `.clef` -> `.fs` if renamed on disk).
let private resolveSourcePath (projDir: string) (relPath: string) : string option =
    let p1 = Path.GetFullPath(Path.Combine(projDir, relPath))
    if File.Exists p1 then Some p1
    elif relPath.EndsWith(".fs", StringComparison.OrdinalIgnoreCase) then
        let alt = Path.ChangeExtension(p1, ".clef")
        if File.Exists alt then Some alt else None
    elif relPath.EndsWith(".clef", StringComparison.OrdinalIgnoreCase) then
        let alt = Path.ChangeExtension(p1, ".fs")
        if File.Exists alt then Some alt else None
    else None

/// Resolve an optional dependency `.fidproj` path (either direct `.fidproj` file or directory containing one).
let private tryResolveDepFidproj (projDir: string) (depRelPath: string) : string option =
    try
        let full = Path.GetFullPath(Path.Combine(projDir, depRelPath))
        if File.Exists full && full.EndsWith(".fidproj", StringComparison.OrdinalIgnoreCase) then
            Some full
        elif Directory.Exists full then
            let files = Directory.GetFiles(full, "*.fidproj", SearchOption.TopDirectoryOnly)
            if files.Length = 1 then Some files.[0] else None
        else None
    with _ -> None

/// Resolved inputs for a `.fidproj` project graph (shared by `Composer`'s input capture & `checkProjectWithManifest`).
type ResolvedProjectInputs = {
    Manifest: FidprojManifest
    Platform: PlatformProfile
    ManifestPaths: string list
    SourceUnits: SourceUnit[]
    SourcePaths: string list
    LinkedLibraries: string list
    LinkedArchives: Map<string, string>
}

/// Checked project bundle returning both the parsed manifest/resolved inputs and the checked `PhgRevision`.
type ProjectCheckResult = {
    Manifest: FidprojManifest
    Platform: PlatformProfile
    ManifestPaths: string list
    SourcePaths: string list
    LinkedLibraries: string list
    LinkedArchives: Map<string, string>
    Check: CheckResult
}

/// Resolve a `.fidproj` project graph (`Platform -> Library -> Owned`) into exact manifest paths, source units, and link inputs.
let resolveProjectInputs (fidprojPath: string) : Result<ResolvedProjectInputs, string> =
    match FidprojLoader.load fidprojPath with
    | Error e -> Error e
    | Ok manifest ->
        let profile = PlatformProfile(manifest.Name, manifest.Target, manifest.RegisterBits, manifest.PointerBits)
        if not profile.IsValid then
            Error $"Invalid platform width in '{fidprojPath}': RegisterBits={manifest.RegisterBits}, PointerBits={manifest.PointerBits}"
        else
            let units = ResizeArray<SourceUnit>()
            let sourcePaths = ResizeArray<string>()
            let manifestPaths = ResizeArray<string>()
            let linkedLibs = ResizeArray<string>()
            let mutable linkedArchives = Map.empty<string, string>
            let seenFiles = HashSet<string>(StringComparer.OrdinalIgnoreCase)
            let visitedProjs = HashSet<string>(StringComparer.OrdinalIgnoreCase)
            let visitingProjs = HashSet<string>(StringComparer.OrdinalIgnoreCase)
            let mutable missing : string option = None

            let rec loadProjSources (projPath: string) (ownership: byte) (isRoot: bool) =
                let fullProj = Path.GetFullPath projPath
                if visitingProjs.Contains(fullProj) then
                    missing <- Some $"Circular dependency detected involving '{fullProj}'"
                elif visitedProjs.Add(fullProj) && missing.IsNone then
                    visitingProjs.Add(fullProj) |> ignore
                    match FidprojLoader.load fullProj with
                    | Error e when isRoot -> missing <- Some e
                    | Error _ -> ()
                    | Ok m ->
                        manifestPaths.Add(fullProj)
                        for lib in m.LinkedLibraries do
                            if not (linkedLibs.Contains lib) then linkedLibs.Add(lib)
                        for kv in m.LinkedArchives do
                            linkedArchives <- Map.add kv.Key kv.Value linkedArchives
                        match m.PlatformPath with
                        | Some pRel ->
                            match tryResolveDepFidproj m.ProjectDirectory pRel with
                            | Some depProj -> loadProjSources depProj FileOwnership.Platform false
                            | None -> ()
                        | None -> ()
                        for (_, dRel) in m.DependencyPaths do
                            match tryResolveDepFidproj m.ProjectDirectory dRel with
                            | Some depProj -> loadProjSources depProj FileOwnership.Library false
                            | None -> ()
                        for rel in m.SourceFiles do
                            if missing.IsNone then
                                match resolveSourcePath m.ProjectDirectory rel with
                                | Some full ->
                                    if seenFiles.Add(full) then
                                        let bytes = File.ReadAllBytes full
                                        let isSig =
                                            full.EndsWith(".clefi", StringComparison.OrdinalIgnoreCase) ||
                                            full.EndsWith(".fsi", StringComparison.OrdinalIgnoreCase)
                                        units.Add(SourceUnit(full, bytes, isSig, ownership))
                                        sourcePaths.Add(full)
                                | None when isRoot ->
                                    missing <- Some $"Source file '{rel}' not found in '{m.ProjectDirectory}'"
                                | None -> ()
                    visitingProjs.Remove(fullProj) |> ignore

            loadProjSources fidprojPath FileOwnership.Owned true
            match missing with
            | Some err -> Error err
            | None ->
                Ok {
                    Manifest = manifest
                    Platform = profile
                    ManifestPaths = Seq.toList manifestPaths
                    SourceUnits = units.ToArray()
                    SourcePaths = Seq.toList sourcePaths
                    LinkedLibraries = Seq.toList linkedLibs
                    LinkedArchives = linkedArchives
                }

/// Parse, typecheck, and saturate already-resolved project inputs using a pooled `CompilerWorkspace` (zero duplicate disk I/O!).
let checkResolvedInputsPooled (ws: CompilerWorkspace) (resolved: ResolvedProjectInputs) : ProjectCheckResult =
    let check = checkFilesPooled ws resolved.SourceUnits (Some resolved.Platform)
    { Manifest = resolved.Manifest
      Platform = resolved.Platform
      ManifestPaths = resolved.ManifestPaths
      SourcePaths = resolved.SourcePaths
      LinkedLibraries = resolved.LinkedLibraries
      LinkedArchives = resolved.LinkedArchives
      Check = check }

/// Parse, typecheck, and saturate already-resolved project inputs (zero duplicate disk I/O!).
let checkResolvedInputs (resolved: ResolvedProjectInputs) : ProjectCheckResult =
    let check = checkFiles resolved.SourceUnits (Some resolved.Platform)
    { Manifest = resolved.Manifest
      Platform = resolved.Platform
      ManifestPaths = resolved.ManifestPaths
      SourcePaths = resolved.SourcePaths
      LinkedLibraries = resolved.LinkedLibraries
      LinkedArchives = resolved.LinkedArchives
      Check = check }

/// Load, resolve, parse, typecheck, and saturate a `.fidproj` project, returning manifest + checked `PhgRevision`.
let checkProjectWithManifest (fidprojPath: string) : Result<ProjectCheckResult, string> =
    resolveProjectInputs fidprojPath |> Result.map checkResolvedInputs

/// Load a `.fidproj` project via standalone `FidprojLoader` (including transitive local `.fidproj` dependencies
/// ordered `Platform -> Library -> Owned`), validate platform widths, parse all sources (in parallel for >= 4 files),
/// typecheck across files, and saturate into a single unified `Fidelity.PHG.PhgRevision`.
let checkProject (fidprojPath: string) : Result<CheckResult, string> =
    checkProjectWithManifest fidprojPath |> Result.map (fun r -> r.Check)

/// Encode a saturated & behaviorally-lowered PhgRevision into an FPHGIDX4 zero-copy binary image.
let encodeRevisionBinary (rev: PhgRevision) : byte[] =
    PhgRevisionBinary.encode rev

/// Open an FPHGIDX4 binary image as a zero-copy ref-struct view (0 bytes allocated).
let openRevisionBinaryZeroCopy (data: ReadOnlySpan<byte>) (verifyChecksum: bool) (view: outref<PhgRevisionBinary.PhgRevisionView>) : Result<unit, string> =
    PhgRevisionBinary.openZeroCopy data verifyChecksum &view

/// Stream compact Phase 3 proof obligations directly into UTF-8 SMT-LIB2 bytes compatible with Composer's `ProofDispatch` / `cvc5`.
let emitObligationsSmt2 (rev: PhgRevision) (includeDischarged: bool) : byte[] =
    PhgSmtEmitter.emitSmt2Bytes rev.Obligations includeDischarged

/// Stream compact Phase 3 proof obligations for REACHABLE nodes only into UTF-8 SMT-LIB2 bytes.
let emitReachableObligationsSmt2 (rev: PhgRevision) (includeDischarged: bool) : byte[] =
    PhgSmtEmitter.emitReachableSmt2Bytes rev.Obligations rev.Reachable rev.TotalNodeCount includeDischarged

/// Stateful incremental multi-file Clef workspace combining:
///   - `ClefArena.IncrementalArena` declaration-island splice repair
///   - `Fidelity.PHG.PhgScopeDelta` exact `Add | Replace | Retire` scope delta emission
///   - Pooled `CompilerWorkspace` direct-arena type checking & 8-pass vectorized saturation
[<Sealed>]
type ClefWorkspace(?initialNodes: int) =
    let ws = CompilerWorkspace(defaultArg initialNodes 4096)
    let mutable docs : IncrementalDoc[] = Array.empty
    let mutable arenas : ParseArena[] = Array.empty
    let mutable fileNames : string[] = Array.empty
    let mutable profile = PlatformProfile.Default64
    let mutable lastResult : CheckResult option = None

    member _.FileCount = docs.Length
    member _.LastResult = lastResult

    /// Open a multi-file project/workspace and produce the initial checked & saturated `CheckResult`.
    member _.OpenFiles(units: SourceUnit[], ?platform: PlatformProfile) : CheckResult =
        profile <- defaultArg platform PlatformProfile.Default64
        let n = units.Length
        docs <- Array.init n (fun i -> create units.[i].Bytes)
        arenas <- Array.init n (fun i -> docs.[i].Arena)
        fileNames <- Array.init n (fun i -> units.[i].FileName)
        let res = checkArenasInto ws arenas fileNames n profile
        lastResult <- Some res
        res

    /// Apply a byte-range `TextEdit` to file `fileIndex`, run O(dirty) incremental island splice repair,
    /// emit a `PhgDeltaBatch`, and re-check + re-saturate in pooled workspace buffers!
    member _.ApplyEdit(fileIndex: int, edit: TextEdit) : struct (CheckResult * PhgDeltaBatch) =
        if fileIndex < 0 || fileIndex >= docs.Length then
            invalidArg (nameof fileIndex) $"File index {fileIndex} out of bounds [0..{docs.Length - 1}]"
        let oldDoc = docs.[fileIndex]
        let repair = applyEdit oldDoc edit
        let delta = computeDelta oldDoc repair
        docs.[fileIndex] <- repair.Doc
        arenas.[fileIndex] <- repair.Doc.Arena
        let res = checkArenasInto ws arenas fileNames docs.Length profile
        lastResult <- Some res
        struct (res, delta)
