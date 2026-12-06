module Clef.LSP.ProjectGraph

open System
open System.Collections.Generic
open System.Diagnostics
open System.IO
open System.Text
open Ranvier.Dag
open Fidelity.PHG.PhgBehavioralStores
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.FidprojLoader
open ClefCompilerService.NativeTypeChecker
open ClefCompilerService.ProjectService
open Clef.LSP.Protocol

/// Convert an LSP file URI (or raw file path) to a normalized local path.
let uriToFilePath (uri: string) : string =
    if String.IsNullOrWhiteSpace(uri) then ""
    else
        try
            if uri.StartsWith("file://", StringComparison.OrdinalIgnoreCase) then
                let u = Uri(uri)
                if u.IsFile then Path.GetFullPath(u.LocalPath)
                else uri
            else
                Path.GetFullPath(uri)
        with _ -> uri

/// Convert a local file path to a canonical `file://` URI.
let filePathToUri (path: string) : string =
    if String.IsNullOrWhiteSpace(path) then ""
    else
        try
            Uri(Path.GetFullPath(path)).AbsoluteUri
        with _ -> path

let normalizePath (path: string) : string =
    if String.IsNullOrWhiteSpace(path) then ""
    else
        try Path.GetFullPath(path)
        with _ -> path

let private skippedDirs =
    HashSet<string>(
        [| "bin"; "obj"; ".git"; "node_modules"; ".clef"; "artifacts" |],
        StringComparer.OrdinalIgnoreCase
    )

/// Recursively discover `*.fidproj` files under `rootDir`, skipping build/VCS/cache directories.
let discoverFidprojFiles (rootDir: string) : string[] =
    if String.IsNullOrWhiteSpace(rootDir) || not (Directory.Exists(rootDir)) then
        Array.empty
    else
        let results = ResizeArray<string>()
        let stack = Stack<string>()
        stack.Push(Path.GetFullPath(rootDir))
        while stack.Count > 0 do
            let dir = stack.Pop()
            try
                for fp in Directory.GetFiles(dir, "*.fidproj", SearchOption.TopDirectoryOnly) do
                    results.Add(Path.GetFullPath(fp))
            with _ -> ()
            try
                for sub in Directory.GetDirectories(dir) do
                    let name = Path.GetFileName(sub)
                    if not (skippedDirs.Contains(name)) then
                        stack.Push(sub)
            with _ -> ()
        let arr = results.ToArray()
        Array.Sort(arr, StringComparer.OrdinalIgnoreCase)
        arr

let private resolveSourcePath (projDir: string) (relPath: string) : string option =
    try
        let p1 = Path.GetFullPath(Path.Combine(projDir, relPath))
        if File.Exists p1 then Some p1
        elif relPath.EndsWith(".fs", StringComparison.OrdinalIgnoreCase) then
            let alt = Path.ChangeExtension(p1, ".clef")
            if File.Exists alt then Some alt else Some p1
        elif relPath.EndsWith(".clef", StringComparison.OrdinalIgnoreCase) then
            let alt = Path.ChangeExtension(p1, ".fs")
            if File.Exists alt then Some alt else Some p1
        else Some p1
    with _ -> None

let private tryResolveDepFidproj (projDir: string) (depRelPath: string) : string option =
    try
        let full = Path.GetFullPath(Path.Combine(projDir, depRelPath))
        if File.Exists full && full.EndsWith(".fidproj", StringComparison.OrdinalIgnoreCase) then
            Some full
        elif Directory.Exists full then
            let files = Directory.GetFiles(full, "*.fidproj", SearchOption.TopDirectoryOnly)
            if files.Length >= 1 then
                Array.Sort(files, StringComparer.OrdinalIgnoreCase)
                Some (Path.GetFullPath(files.[0]))
            else None
        else None
    with _ -> None

let private sanitizeProjectName (name: string) : string =
    let sb = StringBuilder(name.Length)
    for c in name do
        if Char.IsLetterOrDigit(c) || c = '-' || c = '_' || c = '.' then
            sb.Append(c) |> ignore
        else
            sb.Append('_') |> ignore
    if sb.Length = 0 then "project" else sb.ToString()

type DiscoveredProject =
    { FidprojPath: string
      Manifest: FidprojManifest
      Platform: PlatformProfile
      DependencyFidprojs: string[]
      DependencyNames: string[]
      OwnedSourceFiles: string[]
      AllSourceUnitsMeta: (string * bool * byte)[] } // (fullPath, isSig, ownership)

type CheckedProjectEntry =
    { Project: DiscoveredProject
      CheckResult: CheckResult
      FilePaths: string[]
      FileUris: string[]
      ContentHash: string
      CachePath: string
      CacheBytes: int
      CacheStatus: string
      CheckMs: float }

type StandaloneFileSummary =
    { Uri: string
      Path: string
      NodeCount: int
      ObligationCount: int
      ViolatedCount: int }

let private contentHashTag = Op.define "clef.lsp.project-content"

/// Reactive multi-project `.fidproj` dependency graph backed by `Ranvier.Dag`
/// and persisted BAREWire `FPHGIDX4` binary caches under `<projectDir>/.clef/cache/`.
[<Sealed>]
type ProjectGraph() =
    let engine = new Engine(EngineOptions.Default)
    let snapBuilder = SnapshotBuilder()
    let mutable currentSnapshot = Snapshot.Empty

    let mutable rootDir : string option = None
    let projects = Dictionary<string, DiscoveredProject>(StringComparer.OrdinalIgnoreCase)
    let fileOwners = Dictionary<string, string>(StringComparer.OrdinalIgnoreCase)
    let fileToAllProjects = Dictionary<string, ResizeArray<string>>(StringComparer.OrdinalIgnoreCase)

    let fileInputs = Dictionary<string, SnapshotInput<byte[]>>(StringComparer.OrdinalIgnoreCase)
    let manifestInputs = Dictionary<string, SnapshotInput<string>>(StringComparer.OrdinalIgnoreCase)

    let openBuffers = Dictionary<string, byte[]>(StringComparer.OrdinalIgnoreCase)
    let clientUrisByPath = Dictionary<string, string>(StringComparer.OrdinalIgnoreCase)

    let latestChecked = Dictionary<string, CheckedProjectEntry>(StringComparer.OrdinalIgnoreCase)
    let latestSnapshotForProject = Dictionary<string, Snapshot>(StringComparer.OrdinalIgnoreCase)
    let mutable cacheHits = 0
    let mutable cacheMisses = 0

    let getFileInput (normPath: string) : SnapshotInput<byte[]> =
        let mutable inp = Unchecked.defaultof<SnapshotInput<byte[]>>
        if fileInputs.TryGetValue(normPath, &inp) then inp
        else
            let created = Input.define ("file:" + normPath.ToLowerInvariant()) Hasher.bytes
            fileInputs.[normPath] <- created
            created

    let getManifestInput (normFidproj: string) : SnapshotInput<string> =
        let mutable inp = Unchecked.defaultof<SnapshotInput<string>>
        if manifestInputs.TryGetValue(normFidproj, &inp) then inp
        else
            let created = Input.defineWithDurability InputDurability.High ("fidproj:" + normFidproj.ToLowerInvariant()) Hasher.string
            manifestInputs.[normFidproj] <- created
            created

    let resolveClientUri (normPath: string) : string =
        let mutable u = ""
        if clientUrisByPath.TryGetValue(normPath, &u) then u
        else filePathToUri normPath

    let readBytesForPath (normPath: string) : byte[] =
        let mutable openBytes = Array.empty<byte>
        if openBuffers.TryGetValue(normPath, &openBytes) then openBytes
        elif File.Exists(normPath) then
            try File.ReadAllBytes(normPath) with _ -> Array.empty
        else Array.empty

    let stageFileInBuilder (normPath: string) =
        let inp = getFileInput normPath
        let bytes = readBytesForPath normPath
        snapBuilder.Set(inp, bytes)

    let stageManifestInBuilder (normFidproj: string) =
        let inp = getManifestInput normFidproj
        let text =
            if File.Exists(normFidproj) then
                try File.ReadAllText(normFidproj) with _ -> ""
            else ""
        snapBuilder.Set(inp, text)

    let computeProjectContentHash (proj: DiscoveredProject) (manifestText: string) (units: SourceUnit[]) : string =
        let parts = Array.zeroCreate<Hash> (units.Length + 2)
        let subStr =
            match proj.Platform.Substrate with
            | Cpu -> "cpu" | Fpga -> "fpga" | Gpu -> "gpu" | Npu -> "npu"
            | Mcu -> "mcu" | Library -> "lib" | Jsir -> "jsir"
        parts.[0] <- Hash.ofString $"{proj.Manifest.Name}|{proj.Platform.RegisterBits}|{proj.Platform.PointerBits}|{subStr}"
        parts.[1] <- Hash.ofString manifestText
        for i = 0 to units.Length - 1 do
            let nameH = Hash.ofString (units.[i].FileName.ToLowerInvariant())
            let bodyH = Hash.ofByteArray units.[i].Bytes
            parts.[i + 2] <- Hash.derive2 contentHashTag nameH bodyH
        let digest = Hash.deriveArray contentHashTag parts
        digest.Lo.ToString("x16")

    let verifyDiskCache (cachePath: string) : int option =
        if not (File.Exists(cachePath)) then None
        else
            try
                let diskBytes = File.ReadAllBytes(cachePath)
                let mutable view = PhgRevisionBinary.PhgRevisionView()
                match openRevisionBinaryZeroCopy (ReadOnlySpan<byte>(diskBytes)) true &view with
                | Ok () when view.TotalNodeCount >= 0 -> Some diskBytes.Length
                | _ -> None
            with _ -> None

    let writeDiskCache (cachePath: string) (rev: PhgRevision) : int =
        try
            let dir = Path.GetDirectoryName(cachePath)
            if not (String.IsNullOrEmpty(dir)) then
                Directory.CreateDirectory(dir) |> ignore
            let encoded = encodeRevisionBinary rev
            File.WriteAllBytes(cachePath, encoded)
            encoded.Length
        with _ -> 0

    // Ranvier.Dag recursive rule:
    //   - reads the .fidproj manifest input (High durability)
    //   - demands each dependency project (forming the exact project-to-project DAG!)
    //   - reads each source file input (Low durability, forming file-to-project DAG edges!)
    //   - verifies or persists BAREWire FPHGIDX4 cache on disk
    //   - runs ProjectService.checkFilesPooled on a fresh CompilerWorkspace (preserving PHG immutability)
    let projectCheckRule : Rule<string, CheckedProjectEntry> =
        Rule.derivedRec "clef.projectCheck" (Retention.Count 256) Hasher.string (fun self normFidproj ->
            computed {
                let sw = Stopwatch.StartNew()
                let! manifestText = inputValue (getManifestInput normFidproj).Key
                let proj =
                    let mutable p = Unchecked.defaultof<DiscoveredProject>
                    if projects.TryGetValue(normFidproj, &p) then p
                    else
                        failwith $"Project '{normFidproj}' is not registered in ProjectGraph."

                // Demand dependency projects first so Ranvier.Dag tracks cross-project edges
                for depPath in proj.DependencyFidprojs do
                    if projects.ContainsKey(depPath) then
                        let! _depChecked = demandValue self depPath
                        ()

                // Read every source file through Ranvier.Dag inputs
                let meta = proj.AllSourceUnitsMeta
                let units = Array.zeroCreate<SourceUnit> meta.Length
                let filePaths = Array.zeroCreate<string> meta.Length
                let fileUris = Array.zeroCreate<string> meta.Length
                let mutable totalBytes = 0
                for i = 0 to meta.Length - 1 do
                    let (srcPath, isSig, ownership) = meta.[i]
                    let! srcBytes = inputValue (getFileInput srcPath).Key
                    units.[i] <- SourceUnit(srcPath, srcBytes, isSig, ownership)
                    filePaths.[i] <- srcPath
                    fileUris.[i] <- resolveClientUri srcPath
                    totalBytes <- totalBytes + srcBytes.Length

                let contentHash = computeProjectContentHash proj manifestText units
                let safeName = sanitizeProjectName proj.Manifest.Name
                let cacheDir = Path.Combine(proj.Manifest.ProjectDirectory, ".clef", "cache")
                let cachePath = Path.Combine(cacheDir, $"{safeName}-{contentHash}.fphgidx")

                // Verify warm BAREWire FPHGIDX4 binary cache on disk before compiling
                let diskHitBytes = verifyDiskCache cachePath

                // Check full project with a dedicated CompilerWorkspace so CheckResult.Revision stays immutable
                let ws = CompilerWorkspace(max 1024 (totalBytes / 4 + 256))
                let checkRes = checkFilesPooled ws units (Some proj.Platform)

                let cacheStatus, cacheBytes =
                    match diskHitBytes with
                    | Some sz ->
                        cacheHits <- cacheHits + 1
                        "hit", sz
                    | None ->
                        cacheMisses <- cacheMisses + 1
                        let written = writeDiskCache cachePath checkRes.Revision
                        "miss", written

                sw.Stop()
                let entry =
                    { Project = proj
                      CheckResult = checkRes
                      FilePaths = filePaths
                      FileUris = fileUris
                      ContentHash = contentHash
                      CachePath = cachePath
                      CacheBytes = cacheBytes
                      CacheStatus = cacheStatus
                      CheckMs = sw.Elapsed.TotalMilliseconds }
                latestChecked.[normFidproj] <- entry
                latestSnapshotForProject.[normFidproj] <- currentSnapshot
                return entry
            })

    let discoverAndRegister (dir: string) =
        projects.Clear()
        fileOwners.Clear()
        fileToAllProjects.Clear()

        let discoveredPaths = discoverFidprojFiles dir
        let rawManifests = Dictionary<string, FidprojManifest>(StringComparer.OrdinalIgnoreCase)

        let rec loadRecursive (fpPath: string) (visiting: HashSet<string>) =
            let norm = normalizePath fpPath
            if not (rawManifests.ContainsKey(norm)) && visiting.Add(norm) then
                match ClefCompilerService.FidprojLoader.load norm with
                | Ok m ->
                    rawManifests.[norm] <- m
                    match m.PlatformPath with
                    | Some pRel ->
                        match tryResolveDepFidproj m.ProjectDirectory pRel with
                        | Some depFp -> loadRecursive depFp visiting
                        | None -> ()
                    | None -> ()
                    for (_, dRel) in m.DependencyPaths do
                        match tryResolveDepFidproj m.ProjectDirectory dRel with
                        | Some depFp -> loadRecursive depFp visiting
                        | None -> ()
                | Error _ -> ()
                visiting.Remove(norm) |> ignore

        let visitingSet = HashSet<string>(StringComparer.OrdinalIgnoreCase)
        for fp in discoveredPaths do
            loadRecursive fp visitingSet

        // Resolve transitive SourceUnit lists (Platform -> Library -> Owned) for each project
        for kv in rawManifests do
            let normFp = kv.Key
            let m = kv.Value
            let profile =
                let p = PlatformProfile(m.Name, m.Target, m.RegisterBits, m.PointerBits)
                if p.IsValid then p else PlatformProfile.Default64

            let directDeps = ResizeArray<string>()
            let directDepNames = ResizeArray<string>()
            match m.PlatformPath with
            | Some pRel ->
                match tryResolveDepFidproj m.ProjectDirectory pRel with
                | Some depFp ->
                    let dNorm = normalizePath depFp
                    if rawManifests.ContainsKey(dNorm) && not (String.Equals(dNorm, normFp, StringComparison.OrdinalIgnoreCase)) then
                        directDeps.Add(dNorm)
                        directDepNames.Add(rawManifests.[dNorm].Name)
                | None -> ()
            | None -> ()
            for (depKey, dRel) in m.DependencyPaths do
                match tryResolveDepFidproj m.ProjectDirectory dRel with
                | Some depFp ->
                    let dNorm = normalizePath depFp
                    if rawManifests.ContainsKey(dNorm) && not (String.Equals(dNorm, normFp, StringComparison.OrdinalIgnoreCase)) then
                        if not (directDeps.Exists(fun x -> String.Equals(x, dNorm, StringComparison.OrdinalIgnoreCase))) then
                            directDeps.Add(dNorm)
                            directDepNames.Add(rawManifests.[dNorm].Name)
                | None ->
                    if not (String.IsNullOrWhiteSpace(depKey)) then
                        directDepNames.Add(depKey)

            let allUnits = ResizeArray<string * bool * byte>()
            let ownedFiles = ResizeArray<string>()
            let seenFiles = HashSet<string>(StringComparer.OrdinalIgnoreCase)
            let visitedProjs = HashSet<string>(StringComparer.OrdinalIgnoreCase)

            let rec collectSources (pNorm: string) (ownership: byte) (isRoot: bool) =
                if visitedProjs.Add(pNorm) then
                    let mutable pm = Unchecked.defaultof<FidprojManifest>
                    if rawManifests.TryGetValue(pNorm, &pm) then
                        match pm.PlatformPath with
                        | Some pRel ->
                            match tryResolveDepFidproj pm.ProjectDirectory pRel with
                            | Some depFp -> collectSources (normalizePath depFp) FileOwnership.Platform false
                            | None -> ()
                        | None -> ()
                        for (_, dRel) in pm.DependencyPaths do
                            match tryResolveDepFidproj pm.ProjectDirectory dRel with
                            | Some depFp -> collectSources (normalizePath depFp) FileOwnership.Library false
                            | None -> ()
                        for rel in pm.SourceFiles do
                            match resolveSourcePath pm.ProjectDirectory rel with
                            | Some full ->
                                let fNorm = normalizePath full
                                if isRoot then ownedFiles.Add(fNorm)
                                if seenFiles.Add(fNorm) then
                                    let isSig =
                                        fNorm.EndsWith(".clefi", StringComparison.OrdinalIgnoreCase) ||
                                        fNorm.EndsWith(".fsi", StringComparison.OrdinalIgnoreCase)
                                    allUnits.Add((fNorm, isSig, ownership))
                            | None -> ()

            collectSources normFp FileOwnership.Owned true

            let dp =
                { FidprojPath = normFp
                  Manifest = m
                  Platform = profile
                  DependencyFidprojs = directDeps.ToArray()
                  DependencyNames = directDepNames.ToArray()
                  OwnedSourceFiles = ownedFiles.ToArray()
                  AllSourceUnitsMeta = allUnits.ToArray() }
            projects.[normFp] <- dp
            stageManifestInBuilder normFp

            for fNorm in dp.OwnedSourceFiles do
                fileOwners.[fNorm] <- normFp
                stageFileInBuilder fNorm

            for (fNorm, _, _) in dp.AllSourceUnitsMeta do
                stageFileInBuilder fNorm
                let mutable list = Unchecked.defaultof<ResizeArray<string>>
                if not (fileToAllProjects.TryGetValue(fNorm, &list)) then
                    list <- ResizeArray<string>()
                    fileToAllProjects.[fNorm] <- list
                if not (list.Exists(fun x -> String.Equals(x, normFp, StringComparison.OrdinalIgnoreCase))) then
                    list.Add(normFp)

        currentSnapshot <- snapBuilder.ToSnapshot()

    let demandProject (normFidproj: string) : CheckedProjectEntry option =
        if not (projects.ContainsKey(normFidproj)) then None
        else
            let mutable prevEntry = Unchecked.defaultof<CheckedProjectEntry>
            let mutable prevSnap = Unchecked.defaultof<Snapshot>
            if latestChecked.TryGetValue(normFidproj, &prevEntry) &&
               latestSnapshotForProject.TryGetValue(normFidproj, &prevSnap) &&
               obj.ReferenceEquals(prevSnap, currentSnapshot) then
                Some prevEntry
            else
                try
                    let runsBefore = engine.RunsOf(projectCheckRule)
                    let session = engine.NewSession(currentSnapshot)
                    let entry = session.DemandValueSync(projectCheckRule, normFidproj)
                    let runsAfter = engine.RunsOf(projectCheckRule)
                    if runsAfter = runsBefore then
                        // Pure Ranvier.Dag memoized hit across a changed workspace snapshot — zero rule re-execution!
                        cacheHits <- cacheHits + 1
                        let hitEntry = { entry with CacheStatus = "hit" }
                        latestChecked.[normFidproj] <- hitEntry
                        latestSnapshotForProject.[normFidproj] <- currentSnapshot
                        Some hitEntry
                    else
                        latestSnapshotForProject.[normFidproj] <- currentSnapshot
                        Some entry
                with
                | :? CycleDetected ->
                    let mutable prev = Unchecked.defaultof<CheckedProjectEntry>
                    if latestChecked.TryGetValue(normFidproj, &prev) then Some prev else None
                | _ -> None

    /// Discover all `.fidproj` projects under the workspace root URI/path.
    member _.InitializeRoot(rootUriOrPath: string) : unit =
        let path = uriToFilePath rootUriOrPath
        if not (String.IsNullOrWhiteSpace(path)) && Directory.Exists(path) then
            rootDir <- Some (Path.GetFullPath(path))
            discoverAndRegister (Path.GetFullPath(path))

    member _.RootDirectory : string option = rootDir
    member _.ProjectCount : int = projects.Count
    member _.CacheHits : int = cacheHits
    member _.CacheMisses : int = cacheMisses
    member _.DagRuleRuns : int = engine.RunsOf(projectCheckRule)

    /// Record an open editor buffer override and update its `Ranvier.Dag` snapshot input.
    member _.SetOpenBuffer(uri: string, text: string) : unit =
        let normPath = normalizePath (uriToFilePath uri)
        if normPath.Length > 0 then
            clientUrisByPath.[normPath] <- uri
            let bytes = Encoding.UTF8.GetBytes(text)
            openBuffers.[normPath] <- bytes
            let inp = getFileInput normPath
            snapBuilder.Set(inp, bytes)
            currentSnapshot <- snapBuilder.ToSnapshot()

    /// Remove an open editor buffer override and revert its `Ranvier.Dag` snapshot input to disk contents.
    member _.CloseOpenBuffer(uri: string) : unit =
        let normPath = normalizePath (uriToFilePath uri)
        if normPath.Length > 0 then
            openBuffers.Remove(normPath) |> ignore
            if fileInputs.ContainsKey(normPath) then
                stageFileInBuilder normPath
                currentSnapshot <- snapBuilder.ToSnapshot()

    /// Handle `workspace/didChangeWatchedFiles` notifications cleanly.
    member _.HandleWatchedFilesChanged(changedUris: string[]) : unit =
        let mutable needsRediscover = false
        for u in changedUris do
            let normPath = normalizePath (uriToFilePath u)
            if normPath.EndsWith(".fidproj", StringComparison.OrdinalIgnoreCase) then
                needsRediscover <- true
            elif normPath.Length > 0 && not (openBuffers.ContainsKey(normPath)) then
                if fileInputs.ContainsKey(normPath) || fileOwners.ContainsKey(normPath) then
                    stageFileInBuilder normPath
        if needsRediscover then
            match rootDir with
            | Some dir -> discoverAndRegister dir
            | None -> ()
        else
            currentSnapshot <- snapBuilder.ToSnapshot()

    /// Look up the owning `.fidproj` project for a file URI and check it through `Ranvier.Dag`.
    /// Returns `Some (checkedEntry, fileIndex)` when the file belongs to a discovered `.fidproj`.
    member _.TryCheckFileInProject(uri: string) : (CheckedProjectEntry * int) option =
        let normPath = normalizePath (uriToFilePath uri)
        if normPath.Length = 0 then None
        else
            let mutable ownerFp = ""
            let targetFpOpt =
                if fileOwners.TryGetValue(normPath, &ownerFp) then Some ownerFp
                else
                    let mutable list = Unchecked.defaultof<ResizeArray<string>>
                    if fileToAllProjects.TryGetValue(normPath, &list) && list.Count > 0 then Some list.[0]
                    else None
            match targetFpOpt with
            | None -> None
            | Some fp ->
                match demandProject fp with
                | None -> None
                | Some entry ->
                    let idx =
                        entry.FilePaths
                        |> Array.tryFindIndex (fun p -> String.Equals(p, normPath, StringComparison.OrdinalIgnoreCase))
                    match idx with
                    | Some fi -> Some (entry, fi)
                    | None -> None

    /// Ensure every discovered `.fidproj` project is checked against the current `Ranvier.Dag` snapshot.
    member _.EnsureAllProjectsChecked() : CheckedProjectEntry[] =
        let ordered = projects.Keys |> Seq.toArray
        Array.Sort(ordered, StringComparer.OrdinalIgnoreCase)
        let results = ResizeArray<CheckedProjectEntry>(ordered.Length)
        for fp in ordered do
            match demandProject fp with
            | Some entry -> results.Add(entry)
            | None -> ()
        results.ToArray()

    /// Return all currently checked project entries without forcing recomputation unless needed.
    member this.GetAllCheckedProjects() : CheckedProjectEntry[] =
        this.EnsureAllProjectsChecked()

    /// Build the exact `clef/workspaceStatus` payload.
    member this.GetWorkspaceStatus(standaloneFiles: StandaloneFileSummary[]) : WorkspaceStatusPayload =
        let checkedEntries = this.EnsureAllProjectsChecked()
        let mutable totalNodes = 0
        let mutable totalObligations = 0
        let mutable totalViolated = 0

        let projStatuses = ResizeArray<WorkspaceProjectStatus>(checkedEntries.Length)
        let coveredPaths = HashSet<string>(StringComparer.OrdinalIgnoreCase)

        for entry in checkedEntries do
            let rev = entry.CheckResult.Revision
            let diags = entry.CheckResult.Diagnostics
            let diagCount = entry.CheckResult.DiagCount

            let errByFile = Array.zeroCreate<int> entry.FilePaths.Length
            let warnByFile = Array.zeroCreate<int> entry.FilePaths.Length
            for i = 0 to diagCount - 1 do
                let d = diags.[i]
                if d.FileIndex >= 0 && d.FileIndex < entry.FilePaths.Length then
                    match d.Severity with
                    | CompilerSeverity.Error -> errByFile.[d.FileIndex] <- errByFile.[d.FileIndex] + 1
                    | CompilerSeverity.Warning -> warnByFile.[d.FileIndex] <- warnByFile.[d.FileIndex] + 1
                    | _ -> ()

            let obByFile = Array.zeroCreate<int> entry.FilePaths.Length
            let violByFile = Array.zeroCreate<int> entry.FilePaths.Length
            for i = 0 to rev.Obligations.Count - 1 do
                let ob = rev.Obligations.Items.[i]
                if ob.SiteNodeId >= 0 && ob.SiteNodeId < rev.SyntaxNodeCount then
                    let fi = int rev.NodeFile.[ob.SiteNodeId]
                    if fi >= 0 && fi < entry.FilePaths.Length then
                        obByFile.[fi] <- obByFile.[fi] + 1
                        if ob.Status = PhgObligationStatus.Violated then
                            violByFile.[fi] <- violByFile.[fi] + 1

            let ownedSet = HashSet<string>(entry.Project.OwnedSourceFiles, StringComparer.OrdinalIgnoreCase)
            let filesOut = ResizeArray<WorkspaceFileStatus>(entry.FilePaths.Length)
            for fi = 0 to entry.FilePaths.Length - 1 do
                let fp = entry.FilePaths.[fi]
                coveredPaths.Add(fp) |> ignore
                if ownedSet.Count = 0 || ownedSet.Contains(fp) then
                    filesOut.Add
                        { Uri = resolveClientUri fp
                          Path = fp
                          Name = Path.GetFileName(fp)
                          ErrorCount = errByFile.[fi]
                          WarningCount = warnByFile.[fi]
                          ObligationCount = obByFile.[fi]
                          ViolatedCount = violByFile.[fi] }

            totalNodes <- totalNodes + rev.TotalNodeCount
            totalObligations <- totalObligations + rev.Obligations.Count
            totalViolated <- totalViolated + rev.Obligations.ViolatedCount

            projStatuses.Add
                { Name = entry.Project.Manifest.Name
                  FidprojPath = entry.Project.FidprojPath
                  Dir = entry.Project.Manifest.ProjectDirectory
                  Files = filesOut.ToArray()
                  CacheStatus = entry.CacheStatus
                  CachePath = entry.CachePath
                  CacheBytes = entry.CacheBytes
                  NodeCount = rev.TotalNodeCount
                  CheckMs = entry.CheckMs
                  Dependencies = entry.Project.DependencyNames }

        // Include open standalone files outside any `.fidproj` in aggregate workspace totals
        for sf in standaloneFiles do
            let norm = normalizePath sf.Path
            if not (coveredPaths.Contains(norm)) then
                totalNodes <- totalNodes + sf.NodeCount
                totalObligations <- totalObligations + sf.ObligationCount
                totalViolated <- totalViolated + sf.ViolatedCount

        { Projects = projStatuses.ToArray()
          CacheHits = cacheHits
          CacheMisses = cacheMisses
          TotalNodes = totalNodes
          TotalObligations = totalObligations
          TotalViolated = totalViolated }

    /// Rebuild the reactive `Ranvier.Dag` graph (optionally clearing on-disk `.clef/cache/*.fphgidx` files).
    member this.RebuildDag(clearCache: bool, standaloneFiles: StandaloneFileSummary[]) : WorkspaceStatusPayload =
        if clearCache then
            for kv in projects do
                let cacheDir = Path.Combine(kv.Value.Manifest.ProjectDirectory, ".clef", "cache")
                if Directory.Exists(cacheDir) then
                    try
                        for f in Directory.GetFiles(cacheDir, "*.fphgidx", SearchOption.TopDirectoryOnly) do
                            try File.Delete(f) with _ -> ()
                    with _ -> ()

        latestChecked.Clear()
        latestSnapshotForProject.Clear()
        engine.Clear()
        match rootDir with
        | Some dir -> discoverAndRegister dir
        | None -> ()
        this.GetWorkspaceStatus(standaloneFiles)
