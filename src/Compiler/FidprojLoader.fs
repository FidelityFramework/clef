module ClefCompilerService.FidprojLoader

open System
open System.IO
open ClefCompilerService.CompilerTypes

/// Parsed `.fidproj` manifest (zero external TOML/Fidelity.Data dependency!).
type FidprojManifest = {
    ProjectPath: string
    ProjectDirectory: string
    Name: string
    Version: string
    Target: TargetSubstrate
    OutputName: string
    OutputKind: string
    SourceFiles: string list
    DependencyPaths: (string * string) list
    PlatformPath: string option
    AlloyPath: string option
    RegisterBits: int
    PointerBits: int
    TargetTriple: string option
    PlatformOS: string option
    RuntimeModel: string option
    MemoryModel: string option
    LinkedLibraries: string list
    LinkedArchives: Map<string, string>
    LinkerScript: string option
    ExtraSections: Map<string, Map<string, string>>
}

let private trimQuotes (s: string) : string =
    let t = s.Trim()
    if t.Length >= 2 && ((t.[0] = '"' && t.[t.Length - 1] = '"') || (t.[0] = '\'' && t.[t.Length - 1] = '\'')) then
        t.Substring(1, t.Length - 2)
    else t

let private stripInlineComment (line: string) : string =
    let mutable inStr = false
    let mutable i = 0
    let mutable cut = line.Length
    while i < line.Length && cut = line.Length do
        let c = line.[i]
        if c = '"' then inStr <- not inStr
        elif c = '#' && not inStr then cut <- i
        i <- i + 1
    line.Substring(0, cut).Trim()

let private parseStringArray (rhs: string) : string list =
    let s = rhs.Trim()
    let inner =
        if s.StartsWith("[") && s.EndsWith("]") then s.Substring(1, s.Length - 2)
        else s
    inner.Split(',', StringSplitOptions.RemoveEmptyEntries)
    |> Array.map trimQuotes
    |> Array.filter (fun x -> x.Length > 0)
    |> Array.toList

let private parseInlinePath (rhs: string) : string option =
    let idx = rhs.IndexOf("path", StringComparison.Ordinal)
    if idx < 0 then None
    else
        let eq = rhs.IndexOf('=', idx)
        if eq < 0 then None
        else
            let rest = rhs.Substring(eq + 1).Trim()
            let stop = rest.IndexOfAny([| ','; '}' |])
            let raw = if stop >= 0 then rest.Substring(0, stop) else rest
            let p = trimQuotes raw
            if p.Length > 0 then Some p else None

/// Load and parse a `.fidproj` file directly without external TOML dependencies.
let load (fidprojPath: string) : Result<FidprojManifest, string> =
    if not (File.Exists fidprojPath) then
        Error $"Project file not found: {fidprojPath}"
    else
        try
            let fullPath = Path.GetFullPath fidprojPath
            let dir = match Path.GetDirectoryName fullPath with null -> "." | d -> d
            let lines = File.ReadAllLines fullPath
            let mutable section = ""
            let mutable name = Path.GetFileNameWithoutExtension fullPath
            let mutable version = "0.1.0"
            let mutable target = TargetSubstrate.Cpu
            let mutable outputName = name
            let mutable outputKind = "console"
            let mutable sources : string list = []
            let mutable deps : (string * string) list = []
            let mutable platformPath : string option = None
            let mutable alloyPath : string option = None
            let mutable registerBits = 64
            let mutable pointerBits = 64
            let mutable explicitRegisterBits = false
            let mutable explicitPointerBits = false
            let mutable targetTriple : string option = None
            let mutable platformOS : string option = None
            let mutable runtimeModel : string option = None
            let mutable memoryModel : string option = None
            let mutable linkedLibraries : string list = []
            let mutable linkedArchives : Map<string, string> = Map.empty
            let mutable linkerScript : string option = None
            let mutable extraSections : Map<string, Map<string, string>> = Map.empty
            let mutable inMultiLineSources = false
            let multiSources = ResizeArray<string>()

            let recordExtra sec k v =
                let secMap = extraSections |> Map.tryFind sec |> Option.defaultValue Map.empty
                extraSections <- extraSections |> Map.add sec (secMap |> Map.add k v)

            for rawLine in lines do
                let line = stripInlineComment rawLine
                if line.Length = 0 then ()
                elif inMultiLineSources then
                    let closeIdx = line.IndexOf(']')
                    let chunk = if closeIdx >= 0 then line.Substring(0, closeIdx) else line
                    for item in parseStringArray chunk do multiSources.Add(item)
                    if closeIdx >= 0 then
                        sources <- Seq.toList multiSources
                        inMultiLineSources <- false
                elif line.StartsWith("[") && line.EndsWith("]") then
                    section <- line.Substring(1, line.Length - 2).Trim().ToLowerInvariant()
                else
                    let eq = line.IndexOf('=')
                    if eq > 0 then
                        let key = line.Substring(0, eq).Trim()
                        let keyLower = key.ToLowerInvariant()
                        let rhs = line.Substring(eq + 1).Trim()
                        recordExtra section keyLower (trimQuotes rhs)
                        match section, keyLower with
                        | "package", "name" -> name <- trimQuotes rhs
                        | "package", "version" -> version <- trimQuotes rhs
                        | "compilation", "target" | "build", "target" ->
                            target <-
                                match (trimQuotes rhs).ToLowerInvariant() with
                                | "fpga" -> TargetSubstrate.Fpga
                                | "gpu" -> TargetSubstrate.Gpu
                                | "npu" -> TargetSubstrate.Npu
                                | "mcu" -> TargetSubstrate.Mcu
                                | "library" -> TargetSubstrate.Library
                                | _ -> TargetSubstrate.Cpu
                        | "compilation", "target_triple" | "build", "target_triple" | "platform", "triple" ->
                            let v = trimQuotes rhs
                            if v.Length > 0 then targetTriple <- Some v
                        | "compilation", "memory_model" | "platform", "memory_model" ->
                            let v = trimQuotes rhs
                            if v.Length > 0 then memoryModel <- Some v
                        | "platform", "os" | "compilation", "os" ->
                            let v = trimQuotes rhs
                            if v.Length > 0 then platformOS <- Some v
                        | "platform", "runtime_model" | "compilation", "runtime_model" ->
                            let v = trimQuotes rhs
                            if v.Length > 0 then runtimeModel <- Some v
                        | "build", "output" -> outputName <- trimQuotes rhs
                        | "build", "output_kind" -> outputKind <- trimQuotes rhs
                        | "build", "sources" ->
                            if rhs.Contains("]") then
                                sources <- parseStringArray rhs
                            else
                                multiSources.Clear()
                                let afterBracket = let bi = rhs.IndexOf('[') in if bi >= 0 then rhs.Substring(bi + 1) else rhs
                                for item in parseStringArray afterBracket do multiSources.Add(item)
                                inMultiLineSources <- true
                        | "link", "libraries" | "build", "libraries" ->
                            linkedLibraries <- linkedLibraries @ parseStringArray rhs
                        | "link", "linker_script" ->
                            let v = trimQuotes rhs
                            if v.Length > 0 then linkerScript <- Some v
                        | "link.archives", archKey ->
                            let v = trimQuotes rhs
                            if v.Length > 0 then linkedArchives <- Map.add key v linkedArchives
                        | "platform", "register_bits" | "compilation", "register_bits" ->
                            match Int32.TryParse(trimQuotes rhs) with true, v -> registerBits <- v; explicitRegisterBits <- true | _ -> ()
                        | "platform", "pointer_bits" | "compilation", "pointer_bits" ->
                            match Int32.TryParse(trimQuotes rhs) with true, v -> pointerBits <- v; explicitPointerBits <- true | _ -> ()
                        | "dependencies", depKey ->
                            match parseInlinePath rhs with
                            | Some p ->
                                if depKey = "platform" then platformPath <- Some p
                                elif depKey = "alloy" then alloyPath <- Some p
                                else deps <- (depKey, p) :: deps
                            | None -> ()
                        | _ -> ()

            if target = TargetSubstrate.Mcu then
                if not explicitRegisterBits then registerBits <- 32
                if not explicitPointerBits then pointerBits <- 32

            Ok {
                ProjectPath = fullPath
                ProjectDirectory = dir
                Name = name
                Version = version
                Target = target
                OutputName = outputName
                OutputKind = outputKind
                SourceFiles = sources
                DependencyPaths = List.rev deps
                PlatformPath = platformPath
                AlloyPath = alloyPath
                RegisterBits = registerBits
                PointerBits = pointerBits
                TargetTriple = targetTriple
                PlatformOS = platformOS
                RuntimeModel = runtimeModel
                MemoryModel = memoryModel
                LinkedLibraries = linkedLibraries |> List.distinct
                LinkedArchives = linkedArchives
                LinkerScript = linkerScript
                ExtraSections = extraSections
            }
        with ex ->
            Error $"Failed to load {fidprojPath}: {ex.Message}"
