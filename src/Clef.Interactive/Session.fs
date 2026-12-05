module Clef.Interactive.Session

open System
open System.Diagnostics
open System.IO
open System.Runtime.InteropServices
open System.Text
open ClefArena.SyntaxKinds
open ClefArena.ClefParser
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.ProjectService
open Fidelity.PHG.Mlir
open Fidelity.PHG.Mlir.SmtElisionGate
open Fidelity.PHG.Mlir.PhgMlirEmitter
open Fidelity.PHG.Mlir.NonLlvmEmitters
open Fidelity.PHG.Mlir.NativeToolchainRunner
open Clef.Interactive.HardwareBridge

/// Marker emitted once by compiler-typed native display wrappers (zero reflection, zero double-evaluation).
let [<Literal>] ValueSentinel = "__CLEFX_VAL__:"

/// Parse a CLI or `#target` target name into a normative `PlatformProfile`.
let parseTarget (raw: string) : Result<PlatformProfile, string> =
    match raw.Trim().ToLowerInvariant() with
    | "cpu" | "x86_64" | "native" | "host" -> Ok PlatformProfile.Default64
    | "jsir" | "js" | "javascript" -> Ok PlatformProfile.Jsir
    | "gpu" | "gpu-mlir" -> Ok PlatformProfile.Gpu
    | "fpga" | "circt" | "circt-hw" -> Ok PlatformProfile.Fpga
    | "npu" | "aie" | "mlir-aie" -> Ok (PlatformProfile("mlir-aie", TargetSubstrate.Npu, 64, 64))
    | "mcu" | "arm" | "cortex-m" | "cortex-m33" -> Ok PlatformProfile.Mcu32
    | other -> Error $"Unknown target '{other}'. Valid targets: cpu, jsir, gpu, fpga, npu, mcu."

/// Short display name for a `PlatformProfile`.
let targetName (profile: PlatformProfile) : string =
    match profile.Substrate with
    | TargetSubstrate.Cpu -> "cpu"
    | TargetSubstrate.Jsir -> "jsir"
    | TargetSubstrate.Gpu -> "gpu"
    | TargetSubstrate.Fpga -> "fpga"
    | TargetSubstrate.Npu -> "npu"
    | TargetSubstrate.Mcu -> "mcu"
    | TargetSubstrate.Library -> "library"

/// Deterministic numeric target identifier matching `Phase5InteractiveAndConcurrency.cs_target_id`.
let targetId (profile: PlatformProfile) : int =
    match profile.Substrate with
    | TargetSubstrate.Cpu -> 0
    | TargetSubstrate.Jsir -> 1
    | TargetSubstrate.Gpu -> 2
    | TargetSubstrate.Fpga -> 3
    | TargetSubstrate.Npu -> 4
    | TargetSubstrate.Mcu -> 5
    | TargetSubstrate.Library -> 6

/// Strip a leading UTF-8 BOM and neutralize a leading `#!...` shebang line as a line comment,
/// preserving exact 1-based line numbers (`spec/interactive-development.md` §Shebang Support).
let stripShebang (src: string) : string =
    let s = if src.Length > 0 && src.[0] = '\uFEFF' then src.Substring(1) else src
    if s.StartsWith("#!", StringComparison.Ordinal) then
        let nl = s.IndexOf('\n')
        if nl < 0 then "// " + s.Substring(2)
        else "// " + s.Substring(2, nl - 2) + s.Substring(nl)
    else s

/// Versioned interactive session state matching `Phase5InteractiveAndConcurrency.ClefxSession`:
///   - `Revision` (`cs_rev`): monotonically incremented on every check, target change, or reset.
///   - `Target` (`cs_target_id`): explicit platform substrate & NTU bit-widths.
///   - `LastCheckOk` (`cs_checked_ok`): whether the latest check passed at `Revision`.
///   - `LastExecutedRev` (`cs_executed_rev`): revision of the last completed native execution (`None` after check or target change).
type ClefxSession =
    { mutable Revision: int
      mutable Target: PlatformProfile
      AccumulatedDecls: ResizeArray<string>
      mutable LastCheckOk: bool
      mutable LastExecutedRev: int option
      mutable LastCheckResult: CheckResult option
      mutable SourceOrigin: string }

let createSession (target: PlatformProfile) (origin: string) : ClefxSession =
    { Revision = 0
      Target = target
      AccumulatedDecls = ResizeArray<string>()
      LastCheckOk = false
      LastExecutedRev = None
      LastCheckResult = None
      SourceOrigin = origin }

/// `Phase5InteractiveAndConcurrency.clefx_check`:
/// Checking updates `LastCheckOk`, advances `Revision`, and NEVER fabricates native execution (`LastExecutedRev <- None`).
let recordCheck (session: ClefxSession) (ok: bool) (res: CheckResult option) : unit =
    session.Revision <- session.Revision + 1
    session.LastCheckOk <- ok
    session.LastExecutedRev <- None
    session.LastCheckResult <- res

/// `Phase5InteractiveAndConcurrency.clefx_set_target`:
/// Changing target advances `Revision` and invalidates all target-dependent check & execution products.
let setTarget (session: ClefxSession) (newTarget: PlatformProfile) : unit =
    session.Revision <- session.Revision + 1
    session.Target <- newTarget
    session.LastCheckOk <- false
    session.LastExecutedRev <- None
    session.LastCheckResult <- None

/// Reset all accumulated declarations and invalidate session products.
let resetSession (session: ClefxSession) : unit =
    session.AccumulatedDecls.Clear()
    session.Revision <- session.Revision + 1
    session.LastCheckOk <- false
    session.LastExecutedRev <- None
    session.LastCheckResult <- None
    session.SourceOrigin <- "<repl>"

/// Record completed native execution at the current checked revision.
let recordExecuted (session: ClefxSession) : unit =
    if session.LastCheckOk then
        session.LastExecutedRev <- Some session.Revision

let formatSessionStatus (session: ClefxSession) : string =
    let execStr =
        match session.LastExecutedRev with
        | Some r -> $"rev#{r}"
        | None -> "none"
    $"rev={session.Revision} target={targetName session.Target}({session.Target.PlatformId},{session.Target.RegisterBits}b) checked={session.LastCheckOk} executed={execStr}"

/// Format all compiler diagnostics from a `CheckResult`.
let formatDiagnostics (res: CheckResult) : string[] =
    Array.init res.DiagCount (fun i -> res.FormatDiag(i))

/// Indent every non-empty line of `text` by `spaces` spaces.
let private indentLines (spaces: int) (text: string) : string =
    let pad = String(' ', spaces)
    let lines = text.Replace("\r\n", "\n").Split('\n')
    let sb = StringBuilder(text.Length + lines.Length * spaces)
    for i = 0 to lines.Length - 1 do
        if i > 0 then sb.Append('\n') |> ignore
        if lines.[i].Length > 0 then
            sb.Append(pad).Append(lines.[i]) |> ignore
    sb.ToString()

let private extractBindingName (a: ParseArena) (bindLocalId: int) : string =
    if bindLocalId < 0 || bindLocalId >= a.NodeCount then ""
    else
        let n = a.Nodes.[bindLocalId]
        if n.Right < 1 then ""
        else
            let patId = a.Extra.[n.Left]
            let rec go (pid: int) =
                if pid < 0 || pid >= a.NodeCount then ""
                else
                    let p = a.Nodes.[pid]
                    match byte (p.Header &&& 0xFF) with
                    | NodeKind.PatNamed when p.Token >= 0 && p.Token < a.TokenCount -> a.TokenText(p.Token)
                    | NodeKind.PatTyped | NodeKind.PatParen -> go p.Left
                    | NodeKind.PatLongIdent when p.Right >= 1 ->
                        let fl = byte ((p.Header >>> 8) &&& 0xFF)
                        let tok =
                            if fl = 0uy then a.Extra.[p.Left + p.Right - 1]
                            elif fl = 1uy || fl = 2uy then
                                let h = a.Nodes.[a.Extra.[p.Left]]
                                if byte (h.Header &&& 0xFF) = NodeKind.ExprLongIdent && h.Right >= 1 then
                                    a.Extra.[h.Left + h.Right - 1]
                                else h.Token
                            else p.Token
                        if tok >= 0 && tok < a.TokenCount then a.TokenText(tok) else ""
                    | _ -> ""
            go patId

let private bindingHasEntryPointAttr (a: ParseArena) (bindLocalId: int) : bool =
    if bindLocalId < 0 || bindLocalId >= a.NodeCount then false
    else
        let n = a.Nodes.[bindLocalId]
        if n.Right < 3 then false
        else
            let attrsId = a.Extra.[n.Left + 2]
            if attrsId < 0 || attrsId >= a.NodeCount then false
            else
                let an = a.Nodes.[attrsId]
                if byte (an.Header &&& 0xFF) <> NodeKind.AttributeList then false
                else
                    let mutable found = false
                    for i = 0 to an.Right - 1 do
                        let attrId = a.Extra.[an.Left + i]
                        if attrId >= 0 && attrId < a.NodeCount then
                            let attr = a.Nodes.[attrId]
                            if attr.Token >= 0 && attr.Token < a.TokenCount then
                                let nm = a.TokenText(attr.Token)
                                if nm = "EntryPoint" || nm = "EntryPointAttribute" then
                                    found <- true
                    found

/// Parsed top-level structure of a Clef snippet or `.clefx` script.
type TopLevelAnalysis =
    { HasEntryPoint: bool
      DeclChunks: string[]
      DoExprChunks: string[]
      ParseOk: bool }

let private collectTopLevelItems (a: ParseArena) : int[] =
    if a.Root < 0 || a.Root >= a.NodeCount then Array.empty
    else
        let root = a.Nodes.[a.Root]
        let items = ResizeArray<int>()
        if byte (root.Header &&& 0xFF) = NodeKind.File then
            for i = 0 to root.Right - 1 do
                let cid = a.Extra.[root.Left + i]
                if cid >= 0 && cid < a.NodeCount then
                    let cn = a.Nodes.[cid]
                    let ck = byte (cn.Header &&& 0xFF)
                    if ck = NodeKind.Module || ck = NodeKind.Namespace then
                        for j = 0 to cn.Right - 1 do
                            items.Add(a.Extra.[cn.Left + j])
                    else
                        items.Add(cid)
        items.ToArray()

let private minByteStartInRange (a: ParseArena) (loNode: int) (hiNode: int) : int =
    let mutable minPos = Int32.MaxValue
    let startN = max 0 loNode
    let endN = min (a.NodeCount - 1) hiNode
    for u = startN to endN do
        let nd = a.Nodes.[u]
        if nd.Token >= 0 && nd.Token < a.TokenCount then
            let s = a.Tokens.[nd.Token].Start
            if s < minPos then minPos <- s
    minPos

/// Analyze a Clef source string using `ClefArena.ClefParser` to detect `[<EntryPoint>]`/`main`
/// and separate top-level declarations from top-level `DoDecl` statements/expressions.
let analyzeTopLevel (cleanSrc: string) : TopLevelAnalysis =
    let bytes = Encoding.UTF8.GetBytes(cleanSrc)
    let a = parseImplementationFile bytes
    let items = collectTopLevelItems a
    if items.Length = 0 then
        { HasEntryPoint = false
          DeclChunks = Array.empty
          DoExprChunks = Array.empty
          ParseOk = a.Ok }
    else
        let mutable hasEp = false
        let starts = Array.zeroCreate<int> items.Length
        let mutable prevId = -1
        for i = 0 to items.Length - 1 do
            let cid = items.[i]
            let s = minByteStartInRange a (prevId + 1) cid
            starts.[i] <- if s = Int32.MaxValue then 0 else s
            if cid >= 0 && cid < a.NodeCount then
                let cn = a.Nodes.[cid]
                if byte (cn.Header &&& 0xFF) = NodeKind.LetDecl then
                    for bi = 0 to cn.Right - 1 do
                        let bid = a.Extra.[cn.Left + bi]
                        if bindingHasEntryPointAttr a bid || extractBindingName a bid = "main" then
                            hasEp <- true
            prevId <- cid

        // Ensure monotonically non-decreasing slice boundaries
        for i = 1 to starts.Length - 1 do
            if starts.[i] < starts.[i - 1] then starts.[i] <- starts.[i - 1]

        let decls = ResizeArray<string>()
        let doExprs = ResizeArray<string>()
        for i = 0 to items.Length - 1 do
            let cid = items.[i]
            let s0 = starts.[i]
            let s1 = if i + 1 < items.Length then starts.[i + 1] else bytes.Length
            let slice =
                if s1 > s0 then Encoding.UTF8.GetString(bytes, s0, s1 - s0).Trim()
                else ""
            if slice.Length > 0 && cid >= 0 && cid < a.NodeCount then
                let ck = byte (a.Nodes.[cid].Header &&& 0xFF)
                if ck = NodeKind.DoDecl then
                    // Strip leading `do` keyword if present so expression can be bound cleanly
                    let exprText =
                        let cn = a.Nodes.[cid]
                        if cn.Token >= 0 && cn.Token < a.TokenCount && byte (a.Tokens.[cn.Token].Pack &&& 0xFFu) = TokKind.KwDo then
                            let afterDo = a.Tokens.[cn.Token].Start + a.Tokens.[cn.Token].Length
                            if s1 > afterDo then Encoding.UTF8.GetString(bytes, afterDo, s1 - afterDo).Trim()
                            else slice
                        else slice
                    if exprText.Length > 0 then doExprs.Add(exprText)
                else
                    decls.Add(slice)

        { HasEntryPoint = hasEp
          DeclChunks = decls.ToArray()
          DoExprChunks = doExprs.ToArray()
          ParseOk = a.Ok }

/// Extract top-level declared bindings, types, and signatures with their compiler-inferred NTU types.
let extractTopLevelTypes (res: CheckResult) : (string * string * string)[] =
    let rev = res.Revision
    let ts = rev.Types
    let out = ResizeArray<string * string * string>()
    for f = 0 to rev.FileCount - 1 do
        let a = res.FileArenas.[f]
        let fBase = rev.FileNodeBases.[f]
        let items = collectTopLevelItems a
        for cid in items do
            if cid >= 0 && cid < a.NodeCount then
                let cn = a.Nodes.[cid]
                match byte (cn.Header &&& 0xFF) with
                | NodeKind.LetDecl ->
                    for bi = 0 to cn.Right - 1 do
                        let bid = a.Extra.[cn.Left + bi]
                        let nm = extractBindingName a bid
                        if nm.Length > 0 && nm <> "_" && not (nm.StartsWith("__clefx_", StringComparison.Ordinal)) then
                            let g = fBase + bid
                            let tyId =
                                let t0 = rev.NodeType.[g]
                                if ts.KindOf(t0) <> PhgTypeKind.Unknown then t0
                                elif a.Nodes.[bid].Right >= 1 then rev.NodeType.[fBase + a.Extra.[a.Nodes.[bid].Left]]
                                else t0
                            out.Add(("val", nm, ts.FormatType(tyId)))
                | NodeKind.TypesDecl ->
                    for ti = 0 to cn.Right - 1 do
                        let tid = a.Extra.[cn.Left + ti]
                        if tid >= 0 && tid < a.NodeCount then
                            let tn = a.Nodes.[tid]
                            let nm = if tn.Token >= 0 && tn.Token < a.TokenCount then a.TokenText(tn.Token) else "<type>"
                            out.Add(("type", nm, "type"))
                | NodeKind.SignatureDecl ->
                    let sigTok = int ((uint32 cn.Header) >>> 16)
                    let nm =
                        if sigTok >= 0 && sigTok < a.TokenCount then a.TokenText(sigTok)
                        else "<anonymous>"
                    out.Add(("signature", nm, "module signature"))
                | NodeKind.NestedModule ->
                    let nm = if cn.Token >= 0 && cn.Token < a.TokenCount then a.TokenText(cn.Token) else "<module>"
                    out.Add(("module", nm, "module"))
                | _ -> ()
    out.ToArray()

/// Find the compiler-inferred NTU type ID of the last top-level `DoDecl` expression in `res`.
let findLastDoExprType (res: CheckResult) : struct (byte * string) =
    let rev = res.Revision
    let ts = rev.Types
    let mutable lastTyId = PrimType.Unit
    for f = 0 to rev.FileCount - 1 do
        let a = res.FileArenas.[f]
        let fBase = rev.FileNodeBases.[f]
        let items = collectTopLevelItems a
        for cid in items do
            if cid >= 0 && cid < a.NodeCount then
                let cn = a.Nodes.[cid]
                if byte (cn.Header &&& 0xFF) = NodeKind.DoDecl then
                    let exprLocal = cn.Left
                    let ty =
                        if exprLocal >= 0 && exprLocal < a.NodeCount then rev.NodeType.[fBase + exprLocal]
                        else rev.NodeType.[fBase + cid]
                    lastTyId <- ty
    let r = ts.Find(lastTyId)
    struct (ts.KindOf(r), ts.FormatType(r))

/// Join accumulated declarations into a single Clef source string.
let buildAccumulatedSource (session: ClefxSession) : string =
    if session.AccumulatedDecls.Count = 0 then ""
    else String.Join("\n", session.AccumulatedDecls)

/// Wrap top-level declarations + statements/expressions into a native CPU `[<EntryPoint>]` program
/// using compiler-known NTU type-directed formatting (zero reflection, zero double-evaluation).
let private buildCpuWrappedSource
    (decls: string[])
    (doExprs: string[])
    (lastKind: byte)
    (emitResultSentinel: bool)
    : string =
    let sb = StringBuilder()
    for d in decls do
        sb.Append(d).Append('\n') |> ignore
    sb.Append("[<EntryPoint>]\nlet main _ =\n") |> ignore
    if doExprs.Length = 0 then
        sb.Append("    0\n") |> ignore
    else
        for i = 0 to doExprs.Length - 2 do
            sb.Append(indentLines 4 doExprs.[i]).Append('\n') |> ignore
        let lastExpr = doExprs.[doExprs.Length - 1]
        if not emitResultSentinel || lastKind = PhgTypeKind.Unit then
            sb.Append(indentLines 4 lastExpr).Append('\n') |> ignore
            sb.Append("    0\n") |> ignore
        else
            // Single-evaluation binding: user computation runs exactly once.
            sb.Append("    let __clefx_val =\n") |> ignore
            sb.Append(indentLines 8 lastExpr).Append('\n') |> ignore
            if isIntegerKind lastKind then
                sb.Append($"    Console.write \"{ValueSentinel}\"\n") |> ignore
                sb.Append("    Console.writeln (Format.int __clefx_val)\n") |> ignore
            elif lastKind = PhgTypeKind.Float32 || lastKind = PhgTypeKind.Float64 then
                sb.Append($"    Console.write \"{ValueSentinel}\"\n") |> ignore
                sb.Append("    Console.writeln (Format.float __clefx_val)\n") |> ignore
            elif lastKind = PhgTypeKind.Bool then
                sb.Append($"    Console.write \"{ValueSentinel}\"\n") |> ignore
                sb.Append("    if __clefx_val then Console.writeln \"true\" else Console.writeln \"false\"\n") |> ignore
            elif lastKind = PhgTypeKind.String then
                sb.Append($"    Console.write \"{ValueSentinel}\"\n") |> ignore
                sb.Append("    Console.writeln __clefx_val\n") |> ignore
            else
                // Compound / function / opaque NTU value: keep evaluated once, display type only (no reflection).
                sb.Append("    let _ = __clefx_val\n") |> ignore
            sb.Append("    0\n") |> ignore
    sb.ToString()

/// Wrap top-level declarations + expressions for JSIR module emission.
let private buildJsirWrappedSource (decls: string[]) (doExprs: string[]) : string =
    let sb = StringBuilder()
    for d in decls do
        sb.Append(d).Append('\n') |> ignore
    if doExprs.Length > 0 then
        sb.Append("let __clefx_eval _u =\n") |> ignore
        for i = 0 to doExprs.Length - 2 do
            sb.Append("    let _ =\n").Append(indentLines 8 doExprs.[i]).Append('\n') |> ignore
        sb.Append(indentLines 4 doExprs.[doExprs.Length - 1]).Append('\n') |> ignore
    sb.ToString()

/// Emit target-specific IR text for a checked `CheckResult` under `target`.
let emitTargetIr (res: CheckResult) (target: PlatformProfile) (moduleName: string) : Result<string, string> =
    if res.HasErrors then
        Error "Target IR emission refused: compilation unit contains CCS errors."
    else
        match target.Substrate with
        | TargetSubstrate.Cpu | TargetSubstrate.Mcu | TargetSubstrate.Library ->
            let smtOutcome =
                if res.Revision.Obligations.Count > 0 then
                    match runSmtElisionGate res.Revision with
                    | Ok s -> enforceFrontendSatTrap s
                    | Error _ -> Ok SmtElisionResult.Empty
                else Ok SmtElisionResult.Empty
            match smtOutcome with
            | Error trapMsg -> Error trapMsg
            | Ok smtRes ->
                let mutable smt = smtRes
                let bundle = emitPortableMlirDetailed res target &smt moduleName
                if bundle.UnsupportedDiagnostics.Length > 0 then
                    Error ("Unsupported MLIR lowering constructs:\n" + String.Join("\n", bundle.UnsupportedDiagnostics))
                else
                    match verifyPortableMlirNoLlvmDialect (ReadOnlySpan<byte>(bundle.PortableMlir)) with
                    | Error e -> Error e
                    | Ok () -> Ok (Encoding.UTF8.GetString(bundle.PortableMlir))
        | TargetSubstrate.Jsir ->
            match emitJsirModule res with
            | Ok art -> Ok art.ModuleCode
            | Error e -> Error e
        | TargetSubstrate.Gpu ->
            match emitGpuMlirModule res with
            | Ok bytes -> Ok (Encoding.UTF8.GetString(bytes))
            | Error e -> Error e
        | TargetSubstrate.Fpga ->
            match emitCirctMlirModule res with
            | Ok bytes -> Ok (Encoding.UTF8.GetString(bytes))
            | Error e -> Error e
        | TargetSubstrate.Npu ->
            match emitMlirAieModule res with
            | Ok bytes -> Ok (Encoding.UTF8.GetString(bytes))
            | Error e -> Error e

/// Execute an emitted ES2022 JSIR module on `node` and capture stdout/stderr/exit code.
let private runJsirOnNode (artifact: JsirArtifact) (isEvalMode: bool) : Result<NativeRunResult, string> =
    let tempDir = Path.Combine(Path.GetTempPath(), "clefx_jsir_" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory(tempDir) |> ignore
    let modPath = Path.Combine(tempDir, "module.mjs")
    let runnerPath = Path.Combine(tempDir, "runner.mjs")
    try
        try
            File.WriteAllText(modPath, artifact.ModuleCode, UTF8Encoding(false))
            let fileUri = Uri(modPath).AbsoluteUri
            let runnerCode =
                if isEvalMode then
                    $"import * as m from '{fileUri}';\n" +
                    "const fmt = (v) => (typeof v === 'object' ? JSON.stringify(v) : String(v));\n" +
                    "if (typeof m.__clefx_eval === 'function') {\n" +
                    "  const v = m.__clefx_eval(0);\n" +
                    $"  process.stdout.write('{ValueSentinel}' + fmt(v) + '\\n');\n" +
                    "} else if ('__clefx_eval' in m) {\n" +
                    $"  process.stdout.write('{ValueSentinel}' + fmt(m.__clefx_eval) + '\\n');\n" +
                    "} else if (typeof m.main === 'function') {\n" +
                    "  const v = m.main(0);\n" +
                    $"  process.stdout.write('{ValueSentinel}' + fmt(v) + '\\n');\n" +
                    "} else if ('main' in m) {\n" +
                    $"  process.stdout.write('{ValueSentinel}' + fmt(m.main) + '\\n');\n" +
                    "}\n"
                else
                    $"import * as m from '{fileUri}';\n" +
                    "const fmt = (v) => (typeof v === 'object' ? JSON.stringify(v) : String(v));\n" +
                    "if (typeof m.main === 'function') {\n" +
                    "  const v = m.main(0);\n" +
                    "  if (v !== undefined) process.stdout.write(fmt(v) + '\\n');\n" +
                    "} else if (typeof m.__clefx_eval === 'function') {\n" +
                    "  const v = m.__clefx_eval(0);\n" +
                    "  if (v !== undefined) process.stdout.write(fmt(v) + '\\n');\n" +
                    "} else if ('main' in m) {\n" +
                    "  process.stdout.write(fmt(m.main) + '\\n');\n" +
                    "}\n"
            File.WriteAllText(runnerPath, runnerCode, UTF8Encoding(false))
            let psi = ProcessStartInfo("node", $"\"{runnerPath}\"")
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            use proc = new Process()
            proc.StartInfo <- psi
            if not (proc.Start()) then
                Error "Failed to start 'node' for JSIR execution."
            else
                let outTask = proc.StandardOutput.ReadToEndAsync()
                let errTask = proc.StandardError.ReadToEndAsync()
                if not (proc.WaitForExit(15000)) then
                    try proc.Kill(true) with _ -> ()
                    Error "JSIR execution timed out on node after 15000 ms."
                else
                    outTask.Wait()
                    errTask.Wait()
                    Ok { ExitCode = proc.ExitCode; Stdout = outTask.Result; Stderr = errTask.Result }
        with ex ->
            Error $"JSIR node execution failed: {ex.Message}"
    finally
        try
            if File.Exists(modPath) then File.Delete(modPath)
            if File.Exists(runnerPath) then File.Delete(runnerPath)
            if Directory.Exists(tempDir) then Directory.Delete(tempDir, true)
        with _ -> ()

/// Compile and natively execute a checked CPU `CheckResult` via `PhgMlirEmitter` + `NativeToolchainRunner`.
let private compileAndExecuteCpu (res: CheckResult) (target: PlatformProfile) (moduleName: string) : Result<NativeRunResult, string> =
    let smtOutcome =
        if res.Revision.Obligations.Count > 0 then
            match runSmtElisionGate res.Revision with
            | Ok s -> enforceFrontendSatTrap s
            | Error _ -> Ok SmtElisionResult.Empty
        else Ok SmtElisionResult.Empty
    match smtOutcome with
    | Error trapMsg -> Error trapMsg
    | Ok smtRes ->
        let mutable smt = smtRes
        let bundle = emitPortableMlirDetailed res target &smt moduleName
        if bundle.UnsupportedDiagnostics.Length > 0 then
            Error ("Unsupported native lowering constructs:\n" + String.Join("\n", bundle.UnsupportedDiagnostics))
        else
            match verifyPortableMlirNoLlvmDialect (ReadOnlySpan<byte>(bundle.PortableMlir)) with
            | Error e -> Error e
            | Ok () ->
                match discoverToolchain () with
                | Error e -> Error e
                | Ok tools ->
                    match lowerMlirToLlvmIr tools bundle.PortableMlir bundle.PointerBits with
                    | Error e -> Error e
                    | Ok llvmIr ->
                        if RuntimeInformation.IsOSPlatform(OSPlatform.Windows) then
                            compileAndRunWindowsEx tools llvmIr ""
                        else
                            compileAndRunLinuxElf tools llvmIr ""

/// Split captured stdout into `(userStdout, formattedSentinelValue option)`.
let splitSentinelOutput (rawStdout: string) : struct (string * string option) =
    let idx = rawStdout.LastIndexOf(ValueSentinel, StringComparison.Ordinal)
    if idx < 0 then
        struct (rawStdout, None)
    else
        let before = rawStdout.Substring(0, idx)
        let after = rawStdout.Substring(idx + ValueSentinel.Length).TrimEnd('\r', '\n')
        struct (before, Some after)

/// Result of compiling/evaluating a script, `--eval` snippet, or REPL expression.
type ExecOutcome =
    | CheckedOnly of CheckResult
    | EmittedIr of CheckResult * string
    | HardwareBridged of CheckResult * HardwareBridgeResult
    | Executed of CheckResult * NativeRunResult * struct (byte * string) option
    | CheckFailed of CheckResult
    | TargetUnsupported of string
    | PipelineError of string

/// Check if a snippet that failed top-level module parsing (e.g. `let x = 2 in x + 1`)
/// parses cleanly as a local expression inside a function body.
let private parsesAsLocalExpr (snippet: string) : bool =
    let probe = "let __clefx_probe _ =\n" + indentLines 4 snippet + "\n"
    let a = parseImplementationFile (Encoding.UTF8.GetBytes(probe))
    a.Ok

/// Extract the NTU type of the body of `let __clefx_probe _ = <expr>` from a checked probe.
let private findProbeExprType (res: CheckResult) : struct (byte * string) =
    let rev = res.Revision
    let ts = rev.Types
    let mutable tyId = PrimType.Unit
    for f = 0 to rev.FileCount - 1 do
        let a = res.FileArenas.[f]
        let fBase = rev.FileNodeBases.[f]
        let items = collectTopLevelItems a
        for cid in items do
            if cid >= 0 && cid < a.NodeCount && byte (a.Nodes.[cid].Header &&& 0xFF) = NodeKind.LetDecl then
                let cn = a.Nodes.[cid]
                for bi = 0 to cn.Right - 1 do
                    let bid = a.Extra.[cn.Left + bi]
                    if extractBindingName a bid = "__clefx_probe" && a.Nodes.[bid].Right >= 2 then
                        let bodyId = a.Extra.[a.Nodes.[bid].Left + 1]
                        if bodyId >= 0 && bodyId < a.NodeCount then
                            tyId <- rev.NodeType.[fBase + bodyId]
    let r = ts.Find(tyId)
    struct (ts.KindOf(r), ts.FormatType(r))

/// Compile and optionally execute a `.clefx` script or `--eval` program through the single semantic pipeline.
let runProgram
    (session: ClefxSession)
    (rawSource: string)
    (fileName: string)
    (checkOnly: bool)
    (emitIr: bool)
    (isEvalMode: bool)
    : ExecOutcome =
    let cleanSrc = stripShebang rawSource
    let rawAnalysis = analyzeTopLevel cleanSrc
    let isLocalExpr = isEvalMode && not rawAnalysis.ParseOk && parsesAsLocalExpr cleanSrc
    let analysis =
        if isLocalExpr then
            { HasEntryPoint = false
              DeclChunks = Array.empty
              DoExprChunks = [| cleanSrc.Trim() |]
              ParseOk = true }
        else rawAnalysis
    let target = session.Target
    session.SourceOrigin <- fileName

    // First pass: check source via CCS under explicit target profile
    let checkSrc =
        if isLocalExpr then "let __clefx_probe _ =\n" + indentLines 4 (cleanSrc.Trim()) + "\n"
        else cleanSrc
    let initialBytes = Encoding.UTF8.GetBytes(checkSrc)
    let checkRes = parseAndCheckWithPlatform initialBytes fileName target
    recordCheck session (not checkRes.HasErrors) (Some checkRes)

    if checkRes.HasErrors then
        CheckFailed checkRes
    elif checkOnly then
        CheckedOnly checkRes
    else
        let lastExprInfo =
            if isLocalExpr then Some (findProbeExprType checkRes)
            elif analysis.DoExprChunks.Length > 0 then Some (findLastDoExprType checkRes)
            else None

        // Build target-ready source when wrapping is required
        let needsCpuWrap =
            target.Substrate = TargetSubstrate.Cpu &&
            not analysis.HasEntryPoint &&
            (not emitIr || analysis.DoExprChunks.Length > 0)
        let needsJsirWrap =
            target.Substrate = TargetSubstrate.Jsir &&
            not analysis.HasEntryPoint &&
            analysis.DoExprChunks.Length > 0

        let effectiveCheck =
            if needsCpuWrap then
                let lastKind =
                    match lastExprInfo with
                    | Some (struct (k, _)) -> k
                    | None -> PhgTypeKind.Unit
                let wrapped = buildCpuWrappedSource analysis.DeclChunks analysis.DoExprChunks lastKind (isEvalMode || lastKind <> PhgTypeKind.Unit)
                let wRes = parseAndCheckWithPlatform (Encoding.UTF8.GetBytes(wrapped)) fileName target
                if wRes.HasErrors then wRes
                else
                    session.LastCheckResult <- Some wRes
                    wRes
            elif needsJsirWrap then
                let wrapped = buildJsirWrappedSource analysis.DeclChunks analysis.DoExprChunks
                let wRes = parseAndCheckWithPlatform (Encoding.UTF8.GetBytes(wrapped)) fileName target
                if wRes.HasErrors then wRes
                else
                    session.LastCheckResult <- Some wRes
                    wRes
            else checkRes

        if effectiveCheck.HasErrors then
            CheckFailed effectiveCheck
        elif emitIr then
            match emitTargetIr effectiveCheck target (Path.GetFileNameWithoutExtension(fileName)) with
            | Ok ir -> EmittedIr (effectiveCheck, ir)
            | Error e -> PipelineError e
        else
            match target.Substrate with
            | TargetSubstrate.Cpu ->
                match compileAndExecuteCpu effectiveCheck target (Path.GetFileNameWithoutExtension(fileName)) with
                | Ok runRes ->
                    recordExecuted session
                    Executed (effectiveCheck, runRes, lastExprInfo)
                | Error e -> PipelineError e
            | TargetSubstrate.Jsir ->
                match emitJsirModule effectiveCheck with
                | Error e -> PipelineError e
                | Ok art ->
                    match runJsirOnNode art isEvalMode with
                    | Ok runRes ->
                        recordExecuted session
                        Executed (effectiveCheck, runRes, lastExprInfo)
                    | Error e -> PipelineError e
            | TargetSubstrate.Gpu | TargetSubstrate.Fpga | TargetSubstrate.Npu | TargetSubstrate.Mcu ->
                // Run the real hardware verification/lowering bridge honestly without fabricating execution.
                let modName = Path.GetFileNameWithoutExtension(fileName)
                match emitTargetIr effectiveCheck target modName with
                | Error e -> TargetUnsupported e
                | Ok ir ->
                    match runHardwareBridge target ir modName with
                    | Ok hw -> HardwareBridged (effectiveCheck, hw)
                    | Error e -> PipelineError e
            | TargetSubstrate.Library ->
                TargetUnsupported "Target 'library' has no executable entry point."

/// Result of a REPL submission (declaration commitment or expression evaluation).
type ReplSubmitOutcome =
    | DeclCommitted of CheckResult * (string * string * string)[]
    | ExprEvaluated of CheckResult * NativeRunResult * struct (byte * string)
    | SubmitCheckFailed of CheckResult
    | SubmitTargetCannotExecute of string
    | SubmitError of string

/// Submit a single REPL snippet: declarations are typechecked and committed (without fabricating execution);
/// expressions are typechecked and evaluated natively once using compiler-known NTU type formatting.
let submitReplInput (session: ClefxSession) (rawSnippet: string) : ReplSubmitOutcome =
    let snippet =
        let t = rawSnippet.Trim()
        if t.EndsWith(";;", StringComparison.Ordinal) then t.Substring(0, t.Length - 2).Trim()
        else t

    if String.IsNullOrWhiteSpace(snippet) then
        SubmitError "Empty submission."
    else
        let analysis = analyzeTopLevel snippet
        let priorDecls = session.AccumulatedDecls.ToArray()
        let revFile = $"<repl:rev{session.Revision + 1}>"

        if analysis.DoExprChunks.Length = 0 && analysis.DeclChunks.Length > 0 && analysis.ParseOk then
            // Pure declaration submission: check accumulated + new decl (including Option A CCS8350 SMT gate!),
            // committing into `AccumulatedDecls` ONLY on clean admission so failing decls never poison the session.
            let candidateDecls = Array.append priorDecls [| snippet |]
            let combinedSrc = String.Join("\n", candidateDecls)
            let checkRes = parseAndCheckWithPlatform (Encoding.UTF8.GetBytes(combinedSrc)) revFile session.Target
            if checkRes.HasErrors then
                recordCheck session false (Some checkRes)
                SubmitCheckFailed checkRes
            else
                let smtTrap =
                    if checkRes.Revision.Obligations.Count > 0 then
                        match runSmtElisionGate checkRes.Revision with
                        | Ok s -> enforceFrontendSatTrap s
                        | Error _ -> Ok SmtElisionResult.Empty
                    else Ok SmtElisionResult.Empty
                match smtTrap with
                | Error trapMsg ->
                    recordCheck session false (Some checkRes)
                    SubmitError trapMsg
                | Ok _ ->
                    recordCheck session true (Some checkRes)
                    session.AccumulatedDecls.Add(snippet)
                    let allTypes = extractTopLevelTypes checkRes
                    // Report newly introduced items (from standalone parse count or tail slice)
                    let newAnalysisRes = parseAndCheckWithPlatform (Encoding.UTF8.GetBytes(snippet)) revFile session.Target
                    let newNames =
                        if not newAnalysisRes.HasErrors then
                            extractTopLevelTypes newAnalysisRes |> Array.map (fun (_, nm, _) -> nm) |> Set.ofArray
                        else Set.empty
                    let reported =
                        if newNames.IsEmpty then allTypes
                        else allTypes |> Array.filter (fun (_, nm, _) -> newNames.Contains nm)
                    DeclCommitted (checkRes, if reported.Length > 0 then reported else allTypes)
        else
            // Expression (or mixed decl + expr) submission: check first, then execute natively once.
            let isLocalExpr = not analysis.ParseOk && parsesAsLocalExpr snippet
            let effDecls = if isLocalExpr then priorDecls else Array.append priorDecls analysis.DeclChunks
            let effExprs =
                if isLocalExpr then [| snippet |]
                elif analysis.DoExprChunks.Length > 0 then analysis.DoExprChunks
                else [| snippet |]
            let combinedSrc =
                if isLocalExpr then
                    let prefix = if priorDecls.Length = 0 then "" else String.Join("\n", priorDecls) + "\n"
                    prefix + "let __clefx_probe _ =\n" + indentLines 4 snippet + "\n"
                elif priorDecls.Length = 0 then snippet
                else String.Join("\n", priorDecls) + "\n" + snippet
            let checkRes = parseAndCheckWithPlatform (Encoding.UTF8.GetBytes(combinedSrc)) revFile session.Target
            recordCheck session (not checkRes.HasErrors) (Some checkRes)
            if checkRes.HasErrors then
                SubmitCheckFailed checkRes
            else
                let exprType =
                    if isLocalExpr then findProbeExprType checkRes
                    else findLastDoExprType checkRes
                let struct (exprKind, _) = exprType
                match session.Target.Substrate with
                | TargetSubstrate.Cpu ->
                    let wrapped = buildCpuWrappedSource effDecls effExprs exprKind true
                    let wRes = parseAndCheckWithPlatform (Encoding.UTF8.GetBytes(wrapped)) revFile session.Target
                    if wRes.HasErrors then
                        SubmitCheckFailed wRes
                    else
                        match compileAndExecuteCpu wRes session.Target $"clefx_repl_{session.Revision}" with
                        | Ok runRes ->
                            recordExecuted session
                            ExprEvaluated (wRes, runRes, exprType)
                        | Error e -> SubmitError e
                | TargetSubstrate.Jsir ->
                    let wrapped = buildJsirWrappedSource effDecls effExprs
                    let wRes = parseAndCheckWithPlatform (Encoding.UTF8.GetBytes(wrapped)) revFile session.Target
                    if wRes.HasErrors then
                        SubmitCheckFailed wRes
                    else
                        match emitJsirModule wRes with
                        | Error e -> SubmitError e
                        | Ok art ->
                            match runJsirOnNode art true with
                            | Ok runRes ->
                                recordExecuted session
                                ExprEvaluated (wRes, runRes, exprType)
                            | Error e -> SubmitError e
                | TargetSubstrate.Gpu | TargetSubstrate.Fpga | TargetSubstrate.Npu | TargetSubstrate.Mcu | TargetSubstrate.Library ->
                    SubmitTargetCannotExecute
                        $"Target '{targetName session.Target}' cannot execute expressions directly on the host (use '#ir' to inspect lowered target IR, or '#target cpu' / '#target jsir')."

/// Re-check all accumulated session declarations under the current target (`#check`).
let recheckSession (session: ClefxSession) : Result<CheckResult, string> =
    let src = buildAccumulatedSource session
    if String.IsNullOrWhiteSpace(src) then
        recordCheck session true None
        Error "No declarations in session yet."
    else
        let revFile = $"<session:rev{session.Revision + 1}>"
        let res = parseAndCheckWithPlatform (Encoding.UTF8.GetBytes(src)) revFile session.Target
        recordCheck session (not res.HasErrors) (Some res)
        Ok res

/// Emit target IR for the current session (`#ir`), automatically re-checking if invalidated by a target change.
let emitSessionIr (session: ClefxSession) : Result<string * bool, string> =
    let src = buildAccumulatedSource session
    if String.IsNullOrWhiteSpace(src) then
        Error "No declarations in session to emit IR for."
    else
        let wasInvalidated = not session.LastCheckOk || session.LastCheckResult.IsNone
        let checkRes =
            match session.LastCheckResult with
            | Some r when session.LastCheckOk -> r
            | _ ->
                let revFile = $"<session:rev{session.Revision + 1}>"
                let r = parseAndCheckWithPlatform (Encoding.UTF8.GetBytes(src)) revFile session.Target
                recordCheck session (not r.HasErrors) (Some r)
                r
        if checkRes.HasErrors then
            Error ("CCS check failed:\n" + String.Join("\n", formatDiagnostics checkRes))
        else
            match emitTargetIr checkRes session.Target $"clefx_session_rev{session.Revision}" with
            | Ok ir -> Ok (ir, wasInvalidated)
            | Error e -> Error e
