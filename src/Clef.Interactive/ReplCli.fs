module Clef.Interactive.ReplCli

open System
open System.IO
open System.Runtime.InteropServices
open System.Text
open Fidelity.PHG.PhgTypeStore
open ClefCompilerService.CompilerTypes
open Clef.Interactive.HardwareBridge
open Clef.Interactive.Session

module private Ansi =
    [<DllImport("kernel32.dll", SetLastError = true)>]
    extern IntPtr private GetStdHandle(int nStdHandle)

    [<DllImport("kernel32.dll", SetLastError = true)>]
    extern bool private GetConsoleMode(IntPtr hConsoleHandle, uint32& lpMode)

    [<DllImport("kernel32.dll", SetLastError = true)>]
    extern bool private SetConsoleMode(IntPtr hConsoleHandle, uint32 dwMode)

    let private STD_OUTPUT_HANDLE = -11
    let private STD_ERROR_HANDLE = -12
    let private ENABLE_VIRTUAL_TERMINAL_PROCESSING = 0x0004u

    let private tryEnableWindowsVt (stdHandleId: int) : bool =
        if not (RuntimeInformation.IsOSPlatform(OSPlatform.Windows)) then true
        else
            try
                let handle = GetStdHandle(stdHandleId)
                if handle = IntPtr.Zero || handle = IntPtr(-1) then false
                else
                    let mutable mode = 0u
                    if not (GetConsoleMode(handle, &mode)) then false
                    elif (mode &&& ENABLE_VIRTUAL_TERMINAL_PROCESSING) <> 0u then true
                    else SetConsoleMode(handle, mode ||| ENABLE_VIRTUAL_TERMINAL_PROCESSING)
            with _ -> false

    let private envNonEmpty (name: string) : bool =
        not (String.IsNullOrEmpty(Environment.GetEnvironmentVariable(name)))

    let private envTrue (name: string) : bool =
        match Environment.GetEnvironmentVariable(name) with
        | null | "" | "0" | "false" | "False" | "FALSE" -> false
        | _ -> true

    let private envEquals (name: string) (expected: string) : bool =
        String.Equals(Environment.GetEnvironmentVariable(name), expected, StringComparison.OrdinalIgnoreCase)

    let private detectStreamColor (isRedirected: bool) (winHandle: int) (cliOverride: bool option) : bool =
        match cliOverride with
        | Some v ->
            if v then tryEnableWindowsVt winHandle |> ignore
            v
        | None ->
            // Standard NO_COLOR / FORCE_COLOR / CLICOLOR / TERM=dumb conventions
            if envNonEmpty "NO_COLOR" || envEquals "CLICOLOR" "0" || envEquals "TERM" "dumb" then
                false
            elif envTrue "FORCE_COLOR" || envTrue "CLICOLOR_FORCE" then
                tryEnableWindowsVt winHandle |> ignore
                true
            elif isRedirected then
                false
            elif RuntimeInformation.IsOSPlatform(OSPlatform.Windows) then
                if tryEnableWindowsVt winHandle then true
                else
                    envNonEmpty "WT_SESSION"
                    || envNonEmpty "ANSICON"
                    || envEquals "ConEmuANSI" "ON"
                    || envNonEmpty "TERM_PROGRAM"
                    || (match Environment.GetEnvironmentVariable("TERM") with
                        | null -> false
                        | t -> t.Contains("color", StringComparison.OrdinalIgnoreCase) || t.StartsWith("xterm", StringComparison.OrdinalIgnoreCase))
            else
                match Environment.GetEnvironmentVariable("TERM") with
                | null | "" -> false
                | _ -> true

    let mutable outEnabled = false
    let mutable errEnabled = false

    let configure (cliOverride: bool option) : unit =
        outEnabled <- detectStreamColor Console.IsOutputRedirected STD_OUTPUT_HANDLE cliOverride
        errEnabled <- detectStreamColor Console.IsErrorRedirected STD_ERROR_HANDLE cliOverride

    let private wrap (enabled: bool) (code: string) (text: string) : string =
        if enabled && text.Length > 0 then $"\u001b[{code}m{text}\u001b[0m"
        else text

    // Stdout helpers
    let bold (s: string) = wrap outEnabled "1" s
    let dim (s: string) = wrap outEnabled "2" s
    let cyan (s: string) = wrap outEnabled "36" s
    let boldCyan (s: string) = wrap outEnabled "1;36" s
    let green (s: string) = wrap outEnabled "32" s
    let brightGreen (s: string) = wrap outEnabled "92" s
    let yellow (s: string) = wrap outEnabled "33" s
    let magenta (s: string) = wrap outEnabled "35" s
    let red (s: string) = wrap outEnabled "31" s
    let boldWhite (s: string) = wrap outEnabled "1;97" s

    // Stderr helpers
    let errBoldRed (s: string) = wrap errEnabled "1;31" s
    let errRed (s: string) = wrap errEnabled "31" s
    let errYellow (s: string) = wrap errEnabled "33" s
    let errDim (s: string) = wrap errEnabled "2" s

    let styleSessionStatus (session: ClefxSession) : string =
        if not outEnabled then
            formatSessionStatus session
        else
            let execStr =
                match session.LastExecutedRev with
                | Some r -> green (sprintf "rev#%d" r)
                | None -> dim "none"
            let chkStr =
                if session.LastCheckOk then green "True"
                else yellow "False"
            let tgt = cyan (sprintf "%s(%s,%db)" (targetName session.Target) session.Target.PlatformId session.Target.RegisterBits)
            sprintf "%s%s %s%s %s%s %s%s"
                (dim "rev=") (bold (string session.Revision))
                (dim "target=") tgt
                (dim "checked=") chkStr
                (dim "executed=") execStr

    let styleDeclItem (indent: string) (kindLabel: string) (nm: string) (tyStr: string) : string =
        if kindLabel = "val" then
            sprintf "%s%s %s %s %s" indent (magenta "val") (boldWhite nm) (dim ":") (yellow tyStr)
        else
            sprintf "%s%s %s" indent (magenta kindLabel) (boldWhite nm)

    let styleTypedValue (exprKind: byte) (tyStr: string) (sentinelVal: string option) : string =
        let lhs = sprintf "%s %s %s %s %s" (magenta "val") (boldWhite "it") (dim ":") (yellow tyStr) (dim "=")
        match exprKind, sentinelVal with
        | PhgTypeKind.Unit, _ -> sprintf "%s %s" lhs (dim "()")
        | PhgTypeKind.String, Some v -> sprintf "%s %s" lhs (green (sprintf "\"%s\"" v))
        | _, Some v -> sprintf "%s %s" lhs (brightGreen v)
        | PhgTypeKind.Fun, None -> sprintf "%s %s" lhs (dim "<native fun>")
        | _, None -> sprintf "%s %s" lhs (dim "<native value>")

    let styleDiagnostic (msg: string) : string =
        if not errEnabled then msg
        else
            let colon = msg.IndexOf(':')
            if colon > 0 && colon < 16 then
                let code = msg.Substring(0, colon)
                let rest = msg.Substring(colon)
                if msg.Contains("severity=1", StringComparison.Ordinal) then
                    $"{errYellow code}{rest}"
                else
                    $"{errBoldRed code}{rest}"
            else
                errRed msg

    let styleIr (ir: string) : string =
        if not outEnabled then ir
        else
            let lines = ir.Replace("\r\n", "\n").Split('\n')
            let sb = StringBuilder(ir.Length + lines.Length * 12)
            for i = 0 to lines.Length - 1 do
                if i > 0 then sb.Append('\n') |> ignore
                let line = lines.[i]
                let trimmed = line.TrimStart()
                if trimmed.StartsWith("//", StringComparison.Ordinal) then
                    sb.Append(dim line) |> ignore
                elif trimmed.StartsWith("func.func ", StringComparison.Ordinal)
                     || trimmed.StartsWith("gpu.func ", StringComparison.Ordinal)
                     || trimmed.StartsWith("hw.module ", StringComparison.Ordinal)
                     || trimmed.StartsWith("aie.device", StringComparison.Ordinal)
                     || trimmed.StartsWith("export ", StringComparison.Ordinal)
                     || trimmed.StartsWith("module", StringComparison.Ordinal) then
                    sb.Append(cyan line) |> ignore
                else
                    sb.Append(line) |> ignore
            sb.ToString()

type private CliOptions =
    { ScriptPath: string option
      EvalCode: string option
      Target: PlatformProfile
      CheckOnly: bool
      EmitIr: bool
      ShowHelp: bool
      ColorOverride: bool option }

let private printCliHelp () =
    printfn "%s %s" (Ansi.boldCyan "clefx") (Ansi.dim "— Clef Native Interactive CLI & .clefx Script Runner")
    printfn ""
    printfn "%s" (Ansi.bold "Usage:")
    printfn "  %s <script.clefx> [--target cpu|jsir|gpu|fpga|npu|mcu] [--check-only] [--emit-ir]" (Ansi.cyan "clefx")
    printfn "  %s --eval \"<clef code>\" [--target cpu|jsir|gpu|fpga|npu|mcu] [--check-only] [--emit-ir]" (Ansi.cyan "clefx")
    printfn "  %s [--target cpu|jsir|gpu|fpga|npu|mcu]    %s" (Ansi.cyan "clefx") (Ansi.dim "(interactive native REPL)")
    printfn ""
    printfn "%s" (Ansi.bold "Options:")
    printfn "  %s   Target substrate: cpu (default), jsir, gpu, fpga, npu, mcu" (Ansi.green "-t, --target <t>")
    printfn "  %s  One-shot native compilation and evaluation of Clef code" (Ansi.green "-e, --eval <code>")
    printfn "  %s       Run CCS parse/typecheck/saturation only (no native execution)" (Ansi.green "--check-only")
    printfn "  %s          Emit target IR (portable MLIR, ES2022 JSIR, GPU/CIRCT/AIE MLIR)" (Ansi.green "--emit-ir")
    printfn "  %s            Force ANSI color output" (Ansi.green "--color")
    printfn "  %s         Disable ANSI color output (also respects NO_COLOR)" (Ansi.green "--no-color")
    printfn "  %s         Show this help message" (Ansi.green "-h, --help")

let private printReplHelp () =
    printfn "%s" (Ansi.boldCyan "clefx REPL directives:")
    printfn "  %s              Show this directive list" (Ansi.green "#help")
    printfn "  %s             Show accumulated bindings/types and session provenance" (Ansi.green "#types")
    printfn "  %s                Emit target IR for the current session" (Ansi.green "#ir")
    printfn "  %s        Switch target (cpu|jsir|gpu|fpga|npu|mcu); invalidates session products" (Ansi.green "#target <t>")
    printfn "  %s             Re-check accumulated declarations (does not fabricate execution)" (Ansi.green "#check")
    printfn "  %s             Clear accumulated declarations and advance revision" (Ansi.green "#reset")
    printfn "  %s     Load a .clefx/.clef file into the session" (Ansi.green "#load \"<file>\"")
    printfn "  %s     Toggle or inspect ANSI color markup" (Ansi.green "#color [on|off]")
    printfn "  %s             Show discovered non-LLVM & hardware target bridges" (Ansi.green "#tools")
    printfn "  %s              Exit clefx" (Ansi.green "#quit")

let private parseArgs (argv: string[]) : Result<CliOptions, string> =
    let mutable scriptPath : string option = None
    let mutable evalCode : string option = None
    let mutable target = PlatformProfile.Default64
    let mutable checkOnly = false
    let mutable emitIr = false
    let mutable showHelp = false
    let mutable colorOverride : bool option = None
    let mutable err : string option = None
    let mutable i = 0
    while i < argv.Length && err.IsNone do
        let arg = argv.[i]
        match arg with
        | "-h" | "--help" ->
            showHelp <- true
            i <- i + 1
        | "--check-only" ->
            checkOnly <- true
            i <- i + 1
        | "--emit-ir" ->
            emitIr <- true
            i <- i + 1
        | "--color" ->
            colorOverride <- Some true
            i <- i + 1
        | "--no-color" ->
            colorOverride <- Some false
            i <- i + 1
        | "-t" | "--target" ->
            if i + 1 >= argv.Length then
                err <- Some "Missing value after --target."
            else
                match parseTarget argv.[i + 1] with
                | Ok p -> target <- p
                | Error e -> err <- Some e
                i <- i + 2
        | "-e" | "--eval" ->
            if i + 1 >= argv.Length then
                err <- Some "Missing Clef expression after --eval."
            else
                evalCode <- Some argv.[i + 1]
                i <- i + 2
        | _ when arg.StartsWith("--target=", StringComparison.Ordinal) ->
            match parseTarget (arg.Substring("--target=".Length)) with
            | Ok p -> target <- p
            | Error e -> err <- Some e
            i <- i + 1
        | _ when arg.StartsWith("--eval=", StringComparison.Ordinal) ->
            evalCode <- Some (arg.Substring("--eval=".Length))
            i <- i + 1
        | _ when arg.StartsWith("-", StringComparison.Ordinal) ->
            err <- Some $"Unknown option '{arg}'. Use --help for usage."
        | _ ->
            if scriptPath.IsNone then
                scriptPath <- Some arg
                i <- i + 1
            else
                err <- Some $"Unexpected positional argument '{arg}'."
    match err with
    | Some e -> Error e
    | None ->
        Ok { ScriptPath = scriptPath
             EvalCode = evalCode
             Target = target
             CheckOnly = checkOnly
             EmitIr = emitIr
             ShowHelp = showHelp
             ColorOverride = colorOverride }

let private printDiagnostics (res: CheckResult) =
    for msg in formatDiagnostics res do
        eprintfn "%s" (Ansi.styleDiagnostic msg)

let private printError (prefix: string) (msg: string) =
    eprintfn "%s %s" (Ansi.errBoldRed prefix) (Ansi.errRed msg)

let private printExecOutcome (session: ClefxSession) (isEvalMode: bool) (outcome: ExecOutcome) : int =
    match outcome with
    | CheckedOnly res ->
        printfn "%s (%s, nodes=%d, typed=%d, obligations=%d)"
            (Ansi.green "check ok") (Ansi.styleSessionStatus session) res.Stats.SyntaxNodes res.Stats.TypedNodes res.Stats.ObligationsTotal
        0
    | EmittedIr (_, ir) ->
        let outIr = Ansi.styleIr ir
        Console.Write(outIr)
        if not (ir.EndsWith("\n", StringComparison.Ordinal)) then Console.WriteLine()
        0
    | HardwareBridged (_, hw) ->
        printfn "%s %s" (Ansi.green $"[{hw.TargetName}]") hw.Summary
        if not (String.IsNullOrWhiteSpace(hw.OutputArtifact)) then
            let outIr = Ansi.styleIr hw.OutputArtifact
            Console.Write(outIr)
            if not (hw.OutputArtifact.EndsWith("\n", StringComparison.Ordinal)) then Console.WriteLine()
        0
    | Executed (_, runRes, lastExprInfo) ->
        if not (String.IsNullOrEmpty(runRes.Stderr)) then
            Console.Error.Write(runRes.Stderr)
        let struct (userOut, sentinelVal) = splitSentinelOutput runRes.Stdout
        if not (String.IsNullOrEmpty(userOut)) then
            Console.Write(userOut)
        match sentinelVal, lastExprInfo with
        | Some v, Some (struct (k, tyStr)) when isEvalMode ->
            printfn "%s" (Ansi.styleTypedValue k tyStr (Some v))
        | Some v, _ ->
            printfn "%s" v
        | None, Some (struct (k, tyStr)) when isEvalMode ->
            printfn "%s" (Ansi.styleTypedValue k tyStr None)
        | None, _ -> ()
        runRes.ExitCode
    | CheckFailed res ->
        printDiagnostics res
        1
    | TargetUnsupported msg ->
        printError "clefx target error:" msg
        1
    | PipelineError msg ->
        printError "clefx error:" msg
        1

let private handleLoadDirective (session: ClefxSession) (arg: string) : unit =
    let trimmed = arg.Trim()
    let path =
        if trimmed.Length >= 2 && trimmed.[0] = '"' && trimmed.[trimmed.Length - 1] = '"' then
            trimmed.Substring(1, trimmed.Length - 2)
        else trimmed
    if String.IsNullOrWhiteSpace(path) then
        printError "Usage:" "#load \"<file.clefx>\""
    elif not (File.Exists(path)) then
        printError "clefx:" $"file not found: {path}"
    else
        let fullPath = Path.GetFullPath(path)
        let rawSrc = File.ReadAllText(fullPath)
        let cleanSrc = stripShebang rawSrc
        let analysis = analyzeTopLevel cleanSrc
        session.SourceOrigin <- fullPath
        if analysis.DeclChunks.Length > 0 then
            let declBlock = String.Join("\n", analysis.DeclChunks)
            match submitReplInput session declBlock with
            | DeclCommitted (_, items) ->
                printfn "%s %s (%d declarations, %s)" (Ansi.green "loaded") (Ansi.cyan path) items.Length (Ansi.styleSessionStatus session)
                for (kindLabel, nm, tyStr) in items do
                    printfn "%s" (Ansi.styleDeclItem "  " kindLabel nm tyStr)
            | SubmitCheckFailed res ->
                printError "clefx:" $"failed to load {path}:"
                printDiagnostics res
            | SubmitError e | SubmitTargetCannotExecute e ->
                printError "clefx:" e
            | ExprEvaluated _ -> ()
        if analysis.DoExprChunks.Length > 0 then
            let exprBlock = String.Join("\n", analysis.DoExprChunks)
            match submitReplInput session exprBlock with
            | ExprEvaluated (_, runRes, struct (k, tyStr)) ->
                if not (String.IsNullOrEmpty(runRes.Stderr)) then Console.Error.Write(runRes.Stderr)
                let struct (userOut, sentinelVal) = splitSentinelOutput runRes.Stdout
                if not (String.IsNullOrEmpty(userOut)) then Console.Write(userOut)
                printfn "%s" (Ansi.styleTypedValue k tyStr sentinelVal)
            | SubmitCheckFailed res -> printDiagnostics res
            | SubmitTargetCannotExecute msg -> printError "clefx:" msg
            | SubmitError msg -> printError "clefx:" msg
            | DeclCommitted _ -> ()

let private handleReplDirective (session: ClefxSession) (line: string) : bool =
    let trimmed = line.Trim()
    let sp = trimmed.IndexOf(' ')
    let cmd = (if sp < 0 then trimmed else trimmed.Substring(0, sp)).ToLowerInvariant()
    let arg = if sp < 0 then "" else trimmed.Substring(sp + 1).Trim()
    match cmd with
    | "#quit" | "#q" | "#exit" ->
        false
    | "#help" | "#h" ->
        printReplHelp ()
        true
    | "#tools" ->
        printfn "%s" (formatHardwareBridgeReport ())
        true
    | "#color" ->
        match arg.ToLowerInvariant() with
        | "" ->
            let state = if Ansi.outEnabled then Ansi.green "on" else "off"
            printfn "color markup: %s" state
        | "on" | "true" | "1" ->
            Ansi.configure (Some true)
            printfn "color markup: %s" (Ansi.green "on")
        | "off" | "false" | "0" ->
            Ansi.configure (Some false)
            printfn "color markup: off"
        | "auto" ->
            Ansi.configure None
            let state = if Ansi.outEnabled then Ansi.green "on" else "off"
            printfn "color markup (auto): %s" state
        | other ->
            printError "clefx:" $"Unknown #color mode '{other}'. Use: #color [on|off|auto]"
        true
    | "#reset" ->
        resetSession session
        printfn "%s (%s)" (Ansi.yellow "session reset") (Ansi.styleSessionStatus session)
        true
    | "#target" ->
        if String.IsNullOrWhiteSpace(arg) then
            printfn "%s %s" (Ansi.dim "current target:") (Ansi.styleSessionStatus session)
        else
            match parseTarget arg with
            | Ok newTarget ->
                setTarget session newTarget
                printfn "%s (%s)" (Ansi.yellow "target switched and session invalidated") (Ansi.styleSessionStatus session)
            | Error e ->
                printError "clefx:" e
        true
    | "#check" ->
        match recheckSession session with
        | Error msg ->
            printfn "%s (%s)" (Ansi.yellow msg) (Ansi.styleSessionStatus session)
        | Ok res when res.HasErrors ->
            printDiagnostics res
            printfn "%s (%s)" (Ansi.red "check failed") (Ansi.styleSessionStatus session)
        | Ok res ->
            printfn "%s (%s, nodes=%d, typed=%d, obligations=%d)"
                (Ansi.green "check ok") (Ansi.styleSessionStatus session) res.Stats.SyntaxNodes res.Stats.TypedNodes res.Stats.ObligationsTotal
        true
    | "#types" ->
        printfn "%s %s %s" (Ansi.dim "session:") (Ansi.styleSessionStatus session) (Ansi.dim $"(origin={session.SourceOrigin})")
        match session.LastCheckResult with
        | Some res when session.LastCheckOk ->
            let items = extractTopLevelTypes res
            if items.Length = 0 then
                printfn "  %s" (Ansi.dim "(no top-level bindings)")
            else
                for (kindLabel, nm, tyStr) in items do
                    printfn "%s" (Ansi.styleDeclItem "  " kindLabel nm tyStr)
        | _ ->
            if session.AccumulatedDecls.Count = 0 then
                printfn "  %s" (Ansi.dim "(no top-level bindings)")
            else
                printfn "  %s"
                    (Ansi.yellow $"(session invalidated; run #check to re-verify {session.AccumulatedDecls.Count} declaration(s) for target {targetName session.Target})")
        true
    | "#ir" ->
        match emitSessionIr session with
        | Ok (ir, wasInvalidated) ->
            if wasInvalidated then
                printfn "%s" (Ansi.dim $"// re-checked for {formatSessionStatus session}")
            let outIr = Ansi.styleIr ir
            Console.Write(outIr)
            if not (ir.EndsWith("\n", StringComparison.Ordinal)) then Console.WriteLine()
        | Error e ->
            printError "clefx:" e
        true
    | "#load" ->
        handleLoadDirective session arg
        true
    | _ ->
        printError "clefx:" $"unknown directive '{cmd}'. Type #help for available directives."
        true

let private executeReplSubmission (session: ClefxSession) (snippet: string) : unit =
    match submitReplInput session snippet with
    | DeclCommitted (_, items) ->
        for (kindLabel, nm, tyStr) in items do
            printfn "%s" (Ansi.styleDeclItem "" kindLabel nm tyStr)
        printfn "%s%s%s" (Ansi.dim "[") (Ansi.styleSessionStatus session) (Ansi.dim "]")
    | ExprEvaluated (_, runRes, struct (exprKind, tyStr)) ->
        if not (String.IsNullOrEmpty(runRes.Stderr)) then
            Console.Error.Write(runRes.Stderr)
        let struct (userOut, sentinelVal) = splitSentinelOutput runRes.Stdout
        if not (String.IsNullOrEmpty(userOut)) then
            Console.Write(userOut)
        printfn "%s" (Ansi.styleTypedValue exprKind tyStr sentinelVal)
        printfn "%s%s%s" (Ansi.dim "[") (Ansi.styleSessionStatus session) (Ansi.dim "]")
    | SubmitCheckFailed res ->
        printDiagnostics res
    | SubmitTargetCannotExecute msg ->
        printError "clefx:" msg
    | SubmitError msg ->
        printError "clefx:" msg

let private startsIncompleteBlock (trimmed: string) : bool =
    trimmed.EndsWith("=", StringComparison.Ordinal) ||
    trimmed.EndsWith("->", StringComparison.Ordinal) ||
    trimmed.EndsWith(" with", StringComparison.Ordinal) ||
    trimmed.EndsWith(" then", StringComparison.Ordinal) ||
    trimmed.EndsWith(" else", StringComparison.Ordinal) ||
    trimmed.EndsWith(" do", StringComparison.Ordinal) ||
    trimmed.EndsWith(" begin", StringComparison.Ordinal)

let private isContinuationLine (rawLine: string) : bool =
    rawLine.Length > 0 &&
    (rawLine.[0] = ' ' || rawLine.[0] = '\t' ||
     let t = rawLine.TrimStart()
     t.StartsWith("|", StringComparison.Ordinal) ||
     t.StartsWith("}", StringComparison.Ordinal) ||
     t.StartsWith("end", StringComparison.Ordinal))

let private runRepl (target: PlatformProfile) : int =
    let session = createSession target "<repl>"
    let interactive = not Console.IsInputRedirected
    if interactive then
        printfn "%s (%s) %s"
            (Ansi.boldCyan "clefx native interactive")
            (Ansi.styleSessionStatus session)
            (Ansi.dim "— type #help for directives, #quit to exit")

    let pending = StringBuilder()
    let flushPending () =
        if pending.Length > 0 then
            let snippet = pending.ToString()
            pending.Clear() |> ignore
            executeReplSubmission session snippet

    let mutable running = true
    while running do
        if interactive then
            if pending.Length = 0 then Console.Write(Ansi.boldCyan "clefx> ")
            else Console.Write(Ansi.dim "  ...> ")
            Console.Out.Flush()
        let line = Console.ReadLine()
        if isNull line then
            flushPending ()
            running <- false
        else
            let trimmed = line.Trim()
            if pending.Length > 0 then
                if trimmed.Length = 0 then
                    flushPending ()
                elif trimmed.EndsWith(";;", StringComparison.Ordinal) then
                    pending.Append('\n').Append(line) |> ignore
                    flushPending ()
                elif isContinuationLine line then
                    pending.Append('\n').Append(line) |> ignore
                else
                    // Non-indented new top-level item or directive closes the previous block first.
                    flushPending ()
                    if trimmed.StartsWith("#", StringComparison.Ordinal) then
                        running <- handleReplDirective session trimmed
                    elif startsIncompleteBlock trimmed then
                        pending.Append(line) |> ignore
                    else
                        executeReplSubmission session line
            else
                if trimmed.Length = 0 then ()
                elif trimmed.StartsWith("#", StringComparison.Ordinal) then
                    running <- handleReplDirective session trimmed
                elif trimmed.EndsWith(";;", StringComparison.Ordinal) then
                    executeReplSubmission session line
                elif startsIncompleteBlock trimmed then
                    pending.Append(line) |> ignore
                else
                    executeReplSubmission session line
    0

let run (argv: string[]) : int =
    match parseArgs argv with
    | Error msg ->
        Ansi.configure None
        printError "clefx:" msg
        1
    | Ok opts when opts.ShowHelp ->
        Ansi.configure opts.ColorOverride
        printCliHelp ()
        0
    | Ok opts ->
        Ansi.configure opts.ColorOverride
        match opts.EvalCode, opts.ScriptPath with
        | Some code, _ ->
            let session = createSession opts.Target "<eval>"
            let outcome = runProgram session code "<eval>" opts.CheckOnly opts.EmitIr true
            printExecOutcome session true outcome
        | None, Some path ->
            if not (File.Exists(path)) then
                printError "clefx:" $"script file not found: {path}"
                1
            else
                let fullPath = Path.GetFullPath(path)
                let src = File.ReadAllText(fullPath)
                let session = createSession opts.Target fullPath
                let outcome = runProgram session src fullPath opts.CheckOnly opts.EmitIr false
                printExecOutcome session false outcome
        | None, None ->
            runRepl opts.Target
