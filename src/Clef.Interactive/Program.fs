module Clef.Interactive.Program

open System
open System.IO
open System.Text
open Fidelity.PHG.PhgTypeStore
open ClefCompilerService.CompilerTypes
open Clef.Interactive.Session

type private CliOptions =
    { ScriptPath: string option
      EvalCode: string option
      Target: PlatformProfile
      CheckOnly: bool
      EmitIr: bool
      ShowHelp: bool }

let private printCliHelp () =
    printfn "clefx — Clef Native Interactive CLI & .clefx Script Runner"
    printfn ""
    printfn "Usage:"
    printfn "  clefx <script.clefx> [--target cpu|jsir|gpu|fpga|npu|mcu] [--check-only] [--emit-ir]"
    printfn "  clefx --eval \"<clef code>\" [--target cpu|jsir|gpu|fpga|npu|mcu] [--check-only] [--emit-ir]"
    printfn "  clefx [--target cpu|jsir|gpu|fpga|npu|mcu]    (interactive native REPL)"
    printfn ""
    printfn "Options:"
    printfn "  -t, --target <t>   Target substrate: cpu (default), jsir, gpu, fpga, npu, mcu"
    printfn "  -e, --eval <code>  One-shot native compilation and evaluation of Clef code"
    printfn "  --check-only       Run CCS parse/typecheck/saturation only (no native execution)"
    printfn "  --emit-ir          Emit target IR (portable MLIR, ES2022 JSIR, GPU/CIRCT/AIE MLIR)"
    printfn "  -h, --help         Show this help message"

let private printReplHelp () =
    printfn "clefx REPL directives:"
    printfn "  #help              Show this directive list"
    printfn "  #types             Show accumulated bindings/types and session provenance"
    printfn "  #ir                Emit target IR for the current session"
    printfn "  #target <t>        Switch target (cpu|jsir|gpu|fpga|npu|mcu); invalidates session products"
    printfn "  #check             Re-check accumulated declarations (does not fabricate execution)"
    printfn "  #reset             Clear accumulated declarations and advance revision"
    printfn "  #load \"<file>\"     Load a .clefx/.clef file into the session"
    printfn "  #quit              Exit clefx"

let private parseArgs (argv: string[]) : Result<CliOptions, string> =
    let mutable scriptPath : string option = None
    let mutable evalCode : string option = None
    let mutable target = PlatformProfile.Default64
    let mutable checkOnly = false
    let mutable emitIr = false
    let mutable showHelp = false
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
             ShowHelp = showHelp }

let private printDiagnostics (res: CheckResult) =
    for msg in formatDiagnostics res do
        eprintfn "%s" msg

let private formatTypedValue (exprKind: byte) (tyStr: string) (sentinelVal: string option) : string =
    match exprKind, sentinelVal with
    | PhgTypeKind.Unit, _ -> $"val it : {tyStr} = ()"
    | PhgTypeKind.String, Some v -> $"val it : {tyStr} = \"{v}\""
    | _, Some v -> $"val it : {tyStr} = {v}"
    | PhgTypeKind.Fun, None -> $"val it : {tyStr} = <native fun>"
    | _, None -> $"val it : {tyStr} = <native value>"

let private printExecOutcome (session: ClefxSession) (isEvalMode: bool) (outcome: ExecOutcome) : int =
    match outcome with
    | CheckedOnly res ->
        printfn "check ok (%s, nodes=%d, typed=%d, obligations=%d)"
            (formatSessionStatus session) res.Stats.SyntaxNodes res.Stats.TypedNodes res.Stats.ObligationsTotal
        0
    | EmittedIr (_, ir) ->
        Console.Write(ir)
        if not (ir.EndsWith("\n", StringComparison.Ordinal)) then Console.WriteLine()
        0
    | Executed (_, runRes, lastExprInfo) ->
        if not (String.IsNullOrEmpty(runRes.Stderr)) then
            Console.Error.Write(runRes.Stderr)
        let struct (userOut, sentinelVal) = splitSentinelOutput runRes.Stdout
        if not (String.IsNullOrEmpty(userOut)) then
            Console.Write(userOut)
        match sentinelVal, lastExprInfo with
        | Some v, Some (struct (k, tyStr)) when isEvalMode ->
            printfn "%s" (formatTypedValue k tyStr (Some v))
        | Some v, _ ->
            printfn "%s" v
        | None, Some (struct (k, tyStr)) when isEvalMode ->
            printfn "%s" (formatTypedValue k tyStr None)
        | None, _ -> ()
        runRes.ExitCode
    | CheckFailed res ->
        printDiagnostics res
        1
    | TargetUnsupported msg ->
        eprintfn "clefx target error: %s" msg
        1
    | PipelineError msg ->
        eprintfn "clefx error: %s" msg
        1

let private handleLoadDirective (session: ClefxSession) (arg: string) : unit =
    let trimmed = arg.Trim()
    let path =
        if trimmed.Length >= 2 && trimmed.[0] = '"' && trimmed.[trimmed.Length - 1] = '"' then
            trimmed.Substring(1, trimmed.Length - 2)
        else trimmed
    if String.IsNullOrWhiteSpace(path) then
        eprintfn "Usage: #load \"<file.clefx>\""
    elif not (File.Exists(path)) then
        eprintfn "clefx: file not found: %s" path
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
                printfn "loaded %s (%d declarations, %s)" path items.Length (formatSessionStatus session)
                for (kindLabel, nm, tyStr) in items do
                    if kindLabel = "val" then printfn "  val %s : %s" nm tyStr
                    else printfn "  %s %s" kindLabel nm
            | SubmitCheckFailed res ->
                eprintfn "clefx: failed to load %s:" path
                printDiagnostics res
            | SubmitError e | SubmitTargetCannotExecute e ->
                eprintfn "clefx: %s" e
            | ExprEvaluated _ -> ()
        if analysis.DoExprChunks.Length > 0 then
            let exprBlock = String.Join("\n", analysis.DoExprChunks)
            match submitReplInput session exprBlock with
            | ExprEvaluated (_, runRes, struct (k, tyStr)) ->
                if not (String.IsNullOrEmpty(runRes.Stderr)) then Console.Error.Write(runRes.Stderr)
                let struct (userOut, sentinelVal) = splitSentinelOutput runRes.Stdout
                if not (String.IsNullOrEmpty(userOut)) then Console.Write(userOut)
                printfn "%s" (formatTypedValue k tyStr sentinelVal)
            | SubmitCheckFailed res -> printDiagnostics res
            | SubmitTargetCannotExecute msg -> eprintfn "clefx: %s" msg
            | SubmitError msg -> eprintfn "clefx: %s" msg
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
    | "#reset" ->
        resetSession session
        printfn "session reset (%s)" (formatSessionStatus session)
        true
    | "#target" ->
        if String.IsNullOrWhiteSpace(arg) then
            printfn "current target: %s" (formatSessionStatus session)
        else
            match parseTarget arg with
            | Ok newTarget ->
                setTarget session newTarget
                printfn "target switched and session invalidated (%s)" (formatSessionStatus session)
            | Error e ->
                eprintfn "clefx: %s" e
        true
    | "#check" ->
        match recheckSession session with
        | Error msg ->
            printfn "%s (%s)" msg (formatSessionStatus session)
        | Ok res when res.HasErrors ->
            printDiagnostics res
            printfn "check failed (%s)" (formatSessionStatus session)
        | Ok res ->
            printfn "check ok (%s, nodes=%d, typed=%d, obligations=%d)"
                (formatSessionStatus session) res.Stats.SyntaxNodes res.Stats.TypedNodes res.Stats.ObligationsTotal
        true
    | "#types" ->
        printfn "session: %s (origin=%s)" (formatSessionStatus session) session.SourceOrigin
        match session.LastCheckResult with
        | Some res when session.LastCheckOk ->
            let items = extractTopLevelTypes res
            if items.Length = 0 then
                printfn "  (no top-level bindings)"
            else
                for (kindLabel, nm, tyStr) in items do
                    if kindLabel = "val" then printfn "  val %s : %s" nm tyStr
                    else printfn "  %s %s" kindLabel nm
        | _ ->
            if session.AccumulatedDecls.Count = 0 then
                printfn "  (no top-level bindings)"
            else
                printfn "  (session invalidated; run #check to re-verify %d declaration(s) for target %s)"
                    session.AccumulatedDecls.Count (targetName session.Target)
        true
    | "#ir" ->
        match emitSessionIr session with
        | Ok (ir, wasInvalidated) ->
            if wasInvalidated then
                printfn "// re-checked for %s" (formatSessionStatus session)
            Console.Write(ir)
            if not (ir.EndsWith("\n", StringComparison.Ordinal)) then Console.WriteLine()
        | Error e ->
            eprintfn "clefx: %s" e
        true
    | "#load" ->
        handleLoadDirective session arg
        true
    | _ ->
        eprintfn "clefx: unknown directive '%s'. Type #help for available directives." cmd
        true

let private executeReplSubmission (session: ClefxSession) (snippet: string) : unit =
    match submitReplInput session snippet with
    | DeclCommitted (_, items) ->
        for (kindLabel, nm, tyStr) in items do
            if kindLabel = "val" then printfn "val %s : %s" nm tyStr
            else printfn "%s %s" kindLabel nm
        printfn "[%s]" (formatSessionStatus session)
    | ExprEvaluated (_, runRes, struct (exprKind, tyStr)) ->
        if not (String.IsNullOrEmpty(runRes.Stderr)) then
            Console.Error.Write(runRes.Stderr)
        let struct (userOut, sentinelVal) = splitSentinelOutput runRes.Stdout
        if not (String.IsNullOrEmpty(userOut)) then
            Console.Write(userOut)
        printfn "%s" (formatTypedValue exprKind tyStr sentinelVal)
        printfn "[%s]" (formatSessionStatus session)
    | SubmitCheckFailed res ->
        printDiagnostics res
    | SubmitTargetCannotExecute msg ->
        eprintfn "clefx: %s" msg
    | SubmitError msg ->
        eprintfn "clefx: %s" msg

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
        printfn "clefx native interactive (%s) — type #help for directives, #quit to exit" (formatSessionStatus session)

    let pending = StringBuilder()
    let flushPending () =
        if pending.Length > 0 then
            let snippet = pending.ToString()
            pending.Clear() |> ignore
            executeReplSubmission session snippet

    let mutable running = true
    while running do
        if interactive then
            if pending.Length = 0 then Console.Write("clefx> ")
            else Console.Write("  ...> ")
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

[<EntryPoint>]
let main (argv: string[]) : int =
    match parseArgs argv with
    | Error msg ->
        eprintfn "clefx: %s" msg
        1
    | Ok opts when opts.ShowHelp ->
        printCliHelp ()
        0
    | Ok opts ->
        match opts.EvalCode, opts.ScriptPath with
        | Some code, _ ->
            let session = createSession opts.Target "<eval>"
            let outcome = runProgram session code "<eval>" opts.CheckOnly opts.EmitIr true
            printExecOutcome session true outcome
        | None, Some path ->
            if not (File.Exists(path)) then
                eprintfn "clefx: script file not found: %s" path
                1
            else
                let fullPath = Path.GetFullPath(path)
                let src = File.ReadAllText(fullPath)
                let session = createSession opts.Target fullPath
                let outcome = runProgram session src fullPath opts.CheckOnly opts.EmitIr false
                printExecOutcome session false outcome
        | None, None ->
            runRepl opts.Target
