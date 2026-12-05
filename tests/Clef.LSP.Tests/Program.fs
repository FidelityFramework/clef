module Clef.LSP.Tests.Program

open System
open System.Buffers
open System.Diagnostics
open System.IO
open System.Text
open System.Text.Json
open Clef.LSP.Protocol

let mutable private passedCount = 0
let mutable private failedCount = 0

let private assertTrue (label: string) (cond: bool) (detail: string) =
    if cond then
        passedCount <- passedCount + 1
        Console.WriteLine($"  [PASS] {label}")
    else
        failedCount <- failedCount + 1
        Console.WriteLine($"  [FAIL] {label}: {detail}")

let private assertEqual (label: string) (expected: 'T) (actual: 'T) =
    assertTrue label (expected = actual) $"expected '{expected}', got '{actual}'"

let private sendJson (stdin: Stream) (writeBody: Utf8JsonWriter -> unit) =
    writeFrame stdin writeBody

let private sendRequest (stdin: Stream) (id: int64) (methodName: string) (writeParams: Utf8JsonWriter -> unit) =
    sendJson stdin (fun w ->
        w.WriteStartObject()
        w.WriteString("jsonrpc", "2.0")
        w.WriteNumber("id", id)
        w.WriteString("method", methodName)
        w.WritePropertyName("params")
        writeParams w
        w.WriteEndObject())

let private sendNotification (stdin: Stream) (methodName: string) (writeParams: Utf8JsonWriter -> unit) =
    sendJson stdin (fun w ->
        w.WriteStartObject()
        w.WriteString("jsonrpc", "2.0")
        w.WriteString("method", methodName)
        w.WritePropertyName("params")
        writeParams w
        w.WriteEndObject())

let private readNextMessage (stdout: Stream) : JsonDocument =
    match readMessage stdout with
    | Ok (Some doc) -> doc
    | Ok None -> failwith "Unexpected EOF from clef-lsp stdout."
    | Error err -> failwith $"Failed to read JSON-RPC frame from clef-lsp: {err}"

let private readResponseById (stdout: Stream) (expectedId: int64) : JsonDocument =
    let mutable found : JsonDocument option = None
    let mutable attempts = 0
    while found.IsNone && attempts < 16 do
        attempts <- attempts + 1
        let doc = readNextMessage stdout
        match parseId doc.RootElement with
        | Some (IntId id) when id = expectedId -> found <- Some doc
        | _ -> doc.Dispose()
    match found with
    | Some d -> d
    | None -> failwith $"Did not receive JSON-RPC response for id={expectedId}."

let private readDiagnosticsNotification (stdout: Stream) (expectedUri: string) : JsonDocument =
    let mutable found : JsonDocument option = None
    let mutable attempts = 0
    while found.IsNone && attempts < 16 do
        attempts <- attempts + 1
        let doc = readNextMessage stdout
        match tryGetString doc.RootElement "method" with
        | Some "textDocument/publishDiagnostics" ->
            match tryGetProperty doc.RootElement "params" with
            | Some p ->
                match tryGetString p "uri" with
                | Some u when u = expectedUri -> found <- Some doc
                | _ -> doc.Dispose()
            | None -> doc.Dispose()
        | _ -> doc.Dispose()
    match found with
    | Some d -> d
    | None -> failwith $"Did not receive publishDiagnostics notification for '{expectedUri}'."

let private resolveServerExecutable () : string * string =
    let baseDir = AppContext.BaseDirectory
    let directExe = Path.Combine(baseDir, "clef-lsp.exe")
    let directDll = Path.Combine(baseDir, "clef-lsp.dll")
    let lspBinDir = Path.GetFullPath(Path.Combine(baseDir, "..", "..", "..", "..", "..", "src", "Clef.LSP", "bin", "Release", "net10.0"))
    let srcExe = Path.Combine(lspBinDir, "clef-lsp.exe")
    let srcDll = Path.Combine(lspBinDir, "clef-lsp.dll")
    if File.Exists(srcExe) then srcExe, ""
    elif File.Exists(directExe) then directExe, ""
    elif File.Exists(srcDll) then "dotnet", $"\"{srcDll}\""
    elif File.Exists(directDll) then "dotnet", $"\"{directDll}\""
    else failwith $"Could not locate clef-lsp executable near '{baseDir}' or '{lspBinDir}'."

let private runSuite () : int =
    let exePath, args = resolveServerExecutable ()
    Console.WriteLine($"Spawning clef-lsp: {exePath} {args}")

    let psi = ProcessStartInfo(exePath, args)
    psi.UseShellExecute <- false
    psi.CreateNoWindow <- true
    psi.RedirectStandardInput <- true
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true

    use proc = new Process()
    proc.StartInfo <- psi
    if not (proc.Start()) then
        failwith "Failed to start clef-lsp process."

    let stderrTask = proc.StandardError.ReadToEndAsync()
    let stdin = proc.StandardInput.BaseStream
    let stdout = proc.StandardOutput.BaseStream
    let docUri = "file:///workspace/sample.clef"

    try
        // --------------------------------------------------------------------
        // 1. initialize + initialized
        // --------------------------------------------------------------------
        Console.WriteLine("[1] Testing initialize & initialized...")
        sendRequest stdin 1L "initialize" (fun w ->
            w.WriteStartObject()
            w.WriteNull("processId")
            w.WriteNull("rootUri")
            w.WriteStartObject("capabilities")
            w.WriteEndObject()
            w.WriteEndObject())

        use initResp = readResponseById stdout 1L
        let initResult = (tryGetProperty initResp.RootElement "result").Value
        let caps = (tryGetProperty initResult "capabilities").Value
        let syncObj = (tryGetProperty caps "textDocumentSync").Value
        assertEqual "initialize: textDocumentSync.change = 1 (Full)" (Some 1) (tryGetInt syncObj "change")
        assertEqual "initialize: hoverProvider = true" true ((tryGetProperty caps "hoverProvider").Value.GetBoolean())
        assertEqual "initialize: definitionProvider = true" true ((tryGetProperty caps "definitionProvider").Value.GetBoolean())
        assertEqual "initialize: documentSymbolProvider = true" true ((tryGetProperty caps "documentSymbolProvider").Value.GetBoolean())
        assertTrue "initialize: completionProvider present" (tryGetProperty caps "completionProvider").IsSome "missing completionProvider"
        let serverInfo = (tryGetProperty initResult "serverInfo").Value
        assertEqual "initialize: serverInfo.name = clef-lsp" (Some "clef-lsp") (tryGetString serverInfo "name")

        sendNotification stdin "initialized" (fun w ->
            w.WriteStartObject()
            w.WriteEndObject())

        // --------------------------------------------------------------------
        // 2. textDocument/didOpen (valid Clef source -> 0 diagnostics)
        // --------------------------------------------------------------------
        Console.WriteLine("[2] Testing textDocument/didOpen (valid Clef -> 0 diagnostics)...")
        // Exact 0-based line indices:
        // 0: type Point = { X: int; Y: int }
        // 1: signature CounterSig =
        // 2:     val step : int -> int
        // 3: let add (x: int) (y: int) = x + y
        // 4: let inc n = add n 1
        // 5: let answer = inc 41
        // 6: let origin : Point = { X = 0; Y = 0 }
        // 7: module Helpers =
        // 8:     let double v = v * 2
        // 9: let _ = Console.
        let validSource =
            String.Join("\n", [|
                "type Point = { X: int; Y: int }"
                "let add (x: int) (y: int) = x + y"
                "let inc n = add n 1"
                "let answer = inc 41"
                "let origin : Point = { X = 0; Y = 0 }"
                "signature CounterSig ="
                "    val double : int -> int"
                "module Helpers ="
                "    let double v = v * 2"
            |])

        sendNotification stdin "textDocument/didOpen" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", docUri)
            w.WriteString("languageId", "clef")
            w.WriteNumber("version", 1)
            w.WriteString("text", validSource)
            w.WriteEndObject()
            w.WriteEndObject())

        use openDiagDoc = readDiagnosticsNotification stdout docUri
        let openDiagParams = (tryGetProperty openDiagDoc.RootElement "params").Value
        let openDiags = (tryGetProperty openDiagParams "diagnostics").Value
        assertEqual "didOpen: version = 1" (Some 1) (tryGetInt openDiagParams "version")
        assertTrue "didOpen: 0 diagnostics on valid Clef code" (openDiags.GetArrayLength() = 0) $"got {openDiags.GetArrayLength()}: {openDiags.GetRawText()}"

        // --------------------------------------------------------------------
        // 3. textDocument/hover (NTU inferred types)
        // --------------------------------------------------------------------
        Console.WriteLine("[3] Testing textDocument/hover...")
        let queryHover (reqId: int64) (line: int) (ch: int) : string =
            sendRequest stdin reqId "textDocument/hover" (fun w ->
                w.WriteStartObject()
                w.WriteStartObject("textDocument")
                w.WriteString("uri", docUri)
                w.WriteEndObject()
                w.WriteStartObject("position")
                w.WriteNumber("line", line)
                w.WriteNumber("character", ch)
                w.WriteEndObject()
                w.WriteEndObject())
            use resp = readResponseById stdout reqId
            match tryGetProperty resp.RootElement "result" with
            | Some r when r.ValueKind = JsonValueKind.Object ->
                match tryGetProperty r "contents" with
                | Some c -> defaultArg (tryGetString c "value") ""
                | None -> ""
            | _ -> ""

        let hoverIncDecl = queryHover 2L 2 5 // `inc` on line 2: "let inc n = add n 1"
        assertTrue "hover on `inc` decl shows `val inc : int -> int`"
            (hoverIncDecl.Contains("val inc : int -> int", StringComparison.Ordinal))
            $"got: {hoverIncDecl}"

        let hoverIncUse = queryHover 3L 3 14 // `inc` on line 3: "let answer = inc 41"
        assertTrue "hover on `inc` call site shows `val inc : int -> int`"
            (hoverIncUse.Contains("val inc : int -> int", StringComparison.Ordinal))
            $"got: {hoverIncUse}"

        let hoverAdd = queryHover 4L 1 5 // `add` on line 1
        assertTrue "hover on `add` shows `val add : int -> int -> int`"
            (hoverAdd.Contains("val add : int -> int -> int", StringComparison.Ordinal))
            $"got: {hoverAdd}"

        let hoverAnswer = queryHover 5L 3 6 // `answer` on line 3
        assertTrue "hover on `answer` shows `val answer : int`"
            (hoverAnswer.Contains("val answer : int", StringComparison.Ordinal))
            $"got: {hoverAnswer}"

        let hoverPoint = queryHover 6L 0 6 // `Point` on line 0
        assertTrue "hover on `Point` shows `type Point`"
            (hoverPoint.Contains("type Point", StringComparison.Ordinal))
            $"got: {hoverPoint}"

        let hoverOrigin = queryHover 7L 4 6 // `origin` on line 4
        assertTrue "hover on `origin` shows `val origin : Point`"
            (hoverOrigin.Contains("val origin : Point", StringComparison.Ordinal))
            $"got: {hoverOrigin}"

        let hoverSig = queryHover 8L 5 12 // `CounterSig` on line 5
        assertTrue "hover on `CounterSig` shows `signature CounterSig`"
            (hoverSig.Contains("signature CounterSig", StringComparison.Ordinal))
            $"got: {hoverSig}"

        // --------------------------------------------------------------------
        // 4. textDocument/definition
        // --------------------------------------------------------------------
        Console.WriteLine("[4] Testing textDocument/definition...")
        let queryDefLine (reqId: int64) (line: int) (ch: int) : (string * int) option =
            sendRequest stdin reqId "textDocument/definition" (fun w ->
                w.WriteStartObject()
                w.WriteStartObject("textDocument")
                w.WriteString("uri", docUri)
                w.WriteEndObject()
                w.WriteStartObject("position")
                w.WriteNumber("line", line)
                w.WriteNumber("character", ch)
                w.WriteEndObject()
                w.WriteEndObject())
            use resp = readResponseById stdout reqId
            match tryGetProperty resp.RootElement "result" with
            | Some r when r.ValueKind = JsonValueKind.Object ->
                match tryGetString r "uri", tryGetProperty r "range" with
                | Some u, Some rng ->
                    match tryGetProperty rng "start" |> Option.bind (fun s -> tryGetInt s "line") with
                    | Some ln -> Some (u, ln)
                    | None -> None
                | _ -> None
            | _ -> None

        assertEqual "definition of `inc` at call site -> line 2" (Some (docUri, 2)) (queryDefLine 9L 3 14)
        assertEqual "definition of `add` at call site -> line 1" (Some (docUri, 1)) (queryDefLine 10L 2 13)
        assertEqual "definition of param `n` inside `inc` -> line 2" (Some (docUri, 2)) (queryDefLine 11L 2 16)
        assertEqual "definition of `Point` type annotation -> line 0" (Some (docUri, 0)) (queryDefLine 12L 4 14)

        // --------------------------------------------------------------------
        // 5. textDocument/documentSymbol
        // --------------------------------------------------------------------
        Console.WriteLine("[5] Testing textDocument/documentSymbol...")
        sendRequest stdin 13L "textDocument/documentSymbol" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", docUri)
            w.WriteEndObject()
            w.WriteEndObject())

        use symResp = readResponseById stdout 13L
        let symsArr = (tryGetProperty symResp.RootElement "result").Value
        let symNames = ResizeArray<string>()
        let mutable helpersHasDouble = false
        let mutable pointHasXY = false
        for s in symsArr.EnumerateArray() do
            let nm = defaultArg (tryGetString s "name") ""
            symNames.Add(nm)
            if nm = "Helpers" then
                match tryGetProperty s "children" with
                | Some ch ->
                    for c in ch.EnumerateArray() do
                        if tryGetString c "name" = Some "double" then helpersHasDouble <- true
                | None -> ()
            elif nm = "Point" then
                match tryGetProperty s "children" with
                | Some ch ->
                    let mutable hasX = false
                    let mutable hasY = false
                    for c in ch.EnumerateArray() do
                        if tryGetString c "name" = Some "X" then hasX <- true
                        if tryGetString c "name" = Some "Y" then hasY <- true
                    pointHasXY <- hasX && hasY
                | None -> ()

        let hasSym name = symNames.Contains(name)
        assertTrue "documentSymbol contains Point" (hasSym "Point") $"got: {String.Join(',', symNames)}"
        assertTrue "documentSymbol Point has children X, Y" pointHasXY "missing X/Y fields"
        assertTrue "documentSymbol contains CounterSig" (hasSym "CounterSig") $"got: {String.Join(',', symNames)}"
        assertTrue "documentSymbol contains add" (hasSym "add") $"got: {String.Join(',', symNames)}"
        assertTrue "documentSymbol contains inc" (hasSym "inc") $"got: {String.Join(',', symNames)}"
        assertTrue "documentSymbol contains answer" (hasSym "answer") $"got: {String.Join(',', symNames)}"
        assertTrue "documentSymbol contains Helpers" (hasSym "Helpers") $"got: {String.Join(',', symNames)}"
        assertTrue "documentSymbol Helpers contains child double" helpersHasDouble "missing Helpers.double"

        // --------------------------------------------------------------------
        // 6. textDocument/completion (bindings + intrinsics + keywords)
        // --------------------------------------------------------------------
        Console.WriteLine("[6] Testing textDocument/completion...")
        sendRequest stdin 14L "textDocument/completion" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", docUri)
            w.WriteEndObject()
            w.WriteStartObject("position")
            w.WriteNumber("line", 8)
            w.WriteNumber("character", 0)
            w.WriteEndObject()
            w.WriteEndObject())

        use compResp = readResponseById stdout 14L
        let compResult = (tryGetProperty compResp.RootElement "result").Value
        let compItems = (tryGetProperty compResult "items").Value
        let compLabels = Collections.Generic.HashSet<string>(StringComparer.Ordinal)
        for item in compItems.EnumerateArray() do
            match tryGetString item "label" with
            | Some l -> compLabels.Add(l) |> ignore
            | None -> ()

        for expected in [| "add"; "inc"; "answer"; "Point"; "CounterSig"; "Console"; "Format"; "String"; "Array"; "Observable"; "Incremental"; "Actor"; "Js"; "let"; "match" |] do
            assertTrue $"completion contains `{expected}`" (compLabels.Contains(expected)) $"missing `{expected}`"

        // --------------------------------------------------------------------
        // 7. textDocument/didChange introducing type error -> CCS0001
        // --------------------------------------------------------------------
        Console.WriteLine("[7] Testing textDocument/didChange introducing type error (CCS0001)...")
        let brokenSource = validSource + "\nlet broken : int = \"not_an_int\""
        sendNotification stdin "textDocument/didChange" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", docUri)
            w.WriteNumber("version", 2)
            w.WriteEndObject()
            w.WriteStartArray("contentChanges")
            w.WriteStartObject()
            w.WriteString("text", brokenSource)
            w.WriteEndObject()
            w.WriteEndArray()
            w.WriteEndObject())

        use errDiagDoc = readDiagnosticsNotification stdout docUri
        let errDiagParams = (tryGetProperty errDiagDoc.RootElement "params").Value
        let errDiags = (tryGetProperty errDiagParams "diagnostics").Value
        assertEqual "didChange(broken): version = 2" (Some 2) (tryGetInt errDiagParams "version")
        assertTrue "didChange(broken): >= 1 diagnostic published" (errDiags.GetArrayLength() >= 1) $"count={errDiags.GetArrayLength()}"
        let mutable foundCcs0001 = false
        let mutable ccs0001Line = -1
        for d in errDiags.EnumerateArray() do
            if tryGetString d "code" = Some "CCS0001" then
                foundCcs0001 <- true
                ccs0001Line <-
                    tryGetProperty d "range"
                    |> Option.bind (fun r -> tryGetProperty r "start")
                    |> Option.bind (fun s -> tryGetInt s "line")
                    |> Option.defaultValue -1
        assertTrue "didChange(broken): diagnostic code CCS0001 present" foundCcs0001 "CCS0001 not found"
        assertEqual "didChange(broken): CCS0001 on 0-based line 9" 9 ccs0001Line

        // --------------------------------------------------------------------
        // 8. EditorRevision stale checkGeneration rejection -> ContentModified (-32801)
        // --------------------------------------------------------------------
        Console.WriteLine("[8] Testing EditorRevision stale generation rejection (-32801)...")
        sendRequest stdin 15L "textDocument/hover" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", docUri)
            w.WriteEndObject()
            w.WriteStartObject("position")
            w.WriteNumber("line", 4)
            w.WriteNumber("character", 5)
            w.WriteEndObject()
            w.WriteNumber("checkGeneration", 1) // stale! current generation is 2
            w.WriteEndObject())

        use staleResp = readResponseById stdout 15L
        let staleErrCode =
            tryGetProperty staleResp.RootElement "error"
            |> Option.bind (fun e -> tryGetInt e "code")
        assertEqual "stale checkGeneration rejected with ContentModified (-32801)" (Some ErrorCode.ContentModified) staleErrCode

        // --------------------------------------------------------------------
        // 9. textDocument/didChange fixing type error -> 0 diagnostics cleared
        // --------------------------------------------------------------------
        Console.WriteLine("[9] Testing textDocument/didChange fixing type error -> 0 diagnostics...")
        let fixedSource = validSource + "\nlet fixedVal : int = 123\nlet _ = Console."
        let fixedCleanSource = validSource + "\nlet fixedVal : int = 123"
        // First test dot-completion on `Console.`
        sendNotification stdin "textDocument/didChange" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", docUri)
            w.WriteNumber("version", 3)
            w.WriteEndObject()
            w.WriteStartArray("contentChanges")
            w.WriteStartObject()
            w.WriteString("text", fixedSource)
            w.WriteEndObject()
            w.WriteEndArray()
            w.WriteEndObject())
        use _dotDiag = readDiagnosticsNotification stdout docUri

        sendRequest stdin 16L "textDocument/completion" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", docUri)
            w.WriteEndObject()
            w.WriteStartObject("position")
            w.WriteNumber("line", 10)
            w.WriteNumber("character", 16) // right after "let _ = Console."
            w.WriteEndObject()
            w.WriteEndObject())
        use dotCompResp = readResponseById stdout 16L
        let dotItems = (tryGetProperty (tryGetProperty dotCompResp.RootElement "result").Value "items").Value
        let dotLabels = Collections.Generic.HashSet<string>(StringComparer.Ordinal)
        for item in dotItems.EnumerateArray() do
            match tryGetString item "label" with
            | Some l -> dotLabels.Add(l) |> ignore
            | None -> ()
        assertTrue "dot-completion after `Console.` contains `writeln`" (dotLabels.Contains("writeln")) "missing writeln"
        assertTrue "dot-completion after `Console.` contains `write`" (dotLabels.Contains("write")) "missing write"

        // Now send clean fixed source (version 4) and assert 0 diagnostics!
        sendNotification stdin "textDocument/didChange" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", docUri)
            w.WriteNumber("version", 4)
            w.WriteEndObject()
            w.WriteStartArray("contentChanges")
            w.WriteStartObject()
            w.WriteString("text", fixedCleanSource)
            w.WriteEndObject()
            w.WriteEndArray()
            w.WriteEndObject())

        use fixedDiagDoc = readDiagnosticsNotification stdout docUri
        let fixedDiagParams = (tryGetProperty fixedDiagDoc.RootElement "params").Value
        let fixedDiags = (tryGetProperty fixedDiagParams "diagnostics").Value
        assertEqual "didChange(fixed): version = 4" (Some 4) (tryGetInt fixedDiagParams "version")
        assertEqual "didChange(fixed): 0 diagnostics cleared" 0 (fixedDiags.GetArrayLength())

        let hoverFixed = queryHover 17L 9 6 // `fixedVal` on line 9
        assertTrue "hover on `fixedVal` shows `val fixedVal : int`"
            (hoverFixed.Contains("val fixedVal : int", StringComparison.Ordinal))
            $"got: {hoverFixed}"

        // --------------------------------------------------------------------
        // 10. textDocument/didClose -> clears diagnostics
        // --------------------------------------------------------------------
        Console.WriteLine("[10] Testing textDocument/didClose...")
        sendNotification stdin "textDocument/didClose" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", docUri)
            w.WriteEndObject()
            w.WriteEndObject())
        use closeDiagDoc = readDiagnosticsNotification stdout docUri
        let closeDiags = (tryGetProperty (tryGetProperty closeDiagDoc.RootElement "params").Value "diagnostics").Value
        assertEqual "didClose: emits empty diagnostics array" 0 (closeDiags.GetArrayLength())

        // --------------------------------------------------------------------
        // 11. shutdown + exit -> clean exit code 0
        // --------------------------------------------------------------------
        Console.WriteLine("[11] Testing shutdown + exit...")
        sendRequest stdin 18L "shutdown" (fun w -> w.WriteNullValue())
        use shutResp = readResponseById stdout 18L
        let shutResult = (tryGetProperty shutResp.RootElement "result").Value
        assertEqual "shutdown: result is null" JsonValueKind.Null shutResult.ValueKind

        sendNotification stdin "exit" (fun w -> w.WriteNullValue())
        stdin.Flush()
        stdin.Close()

        let exited = proc.WaitForExit(10000)
        assertTrue "clef-lsp exited cleanly within 10s" exited "process timed out"
        if exited then
            assertEqual "clef-lsp exit code = 0 after shutdown+exit" 0 proc.ExitCode
        stderrTask.Wait(2000) |> ignore
        let errOut = if stderrTask.IsCompleted then stderrTask.Result else ""
        if errOut.Length > 0 then
            Console.WriteLine($"[clef-lsp stderr]: {errOut}")
    finally
        if not proc.HasExited then
            try proc.Kill(true) with _ -> ()

    Console.WriteLine($"=== Clef.LSP E2E Results: {passedCount} passed, {failedCount} failed ===")
    if failedCount = 0 then 0 else 1

[<EntryPoint>]
let main _argv =
    runSuite ()
