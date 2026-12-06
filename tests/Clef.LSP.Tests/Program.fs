module Clef.LSP.Tests.Program

open System
open System.Buffers
open System.Collections.Generic
open System.Diagnostics
open System.IO
open System.Text
open System.Text.Json
open Fidelity.PHG.PhgRevision
open ClefCompilerService.ProjectService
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
    while found.IsNone && attempts < 32 do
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
    while found.IsNone && attempts < 32 do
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

let private readNotificationByMethod (stdout: Stream) (expectedMethod: string) : JsonDocument =
    let mutable found : JsonDocument option = None
    let mutable attempts = 0
    while found.IsNone && attempts < 32 do
        attempts <- attempts + 1
        let doc = readNextMessage stdout
        match tryGetString doc.RootElement "method" with
        | Some m when m = expectedMethod -> found <- Some doc
        | _ -> doc.Dispose()
    match found with
    | Some d -> d
    | None -> failwith $"Did not receive notification '{expectedMethod}'."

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

let private startServerProcess (exePath: string) (args: string) : Process =
    let psi = ProcessStartInfo(exePath, args)
    psi.UseShellExecute <- false
    psi.CreateNoWindow <- true
    psi.RedirectStandardInput <- true
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    let proc = new Process()
    proc.StartInfo <- psi
    if not (proc.Start()) then
        failwith "Failed to start clef-lsp process."
    proc

let private runSingleFileAndFeatureSuite (exePath: string) (args: string) =
    Console.WriteLine($"Spawning clef-lsp (Suite 1 — Core + Full LSP + clef/*): {exePath} {args}")
    use proc = startServerProcess exePath args
    let stderrTask = proc.StandardError.ReadToEndAsync()
    let stdin = proc.StandardInput.BaseStream
    let stdout = proc.StandardOutput.BaseStream
    let docUri = "file:///workspace/sample.clef"
    let contractUri = "file:///workspace/contracts.clef"

    try
        // --------------------------------------------------------------------
        // 1. initialize + initialized (all standard LSP capabilities)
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
        assertEqual "initialize: codeActionProvider = true" true ((tryGetProperty caps "codeActionProvider").Value.GetBoolean())
        assertEqual "initialize: inlayHintProvider = true" true ((tryGetProperty caps "inlayHintProvider").Value.GetBoolean())
        assertTrue "initialize: codeLensProvider present" (tryGetProperty caps "codeLensProvider").IsSome "missing codeLensProvider"

        let semProv = (tryGetProperty caps "semanticTokensProvider").Value
        assertEqual "initialize: semanticTokensProvider.full = true" true ((tryGetProperty semProv "full").Value.GetBoolean())
        let legend = (tryGetProperty semProv "legend").Value
        let tokTypes = (tryGetProperty legend "tokenTypes").Value
        let tokMods = (tryGetProperty legend "tokenModifiers").Value
        assertEqual "initialize: semanticTokens tokenTypes count = 17" 17 (tokTypes.GetArrayLength())
        assertEqual "initialize: semanticTokens tokenTypes[12] = clefContract" "clefContract" (tokTypes.[12].GetString())
        assertEqual "initialize: semanticTokens tokenModifiers count = 6" 6 (tokMods.GetArrayLength())
        assertEqual "initialize: semanticTokens tokenModifiers[4] = erased" "erased" (tokMods.[4].GetString())
        assertEqual "initialize: semanticTokens tokenModifiers[5] = dead" "dead" (tokMods.[5].GetString())

        let serverInfo = (tryGetProperty initResult "serverInfo").Value
        assertEqual "initialize: serverInfo.name = clef-lsp" (Some "clef-lsp") (tryGetString serverInfo "name")

        sendNotification stdin "initialized" (fun w ->
            w.WriteStartObject()
            w.WriteEndObject())

        // --------------------------------------------------------------------
        // 2. textDocument/didOpen (valid Clef source -> 0 diagnostics)
        // --------------------------------------------------------------------
        Console.WriteLine("[2] Testing textDocument/didOpen (valid Clef -> 0 diagnostics)...")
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
        // 3. textDocument/hover (NTU inferred types + PHG metadata block)
        // --------------------------------------------------------------------
        Console.WriteLine("[3] Testing textDocument/hover...")
        let queryHover (reqId: int64) (uri: string) (line: int) (ch: int) : string =
            sendRequest stdin reqId "textDocument/hover" (fun w ->
                w.WriteStartObject()
                w.WriteStartObject("textDocument")
                w.WriteString("uri", uri)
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

        let hoverIncDecl = queryHover 2L docUri 2 5
        assertTrue "hover on `inc` decl shows `val inc : int -> int`"
            (hoverIncDecl.Contains("val inc : int -> int", StringComparison.Ordinal))
            $"got: {hoverIncDecl}"
        assertTrue "hover on `inc` includes PHG metadata (Placement & Reachable)"
            (hoverIncDecl.Contains("Placement:", StringComparison.Ordinal) && hoverIncDecl.Contains("Reachable:", StringComparison.Ordinal))
            $"got: {hoverIncDecl}"

        let hoverIncUse = queryHover 3L docUri 3 14
        assertTrue "hover on `inc` call site shows `val inc : int -> int`"
            (hoverIncUse.Contains("val inc : int -> int", StringComparison.Ordinal))
            $"got: {hoverIncUse}"

        let hoverAdd = queryHover 4L docUri 1 5
        assertTrue "hover on `add` shows `val add : int -> int -> int`"
            (hoverAdd.Contains("val add : int -> int -> int", StringComparison.Ordinal))
            $"got: {hoverAdd}"

        let hoverAnswer = queryHover 5L docUri 3 6
        assertTrue "hover on `answer` shows `val answer : int`"
            (hoverAnswer.Contains("val answer : int", StringComparison.Ordinal))
            $"got: {hoverAnswer}"

        let hoverPoint = queryHover 6L docUri 0 6
        assertTrue "hover on `Point` shows `type Point`"
            (hoverPoint.Contains("type Point", StringComparison.Ordinal))
            $"got: {hoverPoint}"

        let hoverOrigin = queryHover 7L docUri 4 6
        assertTrue "hover on `origin` shows `val origin : Point`"
            (hoverOrigin.Contains("val origin : Point", StringComparison.Ordinal))
            $"got: {hoverOrigin}"

        let hoverSig = queryHover 8L docUri 5 12
        assertTrue "hover on `CounterSig` shows `signature CounterSig`"
            (hoverSig.Contains("signature CounterSig", StringComparison.Ordinal))
            $"got: {hoverSig}"

        // --------------------------------------------------------------------
        // 4. textDocument/definition
        // --------------------------------------------------------------------
        Console.WriteLine("[4] Testing textDocument/definition...")
        let queryDefLine (reqId: int64) (uri: string) (line: int) (ch: int) : (string * int) option =
            sendRequest stdin reqId "textDocument/definition" (fun w ->
                w.WriteStartObject()
                w.WriteStartObject("textDocument")
                w.WriteString("uri", uri)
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

        assertEqual "definition of `inc` at call site -> line 2" (Some (docUri, 2)) (queryDefLine 9L docUri 3 14)
        assertEqual "definition of `add` at call site -> line 1" (Some (docUri, 1)) (queryDefLine 10L docUri 2 13)
        assertEqual "definition of param `n` inside `inc` -> line 2" (Some (docUri, 2)) (queryDefLine 11L docUri 2 16)
        assertEqual "definition of `Point` type annotation -> line 0" (Some (docUri, 0)) (queryDefLine 12L docUri 4 14)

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
        // 6. textDocument/completion (bindings + intrinsics + contract keywords)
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
        let compLabels = HashSet<string>(StringComparer.Ordinal)
        for item in compItems.EnumerateArray() do
            match tryGetString item "label" with
            | Some l -> compLabels.Add(l) |> ignore
            | None -> ()

        for expected in [| "add"; "inc"; "answer"; "Point"; "CounterSig"; "Console"; "Format"; "String"; "Array"; "Observable"; "Incremental"; "Actor"; "Js"; "let"; "match"; "require"; "ensure"; "prove"; "check"; "invariant"; "decreases" |] do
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
            w.WriteNumber("checkGeneration", 1)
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
            w.WriteNumber("character", 16)
            w.WriteEndObject()
            w.WriteEndObject())
        use dotCompResp = readResponseById stdout 16L
        let dotItems = (tryGetProperty (tryGetProperty dotCompResp.RootElement "result").Value "items").Value
        let dotLabels = HashSet<string>(StringComparer.Ordinal)
        for item in dotItems.EnumerateArray() do
            match tryGetString item "label" with
            | Some l -> dotLabels.Add(l) |> ignore
            | None -> ()
        assertTrue "dot-completion after `Console.` contains `writeln`" (dotLabels.Contains("writeln")) "missing writeln"
        assertTrue "dot-completion after `Console.` contains `write`" (dotLabels.Contains("write")) "missing write"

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

        let hoverFixed = queryHover 17L docUri 9 6
        assertTrue "hover on `fixedVal` shows `val fixedVal : int`"
            (hoverFixed.Contains("val fixedVal : int", StringComparison.Ordinal))
            $"got: {hoverFixed}"

        // --------------------------------------------------------------------
        // 10. SemanticTokens, InlayHints, CodeLens, CodeAction & clef/* on contracts/obligations
        // --------------------------------------------------------------------
        Console.WriteLine("[10] Testing semanticTokens/full, inlayHint, codeLens, codeAction & clef/* endpoints...")
        // Exact 0-based line indices:
        // 0: // RFC 0004 contract & obligation sample
        // 1: let safeDiv (a: int) (b: int) =
        // 2:     require (b <> 0)
        // 3:     a / b
        // 4: let unsafeDiv (a: int) (d: int) =
        // 5:     a / d
        // 6: let checkProof (x: int) =
        // 7:     prove (x > 0)
        // 8:     let mutable acc = x
        // 9:     acc
        // 10: let deadHelper z = z + 1
        // 11: [<EntryPoint>]
        // 12: let main _ =
        // 13:     let r = safeDiv 10 2
        // 14:     let u = unsafeDiv 10 5
        // 15:     let p = checkProof 3
        // 16:     r + u + p
        let contractSource =
            String.Join("\n", [|
                "// RFC 0004 contract & obligation sample"
                "let safeDiv (a: int) (b: int) ="
                "    require (b <> 0)"
                "    a / b"
                "let unsafeDiv (a: int) (d: int) ="
                "    a / d"
                "let checkProof (x: int) ="
                "    prove (x > 0)"
                "    let mutable acc = x"
                "    acc"
                "let deadHelper z = z + 1"
                "[<EntryPoint>]"
                "let main _ ="
                "    let r = safeDiv 10 2"
                "    let u = unsafeDiv 10 5"
                "    let p = checkProof 3"
                "    r + u + p"
            |])

        sendNotification stdin "textDocument/didOpen" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", contractUri)
            w.WriteString("languageId", "clef")
            w.WriteNumber("version", 1)
            w.WriteString("text", contractSource)
            w.WriteEndObject()
            w.WriteEndObject())
        use _cDiag = readDiagnosticsNotification stdout contractUri
        use wsUpd = readNotificationByMethod stdout "clef/workspaceUpdated"
        assertTrue "clef/workspaceUpdated emitted after didOpen" (tryGetProperty wsUpd.RootElement "params").IsSome "missing params"

        // 10a. textDocument/semanticTokens/full
        sendRequest stdin 20L "textDocument/semanticTokens/full" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", contractUri)
            w.WriteEndObject()
            w.WriteEndObject())
        use semResp = readResponseById stdout 20L
        let semData = (tryGetProperty (tryGetProperty semResp.RootElement "result").Value "data").Value
        let semLen = semData.GetArrayLength()
        assertTrue "semanticTokens/full: non-empty multiple of 5" (semLen > 0 && semLen % 5 = 0) $"len={semLen}"
        let mutable allValidDeltas = true
        let mutable sawContractTok = false
        let mutable sawMutableMod = false
        let mutable sawDeadMod = false
        let mutable sawCommentTok = false
        let mutable i = 0
        while i + 4 < semLen do
            let dl = semData.[i].GetInt32()
            let ds = semData.[i + 1].GetInt32()
            let len = semData.[i + 2].GetInt32()
            let tt = semData.[i + 3].GetInt32()
            let tm = semData.[i + 4].GetInt32()
            if dl < 0 || ds < 0 || len <= 0 then allValidDeltas <- false
            if tt = SemanticTokenType.ClefContract then sawContractTok <- true
            if tt = SemanticTokenType.Comment then sawCommentTok <- true
            if (tm &&& SemanticTokenMod.Mutable) <> 0 then sawMutableMod <- true
            if (tm &&& SemanticTokenMod.Dead) <> 0 then sawDeadMod <- true
            i <- i + 5
        assertTrue "semanticTokens/full: strictly non-negative deltas & positive lengths" allValidDeltas "invalid delta tuple"
        assertTrue "semanticTokens/full: classifies RFC 0004 contract keywords as clefContract (12)" sawContractTok "no clefContract token"
        assertTrue "semanticTokens/full: classifies comments" sawCommentTok "no comment token"
        assertTrue "semanticTokens/full: marks mutable binding with mutable modifier" sawMutableMod "no mutable modifier"
        assertTrue "semanticTokens/full: marks unreachable deadHelper with dead modifier" sawDeadMod "no dead modifier"

        // 10b. textDocument/inlayHint
        sendRequest stdin 21L "textDocument/inlayHint" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", contractUri)
            w.WriteEndObject()
            w.WriteStartObject("range")
            w.WriteStartObject("start"); w.WriteNumber("line", 0); w.WriteNumber("character", 0); w.WriteEndObject()
            w.WriteStartObject("end"); w.WriteNumber("line", 16); w.WriteNumber("character", 40); w.WriteEndObject()
            w.WriteEndObject()
            w.WriteEndObject())
        use inlayResp = readResponseById stdout 21L
        let inlayArr = (tryGetProperty inlayResp.RootElement "result").Value
        assertTrue "inlayHint: emits settled width/range/carrier hints for bindings" (inlayArr.GetArrayLength() >= 2) $"count={inlayArr.GetArrayLength()}"
        let mutable sawWidthOrCarrier = false
        let mutable sawDupObBadge = false
        for h in inlayArr.EnumerateArray() do
            let lbl = defaultArg (tryGetString h "label") ""
            if lbl.Contains("u8", StringComparison.Ordinal) || lbl.Contains("DirectFnPtr", StringComparison.Ordinal) || lbl.Contains("i64", StringComparison.Ordinal) then
                sawWidthOrCarrier <- true
            if lbl.Contains("✓ elided", StringComparison.Ordinal) || lbl.Contains("⚡ check", StringComparison.Ordinal) || lbl.Contains("✗ violated", StringComparison.Ordinal) then
                sawDupObBadge <- true
        assertTrue "inlayHint: includes settled width/carrier metadata" sawWidthOrCarrier $"hints={inlayArr.GetRawText()}"
        assertTrue "inlayHint: does not duplicate gutter obligation badges" (not sawDupObBadge) $"hints={inlayArr.GetRawText()}"

        // 10b2. Soundness regression: missing record field `.Length` + signed record `.Length` + primitive `.Length`
        let dotErrUri = "file:///C:/clef_lsp_test/dot_soundness.clef"
        let dotErrSrc =
            "type ByteBuf = { mutable Data: int array; mutable Len: int }\n" +
            "type SignedBox = { Length: int }\n" +
            "let badField (b: ByteBuf) = prove (b.Length >= 0)\n" +
            "let badSigned (r: SignedBox) = prove (r.Length >= 0)\n" +
            "let badPrim (x: int) = x.Length\n"
        sendNotification stdin "textDocument/didOpen" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", dotErrUri)
            w.WriteString("languageId", "clef")
            w.WriteNumber("version", 1)
            w.WriteString("text", dotErrSrc)
            w.WriteEndObject()
            w.WriteEndObject())
        use dotDiagsDoc = readNotificationByMethod stdout "textDocument/publishDiagnostics"
        let dotDiags = (tryGetProperty (tryGetProperty dotDiagsDoc.RootElement "params").Value "diagnostics").Value
        let mutable sawCcs0039 = 0
        let mutable sawCcs8483 = 0
        for d in dotDiags.EnumerateArray() do
            let c = defaultArg (tryGetString d "code") ""
            if c = "CCS0039" then sawCcs0039 <- sawCcs0039 + 1
            elif c = "CCS8483" then sawCcs8483 <- sawCcs8483 + 1
        assertTrue "dot soundness: b.Length & int.Length both emit CCS0039" (sawCcs0039 >= 2) $"CCS0039={sawCcs0039}, diags={dotDiags.GetRawText()}"
        assertTrue "dot soundness: badField & signed record Length both emit CCS8483" (sawCcs8483 >= 2) $"CCS8483={sawCcs8483}, diags={dotDiags.GetRawText()}"
        assertTrue "dot soundness: CCS0039 explains missing field on ByteBuf" (dotDiags.GetRawText().Contains("Length") && dotDiags.GetRawText().Contains("ByteBuf")) $"diags={dotDiags.GetRawText()}"

        // 10b3. Record-field precondition propagation & rich CCS8483 message + Quick Fix
        let recPropUri = "file:///C:/clef_lsp_test/record_prop.clef"
        let recPropFail =
            "type ByteBuf = { mutable Data: int array; mutable Len: int }\n" +
            "let pushByte (b: ByteBuf) (v: int) : unit =\n" +
            "    require b.Len >= 0\n" +
            "    b.Len <- b.Len + 1\n" +
            "let pushChar (b: ByteBuf) (c: int) : unit =\n" +
            "    pushByte b c\n"
        sendNotification stdin "textDocument/didOpen" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", recPropUri)
            w.WriteString("languageId", "clef")
            w.WriteNumber("version", 1)
            w.WriteString("text", recPropFail)
            w.WriteEndObject()
            w.WriteEndObject())
        use recFailDoc = readNotificationByMethod stdout "textDocument/publishDiagnostics"
        let recFailText = recFailDoc.RootElement.GetRawText()
        assertTrue "record-field require failure: mentions callee pushByte and predicate b.Len >= 0"
            (recFailText.Contains("pushByte") && recFailText.Contains("b.Len >= 0")) $"diags={recFailText}"

        let recPropOk =
            "type ByteBuf = { mutable Data: int array; mutable Len: int }\n" +
            "let pushByte (b: ByteBuf) (v: int) : unit =\n" +
            "    require b.Len >= 0\n" +
            "    b.Len <- b.Len + 1\n" +
            "let pushChar (b: ByteBuf) (c: int) : unit =\n" +
            "    require b.Len >= 0\n" +
            "    pushByte b c\n"
        sendNotification stdin "textDocument/didChange" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument"); w.WriteString("uri", recPropUri); w.WriteNumber("version", 2); w.WriteEndObject()
            w.WriteStartArray("contentChanges"); w.WriteStartObject(); w.WriteString("text", recPropOk); w.WriteEndObject(); w.WriteEndArray()
            w.WriteEndObject())
        use recOkDoc = readNotificationByMethod stdout "textDocument/publishDiagnostics"
        let recOkDiags = (tryGetProperty (tryGetProperty recOkDoc.RootElement "params").Value "diagnostics").Value
        assertEqual "record-field require propagation: adding require b.Len >= 0 discharges pushByte call (0 diags)" 0 (recOkDiags.GetArrayLength())

        // 10b4. Symbolic ArrayIndexBounds discharge via record-field contracts (`b.Len >= 0 && b.Len < b.Data.Length`) + arena gutter
        let boundsUri = "file:///C:/clef_lsp_test/bounds_discharge.clef"
        let boundsSrc =
            "type ByteBuf = { mutable Data: int array; mutable Len: int }\n" +
            "let pushSafe (b: ByteBuf) (v: int) : unit =\n" +
            "    require b.Len >= 0\n" +
            "    require b.Len < b.Data.Length\n" +
            "    b.Data.[b.Len] <- v &&& 255\n" +
            "    b.Len <- b.Len + 1\n"
        sendNotification stdin "textDocument/didOpen" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", boundsUri)
            w.WriteString("languageId", "clef")
            w.WriteNumber("version", 1)
            w.WriteString("text", boundsSrc)
            w.WriteEndObject()
            w.WriteEndObject())
        use boundsDiagDoc = readNotificationByMethod stdout "textDocument/publishDiagnostics"
        let boundsDiags = (tryGetProperty (tryGetProperty boundsDiagDoc.RootElement "params").Value "diagnostics").Value
        assertEqual "bounds discharge: 0 diagnostics on guarded ByteBuf write" 0 (boundsDiags.GetArrayLength())
        sendRequest stdin 29L "clef/gutter" (fun w ->
            w.WriteStartObject(); w.WriteString("uri", boundsUri); w.WriteEndObject())
        use boundsGutResp = readResponseById stdout 29L
        let boundsMarkers = (tryGetProperty (tryGetProperty boundsGutResp.RootElement "result").Value "markers").Value
        let mutable line4Proved = false
        let mutable line1NotPending = true
        for m in boundsMarkers.EnumerateArray() do
            let ln = defaultArg (tryGetInt m "line") -1
            let mk = defaultArg (tryGetString m "kind") ""
            if ln = 4 && mk = "proved" then line4Proved <- true
            if ln = 1 && mk = "pending" then line1NotPending <- false
        assertTrue "bounds discharge: b.Data.[b.Len] <- ... discharged statically (proved)" line4Proved $"markers={boundsMarkers.GetRawText()}"
        assertTrue "arena region: non-stack function header is NOT flagged amber pending" line1NotPending $"markers={boundsMarkers.GetRawText()}"

        // 10c. textDocument/codeLens
        sendRequest stdin 22L "textDocument/codeLens" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", contractUri)
            w.WriteEndObject()
            w.WriteEndObject())
        use lensResp = readResponseById stdout 22L
        let lensArr = (tryGetProperty lensResp.RootElement "result").Value
        assertTrue "codeLens: emits lenses above top-level functions" (lensArr.GetArrayLength() >= 3) $"count={lensArr.GetArrayLength()}"
        let mutable sawWorkbenchCmd = false
        for l in lensArr.EnumerateArray() do
            match tryGetProperty l "command" with
            | Some cmd when tryGetString cmd "command" = Some "clef.openWorkbenchForNode" ->
                match tryGetProperty cmd "arguments" with
                | Some argsArr when argsArr.GetArrayLength() = 3 -> sawWorkbenchCmd <- true
                | _ -> ()
            | _ -> ()
        assertTrue "codeLens: command is clef.openWorkbenchForNode with [uri, nodeId, line]" sawWorkbenchCmd $"lenses={lensArr.GetRawText()}"

        // 10d. textDocument/codeAction — DivisorNonZero quickfix on line 5 (`a / d`)
        sendRequest stdin 23L "textDocument/codeAction" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", contractUri)
            w.WriteEndObject()
            w.WriteStartObject("range")
            w.WriteStartObject("start"); w.WriteNumber("line", 5); w.WriteNumber("character", 4); w.WriteEndObject()
            w.WriteStartObject("end"); w.WriteNumber("line", 5); w.WriteNumber("character", 9); w.WriteEndObject()
            w.WriteEndObject()
            w.WriteStartObject("context"); w.WriteStartArray("diagnostics"); w.WriteEndArray(); w.WriteEndObject()
            w.WriteEndObject())
        use divActResp = readResponseById stdout 23L
        let divActs = (tryGetProperty divActResp.RootElement "result").Value
        let mutable sawDivGuardFix = false
        let mutable sawInspectAct = false
        for act in divActs.EnumerateArray() do
            let title = defaultArg (tryGetString act "title") ""
            if title.Contains("require (d <> 0)", StringComparison.Ordinal) then
                match tryGetProperty act "edit" with
                | Some ed ->
                    let raw = ed.GetRawText()
                    if raw.Contains("require (d <> 0)", StringComparison.Ordinal) then
                        sawDivGuardFix <- true
                | None -> ()
            if title.Contains("Inspect in Clef Hypergraph Workbench", StringComparison.Ordinal) then
                sawInspectAct <- true
        assertTrue "codeAction(DivisorNonZero): offers require (d <> 0) WorkspaceEdit quickfix" sawDivGuardFix $"got: {divActs.GetRawText()}"
        assertTrue "codeAction(DivisorNonZero): offers Inspect in Clef Hypergraph Workbench action" sawInspectAct $"got: {divActs.GetRawText()}"

        // 10e. textDocument/codeAction — prove -> check quickfix on line 7 (`prove (x > 0)`)
        sendRequest stdin 24L "textDocument/codeAction" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", contractUri)
            w.WriteEndObject()
            w.WriteStartObject("range")
            w.WriteStartObject("start"); w.WriteNumber("line", 7); w.WriteNumber("character", 4); w.WriteEndObject()
            w.WriteStartObject("end"); w.WriteNumber("line", 7); w.WriteNumber("character", 17); w.WriteEndObject()
            w.WriteEndObject()
            w.WriteStartObject("context"); w.WriteStartArray("diagnostics"); w.WriteEndArray(); w.WriteEndObject()
            w.WriteEndObject())
        use proveActResp = readResponseById stdout 24L
        let proveActs = (tryGetProperty proveActResp.RootElement "result").Value
        let mutable sawProveToCheck = false
        for act in proveActs.EnumerateArray() do
            if tryGetString act "title" = Some "Convert prove to runtime check" then
                match tryGetProperty act "edit" with
                | Some ed when ed.GetRawText().Contains("\"newText\":\"check\"", StringComparison.Ordinal) ->
                    sawProveToCheck <- true
                | _ -> ()
        assertTrue "codeAction(prove): offers Convert prove to runtime check quickfix" sawProveToCheck $"got: {proveActs.GetRawText()}"

        // 10f. clef/obligations
        sendRequest stdin 25L "clef/obligations" (fun w ->
            w.WriteStartObject()
            w.WriteString("uri", contractUri)
            w.WriteEndObject())
        use obResp = readResponseById stdout 25L
        let obRes = (tryGetProperty obResp.RootElement "result").Value
        let obSummary = (tryGetProperty obRes "summary").Value
        let obItems = (tryGetProperty obRes "items").Value
        let obTotal = defaultArg (tryGetInt obSummary "total") 0
        assertEqual "clef/obligations: uri matches" (Some contractUri) (tryGetString obRes "uri")
        assertTrue "clef/obligations: total >= 2 (safeDiv + unsafeDiv)" (obTotal >= 2) $"total={obTotal}"
        assertEqual "clef/obligations: items.Length = summary.total" obTotal (obItems.GetArrayLength())
        let mutable sawStaticDiv = false
        let mutable sawPendingDiv = false
        for it in obItems.EnumerateArray() do
            let k = defaultArg (tryGetString it "kind") ""
            let st = defaultArg (tryGetString it "status") ""
            if k = "DivisorNonZero" && st = "static" then sawStaticDiv <- true
            if k = "DivisorNonZero" && st = "pending" then sawPendingDiv <- true
        assertTrue "clef/obligations: safeDiv DivisorNonZero discharged statically" sawStaticDiv $"items={obItems.GetRawText()}"
        assertTrue "clef/obligations: unsafeDiv DivisorNonZero is pending" sawPendingDiv $"items={obItems.GetRawText()}"

        // 10g. clef/gutter
        sendRequest stdin 26L "clef/gutter" (fun w ->
            w.WriteStartObject()
            w.WriteString("uri", contractUri)
            w.WriteEndObject())
        use gutResp = readResponseById stdout 26L
        let gutRes = (tryGetProperty gutResp.RootElement "result").Value
        let gutMarkers = (tryGetProperty gutRes "markers").Value
        assertEqual "clef/gutter: uri matches" (Some contractUri) (tryGetString gutRes "uri")
        assertTrue "clef/gutter: markers emitted for obligation lines" (gutMarkers.GetArrayLength() >= 2) $"count={gutMarkers.GetArrayLength()}"

        // 10h. clef/hypergraph
        sendRequest stdin 27L "clef/hypergraph" (fun w ->
            w.WriteStartObject()
            w.WriteString("uri", contractUri)
            w.WriteEndObject())
        use hgResp = readResponseById stdout 27L
        let hgRes = (tryGetProperty hgResp.RootElement "result").Value
        let hgStats = (tryGetProperty hgRes "stats").Value
        let hgNodes = (tryGetProperty hgRes "nodes").Value
        let hgEdges = (tryGetProperty hgRes "edges").Value
        assertTrue "clef/hypergraph: stats.totalNodes > 0" (defaultArg (tryGetInt hgStats "totalNodes") 0 > 0) "totalNodes=0"
        assertTrue "clef/hypergraph: stats.obligations >= 2" (defaultArg (tryGetInt hgStats "obligations") 0 >= 2) "obligations<2"
        assertTrue "clef/hypergraph: nodes non-empty" (hgNodes.GetArrayLength() >= 4) $"nodes={hgNodes.GetArrayLength()}"
        assertTrue "clef/hypergraph: edges non-empty (calls/obligations)" (hgEdges.GetArrayLength() >= 2) $"edges={hgEdges.GetArrayLength()}"

        // 10c. Pure NTU `int` + `require (0 <= v && v <= 255)` discharges FFI `RangeBounds` (`Uint8`) statically!
        let rangeUri = "file:///C:/wk/test/RangeElide.clef"
        let rangeSrc =
            String.Join("\n", [|
                "module RangeElide"
                "[<FidelityExtern(\"c\", \"c_put_u8\", Ret = Sint32)>]"
                "val c_put_u8 ([<Abi(Uint8)>] b: int) : int"
                "let pushSafe (v: int) : int ="
                "    require (0 <= v && v <= 255)"
                "    c_put_u8 v"
                "let pushUnsafe (v: int) : int ="
                "    c_put_u8 v"
            |])
        sendNotification stdin "textDocument/didOpen" (fun w ->
            w.WriteStartObject()
            w.WriteStartObject("textDocument")
            w.WriteString("uri", rangeUri)
            w.WriteString("languageId", "clef")
            w.WriteNumber("version", 1)
            w.WriteString("text", rangeSrc)
            w.WriteEndObject()
            w.WriteEndObject())
        use rangeDiagDoc = readDiagnosticsNotification stdout rangeUri
        let rangeDiags = (tryGetProperty (tryGetProperty rangeDiagDoc.RootElement "params").Value "diagnostics").Value
        assertEqual "RangeElide: zero diagnostics" 0 (rangeDiags.GetArrayLength())
        sendRequest stdin 270L "clef/obligations" (fun w ->
            w.WriteStartObject()
            w.WriteString("uri", rangeUri)
            w.WriteEndObject())
        use rangeObResp = readResponseById stdout 270L
        let rangeObs = (tryGetProperty (tryGetProperty rangeObResp.RootElement "result").Value "items").Value
        let mutable safeRangeElided = false
        let mutable unsafeRangePending = false
        for ob in rangeObs.EnumerateArray() do
            let kind = defaultArg (tryGetString ob "kind") ""
            let status = defaultArg (tryGetString ob "status") ""
            let line =
                match tryGetProperty ob "range" |> Option.bind (fun r -> tryGetProperty r "start") |> Option.bind (fun s -> tryGetInt s "line") with
                | Some ln -> ln
                | None -> defaultArg (tryGetInt ob "line") -1
            if kind = "RangeBounds" && line = 5 && status = "static" then safeRangeElided <- true
            if kind = "RangeBounds" && line = 7 && status = "pending" then unsafeRangePending <- true
        assertTrue "RangeElide: require (0 <= v && v <= 255) discharges Uint8 RangeBounds statically" safeRangeElided $"raw={rangeObs.GetRawText()}"
        assertTrue "RangeElide: uncontracted Uint8 call stays pending RangeBounds" unsafeRangePending $"raw={rangeObs.GetRawText()}"

        // --------------------------------------------------------------------
        // 11. textDocument/didClose -> clears diagnostics
        // --------------------------------------------------------------------
        Console.WriteLine("[11] Testing textDocument/didClose...")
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
        // 12. shutdown + exit -> clean exit code 0
        // --------------------------------------------------------------------
        Console.WriteLine("[12] Testing shutdown + exit...")
        sendRequest stdin 28L "shutdown" (fun w -> w.WriteNullValue())
        use shutResp = readResponseById stdout 28L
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

let private runMultiProjectFidprojDagSuite (exePath: string) (args: string) =
    Console.WriteLine($"[13] Testing multi-file .fidproj + Ranvier.Dag + BAREWire FPHGIDX4 cache...")
    let tempRoot = Path.Combine(Path.GetTempPath(), $"clef-lsp-fidproj-test-{Guid.NewGuid():N}")
    let coreDir = Path.Combine(tempRoot, "CoreLib")
    let appDir = Path.Combine(tempRoot, "App")
    Directory.CreateDirectory(coreDir) |> ignore
    Directory.CreateDirectory(appDir) |> ignore

    try
        let coreFidproj = Path.Combine(coreDir, "CoreLib.fidproj")
        let mathFile = Path.Combine(coreDir, "MathUtil.clef")
        let appFidproj = Path.Combine(appDir, "App.fidproj")
        let helpersFile = Path.Combine(appDir, "Helpers.clef")
        let mainFile = Path.Combine(appDir, "Main.clef")

        File.WriteAllText(
            coreFidproj,
            String.Join("\n", [|
                "[package]"
                "name = \"CoreLib\""
                "version = \"0.1.0\""
                "[build]"
                "output = \"CoreLib\""
                "sources = [\"MathUtil.clef\"]"
            |]))
        File.WriteAllText(
            mathFile,
            String.Join("\n", [|
                "module MathUtil"
                "let square (x: int) = x * x"
            |]))
        File.WriteAllText(
            appFidproj,
            String.Join("\n", [|
                "[package]"
                "name = \"App\""
                "version = \"0.1.0\""
                "[dependencies]"
                "corelib = { path = \"../CoreLib\" }"
                "[build]"
                "output = \"App\""
                "sources = [\"Helpers.clef\", \"Main.clef\"]"
            |]))
        let helpersSrc =
            String.Join("\n", [|
                "module Helpers"
                "let scale (k: int) (v: int) = k * v"
            |])
        let mainSrc =
            String.Join("\n", [|
                "module Main"
                "let compute (n: int) ="
                "    require (n <> 0)"
                "    let s = MathUtil.square n"
                "    let t = Helpers.scale 2 s"
                "    t / n"
            |])
        File.WriteAllText(helpersFile, helpersSrc)
        File.WriteAllText(mainFile, mainSrc)

        let rootUri = Uri(tempRoot).AbsoluteUri
        let mainUri = Uri(mainFile).AbsoluteUri
        let helpersUri = Uri(helpersFile).AbsoluteUri
        let mathUri = Uri(mathFile).AbsoluteUri

        use proc = startServerProcess exePath args
        let stderrTask = proc.StandardError.ReadToEndAsync()
        let stdin = proc.StandardInput.BaseStream
        let stdout = proc.StandardOutput.BaseStream

        try
            sendRequest stdin 1L "initialize" (fun w ->
                w.WriteStartObject()
                w.WriteNull("processId")
                w.WriteString("rootUri", rootUri)
                w.WriteStartObject("capabilities")
                w.WriteEndObject()
                w.WriteEndObject())
            use _initResp = readResponseById stdout 1L
            sendNotification stdin "initialized" (fun w -> w.WriteStartObject(); w.WriteEndObject())

            // Open Main.clef (belongs to App.fidproj which depends on CoreLib.fidproj)
            sendNotification stdin "textDocument/didOpen" (fun w ->
                w.WriteStartObject()
                w.WriteStartObject("textDocument")
                w.WriteString("uri", mainUri)
                w.WriteString("languageId", "clef")
                w.WriteNumber("version", 1)
                w.WriteString("text", mainSrc)
                w.WriteEndObject()
                w.WriteEndObject())

            use openDiag = readDiagnosticsNotification stdout mainUri
            let diagArr = (tryGetProperty (tryGetProperty openDiag.RootElement "params").Value "diagnostics").Value
            assertTrue "fidproj(Main.clef): 0 diagnostics with cross-file & cross-project calls"
                (diagArr.GetArrayLength() = 0)
                $"got {diagArr.GetRawText()}"

            // Cross-file go-to-definition: Helpers.scale on line 4 (`    let t = Helpers.scale 2 s`, col 21 = `scale`)
            sendRequest stdin 2L "textDocument/definition" (fun w ->
                w.WriteStartObject()
                w.WriteStartObject("textDocument"); w.WriteString("uri", mainUri); w.WriteEndObject()
                w.WriteStartObject("position"); w.WriteNumber("line", 4); w.WriteNumber("character", 21); w.WriteEndObject()
                w.WriteEndObject())
            use defHelpersResp = readResponseById stdout 2L
            let defHelpersUri =
                tryGetProperty defHelpersResp.RootElement "result"
                |> Option.bind (fun r -> tryGetString r "uri")
            assertTrue "fidproj cross-file definition: `scale` jumps to Helpers.clef"
                (defHelpersUri.IsSome && defHelpersUri.Value.EndsWith("Helpers.clef", StringComparison.OrdinalIgnoreCase))
                $"got: {defHelpersResp.RootElement.GetRawText()}"

            // Cross-project go-to-definition: MathUtil.square on line 3 (`    let s = MathUtil.square n`, col 22 = `square`)
            sendRequest stdin 3L "textDocument/definition" (fun w ->
                w.WriteStartObject()
                w.WriteStartObject("textDocument"); w.WriteString("uri", mainUri); w.WriteEndObject()
                w.WriteStartObject("position"); w.WriteNumber("line", 3); w.WriteNumber("character", 22); w.WriteEndObject()
                w.WriteEndObject())
            use defMathResp = readResponseById stdout 3L
            let defMathUri =
                tryGetProperty defMathResp.RootElement "result"
                |> Option.bind (fun r -> tryGetString r "uri")
            assertTrue "fidproj cross-project definition: `square` jumps to MathUtil.clef"
                (defMathUri.IsSome && defMathUri.Value.EndsWith("MathUtil.clef", StringComparison.OrdinalIgnoreCase))
                $"got: {defMathResp.RootElement.GetRawText()}"

            // Cross-file completion in Main.clef should include `scale` and `square`
            sendRequest stdin 4L "textDocument/completion" (fun w ->
                w.WriteStartObject()
                w.WriteStartObject("textDocument"); w.WriteString("uri", mainUri); w.WriteEndObject()
                w.WriteStartObject("position"); w.WriteNumber("line", 5); w.WriteNumber("character", 4); w.WriteEndObject()
                w.WriteEndObject())
            use compResp = readResponseById stdout 4L
            let compItems = (tryGetProperty (tryGetProperty compResp.RootElement "result").Value "items").Value
            let labels = HashSet<string>(StringComparer.Ordinal)
            for it in compItems.EnumerateArray() do
                match tryGetString it "label" with Some l -> labels.Add(l) |> ignore | None -> ()
            assertTrue "fidproj cross-file completion contains `scale`" (labels.Contains("scale")) "missing scale"
            assertTrue "fidproj cross-project completion contains `square`" (labels.Contains("square")) "missing square"

            // clef/workspaceStatus: both CoreLib & App discovered, initial miss persisted to .clef/cache/*.fphgidx
            sendRequest stdin 5L "clef/workspaceStatus" (fun w -> w.WriteStartObject(); w.WriteEndObject())
            use wsResp = readResponseById stdout 5L
            let wsRes = (tryGetProperty wsResp.RootElement "result").Value
            let projs = (tryGetProperty wsRes "projects").Value
            assertEqual "clef/workspaceStatus: discovered 2 .fidproj projects" 2 (projs.GetArrayLength())
            let initialMisses = defaultArg (tryGetInt wsRes "cacheMisses") 0
            assertTrue "clef/workspaceStatus: initial compile records cache misses >= 2" (initialMisses >= 2) $"misses={initialMisses}"

            let mutable appCachePath = ""
            let mutable appHasDepCoreLib = false
            for p in projs.EnumerateArray() do
                if tryGetString p "name" = Some "App" then
                    appCachePath <- defaultArg (tryGetString p "cachePath") ""
                    match tryGetProperty p "dependencies" with
                    | Some deps ->
                        for d in deps.EnumerateArray() do
                            if d.GetString() = "CoreLib" then appHasDepCoreLib <- true
                    | None -> ()
            assertTrue "clef/workspaceStatus: App lists CoreLib dependency" appHasDepCoreLib $"ws={wsRes.GetRawText()}"
            assertTrue "BAREWire FPHGIDX4 cache file written under App/.clef/cache/*.fphgidx"
                (appCachePath.EndsWith(".fphgidx", StringComparison.OrdinalIgnoreCase) && File.Exists(appCachePath))
                $"cachePath='{appCachePath}'"

            // Verify written FPHGIDX4 file directly with ProjectService.openRevisionBinaryZeroCopy!
            if File.Exists(appCachePath) then
                let rawBytes = File.ReadAllBytes(appCachePath)
                let mutable view = PhgRevisionBinary.PhgRevisionView()
                let verified = openRevisionBinaryZeroCopy (ReadOnlySpan<byte>(rawBytes)) true &view
                assertTrue "BAREWire FPHGIDX4 cache verifies with openRevisionBinaryZeroCopy"
                    (match verified with Ok () -> view.TotalNodeCount > 0 | Error _ -> false)
                    $"result={verified}"

            // clef/rebuildDag { clearCache: false } -> warm disk FPHGIDX4 cache hits!
            sendRequest stdin 6L "clef/rebuildDag" (fun w ->
                w.WriteStartObject()
                w.WriteBoolean("clearCache", false)
                w.WriteEndObject())
            use warmResp = readResponseById stdout 6L
            let warmRes = (tryGetProperty warmResp.RootElement "result").Value
            let warmHits = defaultArg (tryGetInt warmRes "cacheHits") 0
            assertTrue "clef/rebuildDag(clearCache=false): warm FPHGIDX4 cache hits >= 2" (warmHits >= 2) $"hits={warmHits}, raw={warmRes.GetRawText()}"
            let mutable allHit = true
            for p in (tryGetProperty warmRes "projects").Value.EnumerateArray() do
                if tryGetString p "cacheStatus" <> Some "hit" then allHit <- false
            assertTrue "clef/rebuildDag(clearCache=false): all projects report cacheStatus = hit" allHit $"raw={warmRes.GetRawText()}"

            // clef/rebuildDag { clearCache: true } -> deletes .fphgidx, re-checks as miss, regenerates .fphgidx!
            sendRequest stdin 7L "clef/rebuildDag" (fun w ->
                w.WriteStartObject()
                w.WriteBoolean("clearCache", true)
                w.WriteEndObject())
            use coldResp = readResponseById stdout 7L
            let coldRes = (tryGetProperty coldResp.RootElement "result").Value
            let coldMisses = defaultArg (tryGetInt coldRes "cacheMisses") 0
            assertTrue "clef/rebuildDag(clearCache=true): cacheMisses increased" (coldMisses > initialMisses) $"before={initialMisses}, after={coldMisses}"
            let mutable allMiss = true
            for p in (tryGetProperty coldRes "projects").Value.EnumerateArray() do
                if tryGetString p "cacheStatus" <> Some "miss" then allMiss <- false
            assertTrue "clef/rebuildDag(clearCache=true): all projects report cacheStatus = miss" allMiss $"raw={coldRes.GetRawText()}"

            // workspace/didChangeWatchedFiles notification handled cleanly
            sendNotification stdin "workspace/didChangeWatchedFiles" (fun w ->
                w.WriteStartObject()
                w.WriteStartArray("changes")
                w.WriteStartObject()
                w.WriteString("uri", helpersUri)
                w.WriteNumber("type", 2)
                w.WriteEndObject()
                w.WriteEndArray()
                w.WriteEndObject())

            // Workspace-wide clef/obligations (uri = null) & clef/hypergraph (uri = null)
            sendRequest stdin 8L "clef/obligations" (fun w ->
                w.WriteStartObject()
                w.WriteNull("uri")
                w.WriteEndObject())
            use wsObResp = readResponseById stdout 8L
            let wsObRes = (tryGetProperty wsObResp.RootElement "result").Value
            assertTrue "clef/obligations(uri=null): aggregates workspace obligations"
                (defaultArg (tryGetInt (tryGetProperty wsObRes "summary").Value "total") 0 >= 1)
                $"raw={wsObRes.GetRawText()}"

            sendRequest stdin 9L "clef/hypergraph" (fun w ->
                w.WriteStartObject()
                w.WriteNull("uri")
                w.WriteEndObject())
            use wsHgResp = readResponseById stdout 9L
            let wsHgRes = (tryGetProperty wsHgResp.RootElement "result").Value
            assertTrue "clef/hypergraph(uri=null): returns project hypergraph nodes"
                ((tryGetProperty wsHgRes "nodes").Value.GetArrayLength() >= 2)
                $"raw={wsHgRes.GetRawText()}"

            // Clean shutdown
            sendRequest stdin 10L "shutdown" (fun w -> w.WriteNullValue())
            use _s = readResponseById stdout 10L
            sendNotification stdin "exit" (fun w -> w.WriteNullValue())
            stdin.Flush()
            stdin.Close()
            let exited = proc.WaitForExit(10000)
            assertTrue "fidproj suite: clef-lsp exited cleanly" exited "timed out"
            if exited then
                assertEqual "fidproj suite: exit code = 0" 0 proc.ExitCode
            stderrTask.Wait(2000) |> ignore
            ignore mathUri
        finally
            if not proc.HasExited then
                try proc.Kill(true) with _ -> ()
    finally
        try
            if Directory.Exists(tempRoot) then Directory.Delete(tempRoot, true)
        with _ -> ()

[<EntryPoint>]
let main argv =
    let exePath, args =
        if argv.Length >= 1 && File.Exists(argv.[0]) then argv.[0], ""
        else resolveServerExecutable ()
    runSingleFileAndFeatureSuite exePath args
    runMultiProjectFidprojDagSuite exePath args
    Console.WriteLine($"=== Clef.LSP E2E Results: {passedCount} passed, {failedCount} failed ===")
    if failedCount = 0 then 0 else 1
