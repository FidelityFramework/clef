module Clef.LSP.Program

open System
open System.IO
open System.Text.Json
open Clef.LSP.Protocol
open Clef.LSP.Workspace

let private handleDidOpen (output: Stream) (workspace: LspWorkspace) (paramsElem: JsonElement) =
    match tryGetProperty paramsElem "textDocument" with
    | Some td ->
        match tryGetString td "uri", tryGetString td "text" with
        | Some uri, Some text ->
            let version = defaultArg (tryGetInt td "version") 1
            let snap = workspace.DidOpen(uri, version, text)
            writeNotification output "textDocument/publishDiagnostics" (fun w ->
                writePublishDiagnosticsParams w snap.Uri (Some snap.DocVersion) snap.Diagnostics)
        | _ -> ()
    | None -> ()

let private handleDidChange (output: Stream) (workspace: LspWorkspace) (paramsElem: JsonElement) =
    match tryGetProperty paramsElem "textDocument", tryGetProperty paramsElem "contentChanges" with
    | Some td, Some changes when changes.ValueKind = JsonValueKind.Array ->
        match tryGetString td "uri" with
        | Some uri ->
            let version = defaultArg (tryGetInt td "version") 1
            let mutable latestText : string option = None
            for change in changes.EnumerateArray() do
                match tryGetString change "text" with
                | Some t -> latestText <- Some t
                | None -> ()
            match latestText with
            | Some text ->
                let snap = workspace.DidChange(uri, version, text)
                writeNotification output "textDocument/publishDiagnostics" (fun w ->
                    writePublishDiagnosticsParams w snap.Uri (Some snap.DocVersion) snap.Diagnostics)
            | None -> ()
        | None -> ()
    | _ -> ()

let private handleDidClose (output: Stream) (workspace: LspWorkspace) (paramsElem: JsonElement) =
    match tryGetProperty paramsElem "textDocument" with
    | Some td ->
        match tryGetString td "uri" with
        | Some uri ->
            workspace.DidClose(uri)
            writeNotification output "textDocument/publishDiagnostics" (fun w ->
                writePublishDiagnosticsParams w uri None Array.empty)
        | None -> ()
    | None -> ()

let private handleHover (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsElem: JsonElement) =
    match tryParseTextDocumentPosition paramsElem with
    | None ->
        writeErrorResponse output id ErrorCode.InvalidParams "Invalid textDocument/hover parameters."
    | Some (uri, pos, genOpt) ->
        match workspace.Hover(uri, pos, genOpt) with
        | QOk (Some hover) ->
            writeResponse output id (fun w -> writeHover w hover)
        | QOk None | QNotReady ->
            writeNullResponse output id
        | QContentModified ->
            writeErrorResponse output id ErrorCode.ContentModified "Document checkGeneration superseded."

let private handleDefinition (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsElem: JsonElement) =
    match tryParseTextDocumentPosition paramsElem with
    | None ->
        writeErrorResponse output id ErrorCode.InvalidParams "Invalid textDocument/definition parameters."
    | Some (uri, pos, genOpt) ->
        match workspace.Definition(uri, pos, genOpt) with
        | QOk (Some loc) ->
            writeResponse output id (fun w -> writeLocation w loc)
        | QOk None | QNotReady ->
            writeNullResponse output id
        | QContentModified ->
            writeErrorResponse output id ErrorCode.ContentModified "Document checkGeneration superseded."

let private handleDocumentSymbol (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsElem: JsonElement) =
    match tryGetProperty paramsElem "textDocument" with
    | Some td ->
        match tryGetString td "uri" with
        | Some uri ->
            let genOpt = tryGetInt paramsElem "checkGeneration"
            match workspace.DocumentSymbols(uri, genOpt) with
            | QOk symbols ->
                writeResponse output id (fun w -> writeDocumentSymbols w symbols)
            | QNotReady ->
                writeResponse output id (fun w -> writeDocumentSymbols w Array.empty)
            | QContentModified ->
                writeErrorResponse output id ErrorCode.ContentModified "Document checkGeneration superseded."
        | None ->
            writeErrorResponse output id ErrorCode.InvalidParams "Missing textDocument.uri."
    | None ->
        writeErrorResponse output id ErrorCode.InvalidParams "Invalid textDocument/documentSymbol parameters."

let private handleCompletion (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsElem: JsonElement) =
    match tryParseTextDocumentPosition paramsElem with
    | None ->
        writeErrorResponse output id ErrorCode.InvalidParams "Invalid textDocument/completion parameters."
    | Some (uri, pos, genOpt) ->
        match workspace.Completion(uri, pos, genOpt) with
        | QOk items ->
            writeResponse output id (fun w -> writeCompletionList w items)
        | QNotReady ->
            writeResponse output id (fun w -> writeCompletionList w Array.empty)
        | QContentModified ->
            writeErrorResponse output id ErrorCode.ContentModified "Document checkGeneration superseded."

[<EntryPoint>]
let main _argv =
    use input = Console.OpenStandardInput()
    use output = Console.OpenStandardOutput()
    let workspace = LspWorkspace()
    let mutable shutdownRequested = false
    let mutable exitCode = 0
    let mutable running = true

    while running do
        match readMessage input with
        | Ok None ->
            running <- false
            exitCode <- if shutdownRequested then 0 else 0
        | Error errMsg ->
            Console.Error.WriteLine($"[clef-lsp] Framing/JSON error: {errMsg}")
            running <- false
            exitCode <- 1
        | Ok (Some doc) ->
            use _doc = doc
            let root = doc.RootElement
            let idOpt = parseId root
            let methodOpt = tryGetString root "method"
            let paramsOpt = tryGetProperty root "params"

            match methodOpt with
            | None ->
                match idOpt with
                | Some id ->
                    writeErrorResponse output id ErrorCode.InvalidRequest "Missing method."
                | None -> ()
            | Some methodName ->
                match methodName with
                | "initialize" ->
                    match idOpt with
                    | Some id -> writeResponse output id writeInitializeResult
                    | None -> ()
                | "initialized" -> ()
                | "shutdown" ->
                    shutdownRequested <- true
                    match idOpt with
                    | Some id -> writeNullResponse output id
                    | None -> ()
                | "exit" ->
                    exitCode <- if shutdownRequested then 0 else 1
                    running <- false
                | "textDocument/didOpen" ->
                    match paramsOpt with
                    | Some p -> handleDidOpen output workspace p
                    | None -> ()
                | "textDocument/didChange" ->
                    match paramsOpt with
                    | Some p -> handleDidChange output workspace p
                    | None -> ()
                | "textDocument/didClose" ->
                    match paramsOpt with
                    | Some p -> handleDidClose output workspace p
                    | None -> ()
                | "textDocument/didSave"
                | "$/cancelRequest"
                | "$/setTrace" -> ()
                | "textDocument/hover" ->
                    match idOpt, paramsOpt with
                    | Some id, Some p -> handleHover output workspace id p
                    | Some id, None -> writeErrorResponse output id ErrorCode.InvalidParams "Missing params."
                    | None, _ -> ()
                | "textDocument/definition" ->
                    match idOpt, paramsOpt with
                    | Some id, Some p -> handleDefinition output workspace id p
                    | Some id, None -> writeErrorResponse output id ErrorCode.InvalidParams "Missing params."
                    | None, _ -> ()
                | "textDocument/documentSymbol" ->
                    match idOpt, paramsOpt with
                    | Some id, Some p -> handleDocumentSymbol output workspace id p
                    | Some id, None -> writeErrorResponse output id ErrorCode.InvalidParams "Missing params."
                    | None, _ -> ()
                | "textDocument/completion" ->
                    match idOpt, paramsOpt with
                    | Some id, Some p -> handleCompletion output workspace id p
                    | Some id, None -> writeErrorResponse output id ErrorCode.InvalidParams "Missing params."
                    | None, _ -> ()
                | _ ->
                    match idOpt with
                    | Some id ->
                        writeErrorResponse output id ErrorCode.MethodNotFound $"Method not found: {methodName}"
                    | None -> ()

    exitCode
