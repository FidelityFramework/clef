module Clef.LSP.Program

open System
open System.IO
open System.Text.Json
open Clef.LSP.Protocol
open Clef.LSP.Workspace

let private emitWorkspaceUpdated (output: Stream) (workspace: LspWorkspace) =
    let status = workspace.WorkspaceStatus()
    writeNotification output "clef/workspaceUpdated" (fun w -> writeWorkspaceStatus w status)

let private handleInitialize (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsOpt: JsonElement option) =
    match paramsOpt |> Option.bind tryParseInitializeRootUri with
    | Some rootUri -> workspace.InitializeRoot(rootUri)
    | None -> ()
    writeResponse output id writeInitializeResult

let private handleDidOpen (output: Stream) (workspace: LspWorkspace) (paramsElem: JsonElement) =
    match tryGetProperty paramsElem "textDocument" with
    | Some td ->
        match tryGetString td "uri", tryGetString td "text" with
        | Some uri, Some text ->
            let version = defaultArg (tryGetInt td "version") 1
            let snap = workspace.DidOpen(uri, version, text)
            writeNotification output "textDocument/publishDiagnostics" (fun w ->
                writePublishDiagnosticsParams w snap.Uri (Some snap.DocVersion) snap.Diagnostics)
            emitWorkspaceUpdated output workspace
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
                emitWorkspaceUpdated output workspace
            | None -> ()
        | None -> ()
    | _ -> ()

let private handleDidSave (output: Stream) (workspace: LspWorkspace) (paramsElem: JsonElement) =
    match tryGetProperty paramsElem "textDocument" with
    | Some td ->
        match tryGetString td "uri" with
        | Some uri ->
            let textOpt = tryGetString paramsElem "text"
            match workspace.DidSave(uri, textOpt) with
            | Some snap ->
                writeNotification output "textDocument/publishDiagnostics" (fun w ->
                    writePublishDiagnosticsParams w snap.Uri (Some snap.DocVersion) snap.Diagnostics)
            | None -> ()
            emitWorkspaceUpdated output workspace
        | None -> ()
    | None -> ()

let private handleDidClose (output: Stream) (workspace: LspWorkspace) (paramsElem: JsonElement) =
    match tryGetProperty paramsElem "textDocument" with
    | Some td ->
        match tryGetString td "uri" with
        | Some uri ->
            workspace.DidClose(uri)
            writeNotification output "textDocument/publishDiagnostics" (fun w ->
                writePublishDiagnosticsParams w uri None Array.empty)
            emitWorkspaceUpdated output workspace
        | None -> ()
    | None -> ()

let private handleDidChangeWatchedFiles (output: Stream) (workspace: LspWorkspace) (paramsElem: JsonElement) =
    match tryGetProperty paramsElem "changes" with
    | Some changes when changes.ValueKind = JsonValueKind.Array ->
        let uris = ResizeArray<string>()
        for c in changes.EnumerateArray() do
            match tryGetString c "uri" with
            | Some u when u.Length > 0 -> uris.Add(u)
            | _ -> ()
        if uris.Count > 0 then
            let refreshed = workspace.DidChangeWatchedFiles(uris.ToArray())
            for snap in refreshed do
                writeNotification output "textDocument/publishDiagnostics" (fun w ->
                    writePublishDiagnosticsParams w snap.Uri (Some snap.DocVersion) snap.Diagnostics)
            emitWorkspaceUpdated output workspace
    | _ -> ()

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

let private handleSemanticTokensFull (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsElem: JsonElement) =
    match tryGetProperty paramsElem "textDocument" with
    | Some td ->
        match tryGetString td "uri" with
        | Some uri ->
            let genOpt = tryGetInt paramsElem "checkGeneration"
            match workspace.SemanticTokensFull(uri, genOpt) with
            | QOk data ->
                writeResponse output id (fun w -> writeSemanticTokens w data)
            | QNotReady ->
                writeResponse output id (fun w -> writeSemanticTokens w Array.empty)
            | QContentModified ->
                writeErrorResponse output id ErrorCode.ContentModified "Document checkGeneration superseded."
        | None ->
            writeErrorResponse output id ErrorCode.InvalidParams "Missing textDocument.uri."
    | None ->
        writeErrorResponse output id ErrorCode.InvalidParams "Invalid textDocument/semanticTokens/full parameters."

let private handleInlayHint (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsElem: JsonElement) =
    match tryParseTextDocumentRange paramsElem with
    | None ->
        writeErrorResponse output id ErrorCode.InvalidParams "Invalid textDocument/inlayHint parameters."
    | Some (uri, rng, genOpt) ->
        match workspace.InlayHints(uri, rng, genOpt) with
        | QOk hints ->
            writeResponse output id (fun w -> writeInlayHints w hints)
        | QNotReady ->
            writeResponse output id (fun w -> writeInlayHints w Array.empty)
        | QContentModified ->
            writeErrorResponse output id ErrorCode.ContentModified "Document checkGeneration superseded."

let private handleCodeLens (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsElem: JsonElement) =
    match tryGetProperty paramsElem "textDocument" with
    | Some td ->
        match tryGetString td "uri" with
        | Some uri ->
            let genOpt = tryGetInt paramsElem "checkGeneration"
            match workspace.CodeLenses(uri, genOpt) with
            | QOk lenses ->
                writeResponse output id (fun w -> writeCodeLenses w lenses)
            | QNotReady ->
                writeResponse output id (fun w -> writeCodeLenses w Array.empty)
            | QContentModified ->
                writeErrorResponse output id ErrorCode.ContentModified "Document checkGeneration superseded."
        | None ->
            writeErrorResponse output id ErrorCode.InvalidParams "Missing textDocument.uri."
    | None ->
        writeErrorResponse output id ErrorCode.InvalidParams "Invalid textDocument/codeLens parameters."

let private handleCodeAction (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsElem: JsonElement) =
    match tryParseTextDocumentRange paramsElem with
    | None ->
        writeErrorResponse output id ErrorCode.InvalidParams "Invalid textDocument/codeAction parameters."
    | Some (uri, rng, genOpt) ->
        match workspace.CodeActions(uri, rng, genOpt) with
        | QOk actions ->
            writeResponse output id (fun w -> writeCodeActions w actions)
        | QNotReady ->
            writeResponse output id (fun w -> writeCodeActions w Array.empty)
        | QContentModified ->
            writeErrorResponse output id ErrorCode.ContentModified "Document checkGeneration superseded."

let private handleWorkspaceStatus (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) =
    let status = workspace.WorkspaceStatus()
    writeResponse output id (fun w -> writeWorkspaceStatus w status)

let private handleRebuildDag (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsOpt: JsonElement option) =
    let clearCache =
        paramsOpt
        |> Option.bind (fun p -> tryGetBool p "clearCache")
        |> Option.defaultValue false
    let status = workspace.RebuildDag(clearCache)
    writeResponse output id (fun w -> writeWorkspaceStatus w status)
    writeNotification output "clef/workspaceUpdated" (fun w -> writeWorkspaceStatus w status)

let private handleObligations (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsOpt: JsonElement option) =
    let uriOpt = paramsOpt |> Option.bind (fun p -> tryGetString p "uri")
    let genOpt = paramsOpt |> Option.bind (fun p -> tryGetInt p "checkGeneration")
    match workspace.Obligations(uriOpt, genOpt) with
    | QOk payload ->
        writeResponse output id (fun w -> writeObligations w payload)
    | QNotReady ->
        let empty =
            { Uri = uriOpt
              Generation = 0
              Summary = { Total = 0; StaticProved = 0; SolverProved = 0; Pending = 0; Violated = 0; ElidedInMlir = 0 }
              Items = Array.empty }
        writeResponse output id (fun w -> writeObligations w empty)
    | QContentModified ->
        writeErrorResponse output id ErrorCode.ContentModified "Document checkGeneration superseded."

let private handleGutter (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsOpt: JsonElement option) =
    match paramsOpt |> Option.bind (fun p -> tryGetString p "uri") with
    | None ->
        writeErrorResponse output id ErrorCode.InvalidParams "Missing uri parameter for clef/gutter."
    | Some uri ->
        let genOpt = paramsOpt |> Option.bind (fun p -> tryGetInt p "checkGeneration")
        match workspace.Gutter(uri, genOpt) with
        | QOk payload ->
            writeResponse output id (fun w -> writeGutter w payload)
        | QNotReady ->
            writeResponse output id (fun w -> writeGutter w { Uri = uri; Generation = 0; Markers = Array.empty })
        | QContentModified ->
            writeErrorResponse output id ErrorCode.ContentModified "Document checkGeneration superseded."

let private handleHypergraph (output: Stream) (workspace: LspWorkspace) (id: JsonRpcId) (paramsOpt: JsonElement option) =
    let uriOpt = paramsOpt |> Option.bind (fun p -> tryGetString p "uri")
    let genOpt = paramsOpt |> Option.bind (fun p -> tryGetInt p "checkGeneration")
    match workspace.Hypergraph(uriOpt, genOpt) with
    | QOk payload ->
        writeResponse output id (fun w -> writeHypergraph w payload)
    | QNotReady ->
        let emptyStats =
            { SyntaxNodes = 0; EnrichmentNodes = 0; TotalNodes = 0
              StructuralEdges = 0; ReferenceEdges = 0; SemanticEdges = 0
              TypedNodes = 0; ReachableNodes = 0; Obligations = 0
              Discharged = 0; Callables = 0; Regions = 0; Continuations = 0 }
        writeResponse output id (fun w -> writeHypergraph w { Uri = uriOpt; Generation = 0; Stats = emptyStats; Nodes = Array.empty; Edges = Array.empty })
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
                    | Some id -> handleInitialize output workspace id paramsOpt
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
                | "textDocument/didSave" ->
                    match paramsOpt with
                    | Some p -> handleDidSave output workspace p
                    | None -> ()
                | "textDocument/didClose" ->
                    match paramsOpt with
                    | Some p -> handleDidClose output workspace p
                    | None -> ()
                | "workspace/didChangeWatchedFiles" ->
                    match paramsOpt with
                    | Some p -> handleDidChangeWatchedFiles output workspace p
                    | None -> ()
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
                | "textDocument/semanticTokens/full" ->
                    match idOpt, paramsOpt with
                    | Some id, Some p -> handleSemanticTokensFull output workspace id p
                    | Some id, None -> writeErrorResponse output id ErrorCode.InvalidParams "Missing params."
                    | None, _ -> ()
                | "textDocument/inlayHint" ->
                    match idOpt, paramsOpt with
                    | Some id, Some p -> handleInlayHint output workspace id p
                    | Some id, None -> writeErrorResponse output id ErrorCode.InvalidParams "Missing params."
                    | None, _ -> ()
                | "textDocument/codeLens" ->
                    match idOpt, paramsOpt with
                    | Some id, Some p -> handleCodeLens output workspace id p
                    | Some id, None -> writeErrorResponse output id ErrorCode.InvalidParams "Missing params."
                    | None, _ -> ()
                | "textDocument/codeAction" ->
                    match idOpt, paramsOpt with
                    | Some id, Some p -> handleCodeAction output workspace id p
                    | Some id, None -> writeErrorResponse output id ErrorCode.InvalidParams "Missing params."
                    | None, _ -> ()
                | "clef/workspaceStatus" ->
                    match idOpt with
                    | Some id -> handleWorkspaceStatus output workspace id
                    | None -> ()
                | "clef/rebuildDag" ->
                    match idOpt with
                    | Some id -> handleRebuildDag output workspace id paramsOpt
                    | None -> ()
                | "clef/obligations" ->
                    match idOpt with
                    | Some id -> handleObligations output workspace id paramsOpt
                    | None -> ()
                | "clef/gutter" ->
                    match idOpt with
                    | Some id -> handleGutter output workspace id paramsOpt
                    | None -> ()
                | "clef/hypergraph" ->
                    match idOpt with
                    | Some id -> handleHypergraph output workspace id paramsOpt
                    | None -> ()
                | _ ->
                    match idOpt with
                    | Some id ->
                        writeErrorResponse output id ErrorCode.MethodNotFound $"Method not found: {methodName}"
                    | None -> ()

    exitCode
