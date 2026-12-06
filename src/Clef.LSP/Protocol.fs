module Clef.LSP.Protocol

open System
open System.Buffers
open System.IO
open System.Text
open System.Text.Encodings.Web
open System.Text.Json

/// Standard JSON-RPC 2.0 and LSP error codes (including EditorRevision ContentModified -32801).
module ErrorCode =
    let [<Literal>] ParseError = -32700
    let [<Literal>] InvalidRequest = -32600
    let [<Literal>] MethodNotFound = -32601
    let [<Literal>] InvalidParams = -32602
    let [<Literal>] InternalError = -32603
    let [<Literal>] ServerNotInitialized = -32002
    let [<Literal>] RequestCancelled = -32800
    let [<Literal>] ContentModified = -32801

/// LSP DiagnosticSeverity values.
module DiagnosticSeverity =
    let [<Literal>] Error = 1
    let [<Literal>] Warning = 2
    let [<Literal>] Information = 3
    let [<Literal>] Hint = 4

/// LSP SymbolKind values.
module SymbolKind =
    let [<Literal>] Module = 2
    let [<Literal>] Namespace = 3
    let [<Literal>] Class = 5
    let [<Literal>] Method = 6
    let [<Literal>] Property = 7
    let [<Literal>] Field = 8
    let [<Literal>] Enum = 10
    let [<Literal>] Interface = 11
    let [<Literal>] Function = 12
    let [<Literal>] Variable = 13
    let [<Literal>] Constant = 14
    let [<Literal>] EnumMember = 22
    let [<Literal>] Struct = 23

/// LSP CompletionItemKind values.
module CompletionItemKind =
    let [<Literal>] Method = 2
    let [<Literal>] Function = 3
    let [<Literal>] Field = 5
    let [<Literal>] Variable = 6
    let [<Literal>] Class = 7
    let [<Literal>] Interface = 8
    let [<Literal>] Module = 9
    let [<Literal>] Keyword = 14
    let [<Literal>] EnumMember = 20
    let [<Literal>] Struct = 22

/// LSP InlayHintKind values.
module InlayHintKind =
    let [<Literal>] Type = 1
    let [<Literal>] Parameter = 2

/// Exact SemanticTokens legend indices matching `initialize` capabilities.
module SemanticTokenType =
    let [<Literal>] Namespace = 0
    let [<Literal>] Type = 1
    let [<Literal>] Struct = 2
    let [<Literal>] Enum = 3
    let [<Literal>] EnumMember = 4
    let [<Literal>] Interface = 5
    let [<Literal>] Module = 6
    let [<Literal>] Function = 7
    let [<Literal>] Parameter = 8
    let [<Literal>] Variable = 9
    let [<Literal>] Property = 10
    let [<Literal>] Keyword = 11
    let [<Literal>] ClefContract = 12
    let [<Literal>] Number = 13
    let [<Literal>] String = 14
    let [<Literal>] Comment = 15
    let [<Literal>] Operator = 16

    let legend : string[] =
        [| "namespace"; "type"; "struct"; "enum"; "enumMember"; "interface"
           "module"; "function"; "parameter"; "variable"; "property"
           "keyword"; "clefContract"; "number"; "string"; "comment"; "operator" |]

/// Exact SemanticTokens modifier bitmasks matching `initialize` capabilities.
module SemanticTokenMod =
    let [<Literal>] None = 0
    let [<Literal>] Declaration = 1      // 1 <<< 0
    let [<Literal>] Readonly = 2         // 1 <<< 1
    let [<Literal>] Mutable = 4          // 1 <<< 2
    let [<Literal>] DefaultLibrary = 8   // 1 <<< 3
    let [<Literal>] Erased = 16          // 1 <<< 4
    let [<Literal>] Dead = 32            // 1 <<< 5

    let legend : string[] =
        [| "declaration"; "readonly"; "mutable"; "defaultLibrary"; "erased"; "dead" |]

/// JSON-RPC 2.0 request identifier (integer, string, or null).
[<Struct>]
type JsonRpcId =
    | IntId of intVal: int64
    | StringId of strVal: string
    | NullId

/// 0-based LSP Position (UTF-16 character offset).
[<Struct>]
type LspPosition =
    { Line: int
      Character: int }

/// 0-based LSP Range.
[<Struct>]
type LspRange =
    { Start: LspPosition
      End: LspPosition }

/// LSP Location (URI + 0-based Range).
[<Struct>]
type LspLocation =
    { Uri: string
      Range: LspRange }

/// Frozen LSP Diagnostic.
type LspDiagnostic =
    { Range: LspRange
      Severity: int
      Code: string
      Source: string
      Message: string }

/// Frozen LSP Hover response.
type LspHover =
    { ContentsMarkdown: string
      Range: LspRange option }

/// Frozen hierarchical LSP DocumentSymbol.
type LspDocumentSymbol =
    { Name: string
      Detail: string
      Kind: int
      Range: LspRange
      SelectionRange: LspRange
      Children: LspDocumentSymbol[] }

/// Frozen LSP CompletionItem.
type LspCompletionItem =
    { Label: string
      Kind: int
      Detail: string
      Documentation: string option }

/// Zero-reflection typed LSP command argument.
[<Struct>]
type LspCommandArg =
    | ArgString of strVal: string
    | ArgInt of intVal: int
    | ArgBool of boolVal: bool

/// Frozen LSP Command.
type LspCommand =
    { Title: string
      Command: string
      Arguments: LspCommandArg[] }

/// Frozen LSP InlayHint.
type LspInlayHint =
    { Position: LspPosition
      Label: string
      Kind: int
      PaddingLeft: bool
      PaddingRight: bool
      Tooltip: string option }

/// Frozen LSP CodeLens.
type LspCodeLens =
    { Range: LspRange
      Command: LspCommand option }

/// Frozen LSP TextEdit.
type LspTextEdit =
    { Range: LspRange
      NewText: string }

/// Frozen LSP CodeAction.
type LspCodeAction =
    { Title: string
      Kind: string
      IsPreferred: bool
      Edit: (string * LspTextEdit[]) option
      Command: LspCommand option }

// ----------------------------------------------------------------------------
// Custom `clef/*` Payload Models (zero-reflection AOT-safe)
// ----------------------------------------------------------------------------

type WorkspaceFileStatus =
    { Uri: string
      Path: string
      Name: string
      ErrorCount: int
      WarningCount: int
      ObligationCount: int
      ViolatedCount: int }

type WorkspaceProjectStatus =
    { Name: string
      FidprojPath: string
      Dir: string
      Files: WorkspaceFileStatus[]
      CacheStatus: string
      CachePath: string
      CacheBytes: int
      NodeCount: int
      CheckMs: float
      Dependencies: string[] }

type WorkspaceStatusPayload =
    { Projects: WorkspaceProjectStatus[]
      CacheHits: int
      CacheMisses: int
      TotalNodes: int
      TotalObligations: int
      TotalViolated: int }

type ObligationsSummary =
    { Total: int
      StaticProved: int
      SolverProved: int
      Pending: int
      Violated: int
      ElidedInMlir: int }

type ObligationItem =
    { Id: int
      Anchor: string
      Uri: string
      Line: int
      Character: int
      EndLine: int
      EndCharacter: int
      SiteNodeId: int
      SiteName: string
      Kind: string
      Status: string
      Logic: string
      LoBound: int64
      HiBound: int64
      HasBounds: bool
      AuxBits: int
      CanonicalKey: string
      Detail: string
      Elided: bool }

type ObligationsPayload =
    { Uri: string option
      Generation: int
      Summary: ObligationsSummary
      Items: ObligationItem[] }

type GutterMarker =
    { Line: int
      Kind: string
      Tooltip: string
      InlineHint: string
      NodeId: int }

type GutterPayload =
    { Uri: string
      Generation: int
      Markers: GutterMarker[] }

type HypergraphStats =
    { SyntaxNodes: int
      EnrichmentNodes: int
      TotalNodes: int
      StructuralEdges: int
      ReferenceEdges: int
      SemanticEdges: int
      TypedNodes: int
      ReachableNodes: int
      Obligations: int
      Discharged: int
      Callables: int
      Regions: int
      Continuations: int }

type HypergraphNode =
    { Id: int
      Name: string
      Kind: string
      Uri: string
      Line: int
      Character: int
      TypeStr: string
      Width: string
      Range: string
      Placement: string
      Escape: string
      Demand: string
      Carrier: string
      Reachable: bool
      Status: string
      Detail: string }

type HypergraphEdge =
    { From: int
      To: int
      Kind: string
      Label: string }

type HypergraphPayload =
    { Uri: string option
      Generation: int
      Stats: HypergraphStats
      Nodes: HypergraphNode[]
      Edges: HypergraphEdge[] }

// ----------------------------------------------------------------------------
// JSON-RPC 2.0 Framing over raw stdio streams (Content-Length header transport)
// ----------------------------------------------------------------------------

let private readHeaderLine (input: Stream) : string option =
    let buf = ResizeArray<byte>(64)
    let mutable doneLine = false
    let mutable eof = false
    while not doneLine do
        let b = input.ReadByte()
        if b < 0 then
            eof <- true
            doneLine <- true
        elif b = int '\n' then
            doneLine <- true
        elif b <> int '\r' then
            buf.Add(byte b)
    if eof && buf.Count = 0 then None
    else Some (Encoding.ASCII.GetString(buf.ToArray()))

let private readExactBytes (input: Stream) (count: int) : byte[] option =
    if count <= 0 then Some Array.empty
    else
        let data = Array.zeroCreate<byte> count
        let mutable offset = 0
        let mutable ok = true
        while offset < count && ok do
            let n = input.Read(data, offset, count - offset)
            if n <= 0 then ok <- false
            else offset <- offset + n
        if ok then Some data else None

/// Read one Content-Length framed JSON-RPC 2.0 message from `input`.
/// Returns `Ok (Some doc)` on a valid message, `Ok None` on clean EOF, or `Error msg` on malformed framing/JSON.
let readMessage (input: Stream) : Result<JsonDocument option, string> =
    let mutable contentLength = -1
    let mutable readingHeaders = true
    let mutable eof = false
    let mutable seenAnyHeader = false
    while readingHeaders do
        match readHeaderLine input with
        | None ->
            eof <- true
            readingHeaders <- false
        | Some "" ->
            if seenAnyHeader then
                readingHeaders <- false
        | Some line ->
            seenAnyHeader <- true
            let colon = line.IndexOf(':')
            if colon > 0 then
                let name = line.Substring(0, colon).Trim()
                if String.Equals(name, "Content-Length", StringComparison.OrdinalIgnoreCase) then
                    let rawVal = line.Substring(colon + 1).Trim()
                    let mutable parsed = 0
                    if Int32.TryParse(rawVal, &parsed) && parsed >= 0 then
                        contentLength <- parsed
    if eof && not seenAnyHeader then
        Ok None
    elif contentLength < 0 then
        if eof then Ok None
        else Error "Missing or invalid Content-Length header."
    else
        match readExactBytes input contentLength with
        | None -> Ok None
        | Some payload ->
            try
                Ok (Some (JsonDocument.Parse(payload)))
            with ex ->
                Error $"Invalid JSON payload: {ex.Message}"

/// Write one Content-Length framed JSON-RPC 2.0 payload to `output` with zero reflection.
let writeFrame (output: Stream) (writeBody: Utf8JsonWriter -> unit) : unit =
    let buffer = ArrayBufferWriter<byte>(512)
    let mutable opts = JsonWriterOptions()
    opts.Encoder <- JavaScriptEncoder.UnsafeRelaxedJsonEscaping
    use writer = new Utf8JsonWriter(buffer, opts)
    writeBody writer
    writer.Flush()
    let bodySpan = buffer.WrittenSpan
    let headerBytes = Encoding.ASCII.GetBytes($"Content-Length: {bodySpan.Length}\r\n\r\n")
    output.Write(headerBytes, 0, headerBytes.Length)
    output.Write(bodySpan)
    output.Flush()

// ----------------------------------------------------------------------------
// JSON Element Parsing Helpers (zero reflection)
// ----------------------------------------------------------------------------

let tryGetProperty (elem: JsonElement) (name: string) : JsonElement option =
    if elem.ValueKind = JsonValueKind.Object then
        let mutable prop = Unchecked.defaultof<JsonElement>
        if elem.TryGetProperty(name, &prop) then Some prop
        else None
    else None

let tryGetString (elem: JsonElement) (name: string) : string option =
    match tryGetProperty elem name with
    | Some p when p.ValueKind = JsonValueKind.String ->
        match p.GetString() with
        | null -> None
        | s -> Some s
    | _ -> None

let tryGetInt (elem: JsonElement) (name: string) : int option =
    match tryGetProperty elem name with
    | Some p when p.ValueKind = JsonValueKind.Number ->
        let mutable v = 0
        if p.TryGetInt32(&v) then Some v else None
    | _ -> None

let tryGetBool (elem: JsonElement) (name: string) : bool option =
    match tryGetProperty elem name with
    | Some p when p.ValueKind = JsonValueKind.True -> Some true
    | Some p when p.ValueKind = JsonValueKind.False -> Some false
    | _ -> None

let parseId (elem: JsonElement) : JsonRpcId option =
    match tryGetProperty elem "id" with
    | None -> None
    | Some idElem ->
        match idElem.ValueKind with
        | JsonValueKind.Number ->
            let mutable v = 0L
            if idElem.TryGetInt64(&v) then Some (IntId v) else Some NullId
        | JsonValueKind.String ->
            match idElem.GetString() with
            | null -> Some NullId
            | s -> Some (StringId s)
        | JsonValueKind.Null -> Some NullId
        | _ -> Some NullId

let tryParsePosition (elem: JsonElement) : LspPosition option =
    match tryGetInt elem "line", tryGetInt elem "character" with
    | Some l, Some c -> Some { Line = max 0 l; Character = max 0 c }
    | _ -> None

let tryParseRange (elem: JsonElement) : LspRange option =
    match tryGetProperty elem "start", tryGetProperty elem "end" with
    | Some s, Some e ->
        match tryParsePosition s, tryParsePosition e with
        | Some sp, Some ep -> Some { Start = sp; End = ep }
        | _ -> None
    | _ -> None

let tryParseTextDocumentPosition (paramsElem: JsonElement) : (string * LspPosition * int option) option =
    match tryGetProperty paramsElem "textDocument", tryGetProperty paramsElem "position" with
    | Some td, Some posElem ->
        match tryGetString td "uri", tryParsePosition posElem with
        | Some uri, Some pos ->
            let genOpt = tryGetInt paramsElem "checkGeneration"
            Some (uri, pos, genOpt)
        | _ -> None
    | _ -> None

let tryParseTextDocumentRange (paramsElem: JsonElement) : (string * LspRange * int option) option =
    match tryGetProperty paramsElem "textDocument", tryGetProperty paramsElem "range" with
    | Some td, Some rngElem ->
        match tryGetString td "uri", tryParseRange rngElem with
        | Some uri, Some rng ->
            let genOpt = tryGetInt paramsElem "checkGeneration"
            Some (uri, rng, genOpt)
        | _ -> None
    | _ -> None

let tryParseInitializeRootUri (paramsElem: JsonElement) : string option =
    match tryGetString paramsElem "rootUri" with
    | Some u when u.Length > 0 -> Some u
    | _ ->
        match tryGetProperty paramsElem "workspaceFolders" with
        | Some wf when wf.ValueKind = JsonValueKind.Array ->
            let mutable firstUri : string option = None
            for f in wf.EnumerateArray() do
                if firstUri.IsNone then
                    match tryGetString f "uri" with
                    | Some u when u.Length > 0 -> firstUri <- Some u
                    | _ -> ()
            firstUri
        | _ ->
            match tryGetString paramsElem "rootPath" with
            | Some p when p.Length > 0 -> Some p
            | _ -> None

// ----------------------------------------------------------------------------
// JSON-RPC 2.0 & LSP Writers (Utf8JsonWriter, AOT-safe)
// ----------------------------------------------------------------------------

let private writeIdProperty (w: Utf8JsonWriter) (id: JsonRpcId) =
    match id with
    | IntId n -> w.WriteNumber("id", n)
    | StringId s -> w.WriteString("id", s)
    | NullId -> w.WriteNull("id")

let writeResponse (output: Stream) (id: JsonRpcId) (writeResult: Utf8JsonWriter -> unit) : unit =
    writeFrame output (fun w ->
        w.WriteStartObject()
        w.WriteString("jsonrpc", "2.0")
        writeIdProperty w id
        w.WritePropertyName("result")
        writeResult w
        w.WriteEndObject())

let writeNullResponse (output: Stream) (id: JsonRpcId) : unit =
    writeResponse output id (fun w -> w.WriteNullValue())

let writeErrorResponse (output: Stream) (id: JsonRpcId) (code: int) (message: string) : unit =
    writeFrame output (fun w ->
        w.WriteStartObject()
        w.WriteString("jsonrpc", "2.0")
        writeIdProperty w id
        w.WriteStartObject("error")
        w.WriteNumber("code", code)
        w.WriteString("message", message)
        w.WriteEndObject()
        w.WriteEndObject())

let writeNotification (output: Stream) (methodName: string) (writeParams: Utf8JsonWriter -> unit) : unit =
    writeFrame output (fun w ->
        w.WriteStartObject()
        w.WriteString("jsonrpc", "2.0")
        w.WriteString("method", methodName)
        w.WritePropertyName("params")
        writeParams w
        w.WriteEndObject())

let writePosition (w: Utf8JsonWriter) (pos: LspPosition) =
    w.WriteStartObject()
    w.WriteNumber("line", pos.Line)
    w.WriteNumber("character", pos.Character)
    w.WriteEndObject()

let writeRange (w: Utf8JsonWriter) (range: LspRange) =
    w.WriteStartObject()
    w.WritePropertyName("start")
    writePosition w range.Start
    w.WritePropertyName("end")
    writePosition w range.End
    w.WriteEndObject()

let writeLocation (w: Utf8JsonWriter) (loc: LspLocation) =
    w.WriteStartObject()
    w.WriteString("uri", loc.Uri)
    w.WritePropertyName("range")
    writeRange w loc.Range
    w.WriteEndObject()

let writeCommand (w: Utf8JsonWriter) (cmd: LspCommand) =
    w.WriteStartObject()
    w.WriteString("title", cmd.Title)
    w.WriteString("command", cmd.Command)
    if cmd.Arguments.Length > 0 then
        w.WriteStartArray("arguments")
        for arg in cmd.Arguments do
            match arg with
            | ArgString s -> w.WriteStringValue(s)
            | ArgInt i -> w.WriteNumberValue(i)
            | ArgBool b -> w.WriteBooleanValue(b)
        w.WriteEndArray()
    w.WriteEndObject()

let writeInitializeResult (w: Utf8JsonWriter) =
    w.WriteStartObject()
    w.WriteStartObject("capabilities")
    w.WriteStartObject("textDocumentSync")
    w.WriteBoolean("openClose", true)
    w.WriteNumber("change", 1) // TextDocumentSyncKind.Full
    w.WriteStartObject("save")
    w.WriteBoolean("includeText", true)
    w.WriteEndObject()
    w.WriteEndObject()
    w.WriteBoolean("hoverProvider", true)
    w.WriteBoolean("definitionProvider", true)
    w.WriteBoolean("documentSymbolProvider", true)
    w.WriteStartObject("completionProvider")
    w.WriteBoolean("resolveProvider", false)
    w.WriteStartArray("triggerCharacters")
    w.WriteStringValue(".")
    w.WriteEndArray()
    w.WriteEndObject()
    w.WriteStartObject("semanticTokensProvider")
    w.WriteStartObject("legend")
    w.WriteStartArray("tokenTypes")
    for tt in SemanticTokenType.legend do w.WriteStringValue(tt)
    w.WriteEndArray()
    w.WriteStartArray("tokenModifiers")
    for tm in SemanticTokenMod.legend do w.WriteStringValue(tm)
    w.WriteEndArray()
    w.WriteEndObject()
    w.WriteBoolean("full", true)
    w.WriteEndObject()
    w.WriteBoolean("codeActionProvider", true)
    w.WriteBoolean("inlayHintProvider", true)
    w.WriteStartObject("codeLensProvider")
    w.WriteBoolean("resolveProvider", false)
    w.WriteEndObject()
    w.WriteEndObject()
    w.WriteStartObject("serverInfo")
    w.WriteString("name", "clef-lsp")
    w.WriteString("version", "0.2.0")
    w.WriteEndObject()
    w.WriteEndObject()

let writePublishDiagnosticsParams (w: Utf8JsonWriter) (uri: string) (versionOpt: int option) (diags: LspDiagnostic[]) =
    w.WriteStartObject()
    w.WriteString("uri", uri)
    match versionOpt with
    | Some v -> w.WriteNumber("version", v)
    | None -> ()
    w.WriteStartArray("diagnostics")
    for d in diags do
        w.WriteStartObject()
        w.WritePropertyName("range")
        writeRange w d.Range
        w.WriteNumber("severity", d.Severity)
        w.WriteString("code", d.Code)
        w.WriteString("source", d.Source)
        w.WriteString("message", d.Message)
        w.WriteEndObject()
    w.WriteEndArray()
    w.WriteEndObject()

let writeHover (w: Utf8JsonWriter) (hover: LspHover) =
    w.WriteStartObject()
    w.WriteStartObject("contents")
    w.WriteString("kind", "markdown")
    w.WriteString("value", hover.ContentsMarkdown)
    w.WriteEndObject()
    match hover.Range with
    | Some r ->
        w.WritePropertyName("range")
        writeRange w r
    | None -> ()
    w.WriteEndObject()

let rec private writeDocumentSymbol (w: Utf8JsonWriter) (sym: LspDocumentSymbol) =
    w.WriteStartObject()
    w.WriteString("name", sym.Name)
    if sym.Detail.Length > 0 then
        w.WriteString("detail", sym.Detail)
    w.WriteNumber("kind", sym.Kind)
    w.WritePropertyName("range")
    writeRange w sym.Range
    w.WritePropertyName("selectionRange")
    writeRange w sym.SelectionRange
    if sym.Children.Length > 0 then
        w.WriteStartArray("children")
        for c in sym.Children do
            writeDocumentSymbol w c
        w.WriteEndArray()
    w.WriteEndObject()

let writeDocumentSymbols (w: Utf8JsonWriter) (symbols: LspDocumentSymbol[]) =
    w.WriteStartArray()
    for s in symbols do
        writeDocumentSymbol w s
    w.WriteEndArray()

let writeCompletionList (w: Utf8JsonWriter) (items: LspCompletionItem[]) =
    w.WriteStartObject()
    w.WriteBoolean("isIncomplete", false)
    w.WriteStartArray("items")
    for item in items do
        w.WriteStartObject()
        w.WriteString("label", item.Label)
        w.WriteNumber("kind", item.Kind)
        if item.Detail.Length > 0 then
            w.WriteString("detail", item.Detail)
        match item.Documentation with
        | Some doc when doc.Length > 0 ->
            w.WriteStartObject("documentation")
            w.WriteString("kind", "markdown")
            w.WriteString("value", doc)
            w.WriteEndObject()
        | _ -> ()
        w.WriteEndObject()
    w.WriteEndArray()
    w.WriteEndObject()

let writeSemanticTokens (w: Utf8JsonWriter) (data: int[]) =
    w.WriteStartObject()
    w.WriteStartArray("data")
    for i = 0 to data.Length - 1 do
        w.WriteNumberValue(data.[i])
    w.WriteEndArray()
    w.WriteEndObject()

let writeInlayHints (w: Utf8JsonWriter) (hints: LspInlayHint[]) =
    w.WriteStartArray()
    for h in hints do
        w.WriteStartObject()
        w.WritePropertyName("position")
        writePosition w h.Position
        w.WriteString("label", h.Label)
        w.WriteNumber("kind", h.Kind)
        w.WriteBoolean("paddingLeft", h.PaddingLeft)
        w.WriteBoolean("paddingRight", h.PaddingRight)
        match h.Tooltip with
        | Some tip when tip.Length > 0 ->
            w.WriteStartObject("tooltip")
            w.WriteString("kind", "markdown")
            w.WriteString("value", tip)
            w.WriteEndObject()
        | _ -> ()
        w.WriteEndObject()
    w.WriteEndArray()

let writeCodeLenses (w: Utf8JsonWriter) (lenses: LspCodeLens[]) =
    w.WriteStartArray()
    for lens in lenses do
        w.WriteStartObject()
        w.WritePropertyName("range")
        writeRange w lens.Range
        match lens.Command with
        | Some cmd ->
            w.WritePropertyName("command")
            writeCommand w cmd
        | None -> ()
        w.WriteEndObject()
    w.WriteEndArray()

let writeCodeActions (w: Utf8JsonWriter) (actions: LspCodeAction[]) =
    w.WriteStartArray()
    for act in actions do
        w.WriteStartObject()
        w.WriteString("title", act.Title)
        w.WriteString("kind", act.Kind)
        if act.IsPreferred then
            w.WriteBoolean("isPreferred", true)
        match act.Edit with
        | Some (uri, edits) ->
            w.WriteStartObject("edit")
            w.WriteStartObject("changes")
            w.WriteStartArray(uri)
            for e in edits do
                w.WriteStartObject()
                w.WritePropertyName("range")
                writeRange w e.Range
                w.WriteString("newText", e.NewText)
                w.WriteEndObject()
            w.WriteEndArray()
            w.WriteEndObject()
            w.WriteEndObject()
        | None -> ()
        match act.Command with
        | Some cmd ->
            w.WritePropertyName("command")
            writeCommand w cmd
        | None -> ()
        w.WriteEndObject()
    w.WriteEndArray()

// ----------------------------------------------------------------------------
// Custom `clef/*` JSON Writers (exact contract, zero reflection)
// ----------------------------------------------------------------------------

let writeWorkspaceStatus (w: Utf8JsonWriter) (payload: WorkspaceStatusPayload) =
    w.WriteStartObject()
    w.WriteStartArray("projects")
    for p in payload.Projects do
        w.WriteStartObject()
        w.WriteString("name", p.Name)
        w.WriteString("fidprojPath", p.FidprojPath)
        w.WriteString("dir", p.Dir)
        w.WriteStartArray("files")
        for f in p.Files do
            w.WriteStartObject()
            w.WriteString("uri", f.Uri)
            w.WriteString("path", f.Path)
            w.WriteString("name", f.Name)
            w.WriteNumber("errorCount", f.ErrorCount)
            w.WriteNumber("warningCount", f.WarningCount)
            w.WriteNumber("obligationCount", f.ObligationCount)
            w.WriteNumber("violatedCount", f.ViolatedCount)
            w.WriteEndObject()
        w.WriteEndArray()
        w.WriteString("cacheStatus", p.CacheStatus)
        w.WriteString("cachePath", p.CachePath)
        w.WriteNumber("cacheBytes", p.CacheBytes)
        w.WriteNumber("nodeCount", p.NodeCount)
        w.WriteNumber("checkMs", Math.Round(p.CheckMs, 2))
        w.WriteStartArray("dependencies")
        for dep in p.Dependencies do
            w.WriteStringValue(dep)
        w.WriteEndArray()
        w.WriteEndObject()
    w.WriteEndArray()
    w.WriteNumber("cacheHits", payload.CacheHits)
    w.WriteNumber("cacheMisses", payload.CacheMisses)
    w.WriteNumber("totalNodes", payload.TotalNodes)
    w.WriteNumber("totalObligations", payload.TotalObligations)
    w.WriteNumber("totalViolated", payload.TotalViolated)
    w.WriteEndObject()

let writeObligations (w: Utf8JsonWriter) (payload: ObligationsPayload) =
    w.WriteStartObject()
    match payload.Uri with
    | Some u -> w.WriteString("uri", u)
    | None -> w.WriteNull("uri")
    w.WriteNumber("generation", payload.Generation)
    w.WriteStartObject("summary")
    w.WriteNumber("total", payload.Summary.Total)
    w.WriteNumber("staticProved", payload.Summary.StaticProved)
    w.WriteNumber("solverProved", payload.Summary.SolverProved)
    w.WriteNumber("pending", payload.Summary.Pending)
    w.WriteNumber("violated", payload.Summary.Violated)
    w.WriteNumber("elidedInMlir", payload.Summary.ElidedInMlir)
    w.WriteEndObject()
    w.WriteStartArray("items")
    for it in payload.Items do
        w.WriteStartObject()
        w.WriteNumber("id", it.Id)
        w.WriteString("anchor", it.Anchor)
        w.WriteString("uri", it.Uri)
        w.WriteNumber("line", it.Line)
        w.WriteNumber("character", it.Character)
        w.WriteNumber("endLine", it.EndLine)
        w.WriteNumber("endCharacter", it.EndCharacter)
        w.WriteNumber("siteNodeId", it.SiteNodeId)
        w.WriteString("siteName", it.SiteName)
        w.WriteString("kind", it.Kind)
        w.WriteString("status", it.Status)
        w.WriteString("logic", it.Logic)
        w.WriteNumber("loBound", it.LoBound)
        w.WriteNumber("hiBound", it.HiBound)
        w.WriteBoolean("hasBounds", it.HasBounds)
        w.WriteNumber("auxBits", it.AuxBits)
        w.WriteString("canonicalKey", it.CanonicalKey)
        w.WriteString("detail", it.Detail)
        w.WriteBoolean("elided", it.Elided)
        w.WriteEndObject()
    w.WriteEndArray()
    w.WriteEndObject()

let writeGutter (w: Utf8JsonWriter) (payload: GutterPayload) =
    w.WriteStartObject()
    w.WriteString("uri", payload.Uri)
    w.WriteNumber("generation", payload.Generation)
    w.WriteStartArray("markers")
    for m in payload.Markers do
        w.WriteStartObject()
        w.WriteNumber("line", m.Line)
        w.WriteString("kind", m.Kind)
        w.WriteString("tooltip", m.Tooltip)
        w.WriteString("inlineHint", m.InlineHint)
        w.WriteNumber("nodeId", m.NodeId)
        w.WriteEndObject()
    w.WriteEndArray()
    w.WriteEndObject()

let writeHypergraph (w: Utf8JsonWriter) (payload: HypergraphPayload) =
    w.WriteStartObject()
    match payload.Uri with
    | Some u -> w.WriteString("uri", u)
    | None -> w.WriteNull("uri")
    w.WriteNumber("generation", payload.Generation)
    w.WriteStartObject("stats")
    w.WriteNumber("syntaxNodes", payload.Stats.SyntaxNodes)
    w.WriteNumber("enrichmentNodes", payload.Stats.EnrichmentNodes)
    w.WriteNumber("totalNodes", payload.Stats.TotalNodes)
    w.WriteNumber("structuralEdges", payload.Stats.StructuralEdges)
    w.WriteNumber("referenceEdges", payload.Stats.ReferenceEdges)
    w.WriteNumber("semanticEdges", payload.Stats.SemanticEdges)
    w.WriteNumber("typedNodes", payload.Stats.TypedNodes)
    w.WriteNumber("reachableNodes", payload.Stats.ReachableNodes)
    w.WriteNumber("obligations", payload.Stats.Obligations)
    w.WriteNumber("discharged", payload.Stats.Discharged)
    w.WriteNumber("callables", payload.Stats.Callables)
    w.WriteNumber("regions", payload.Stats.Regions)
    w.WriteNumber("continuations", payload.Stats.Continuations)
    w.WriteEndObject()
    w.WriteStartArray("nodes")
    for n in payload.Nodes do
        w.WriteStartObject()
        w.WriteNumber("id", n.Id)
        w.WriteString("name", n.Name)
        w.WriteString("kind", n.Kind)
        w.WriteString("uri", n.Uri)
        w.WriteNumber("line", n.Line)
        w.WriteNumber("character", n.Character)
        w.WriteString("typeStr", n.TypeStr)
        w.WriteString("width", n.Width)
        w.WriteString("range", n.Range)
        w.WriteString("placement", n.Placement)
        w.WriteString("escape", n.Escape)
        w.WriteString("demand", n.Demand)
        w.WriteString("carrier", n.Carrier)
        w.WriteBoolean("reachable", n.Reachable)
        w.WriteString("status", n.Status)
        w.WriteString("detail", n.Detail)
        w.WriteEndObject()
    w.WriteEndArray()
    w.WriteStartArray("edges")
    for e in payload.Edges do
        w.WriteStartObject()
        w.WriteNumber("from", e.From)
        w.WriteNumber("to", e.To)
        w.WriteString("kind", e.Kind)
        w.WriteString("label", e.Label)
        w.WriteEndObject()
    w.WriteEndArray()
    w.WriteEndObject()
