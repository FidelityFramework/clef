module Clef.LSP.Protocol

open System
open System.Buffers
open System.IO
open System.Text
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
    use writer = new Utf8JsonWriter(buffer)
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

let tryParseTextDocumentPosition (paramsElem: JsonElement) : (string * LspPosition * int option) option =
    match tryGetProperty paramsElem "textDocument", tryGetProperty paramsElem "position" with
    | Some td, Some posElem ->
        match tryGetString td "uri", tryParsePosition posElem with
        | Some uri, Some pos ->
            let genOpt = tryGetInt paramsElem "checkGeneration"
            Some (uri, pos, genOpt)
        | _ -> None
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

let writeInitializeResult (w: Utf8JsonWriter) =
    w.WriteStartObject()
    w.WriteStartObject("capabilities")
    w.WriteStartObject("textDocumentSync")
    w.WriteBoolean("openClose", true)
    w.WriteNumber("change", 1) // TextDocumentSyncKind.Full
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
    w.WriteEndObject()
    w.WriteStartObject("serverInfo")
    w.WriteString("name", "clef-lsp")
    w.WriteString("version", "0.1.0")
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
