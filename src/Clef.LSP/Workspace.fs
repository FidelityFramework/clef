module Clef.LSP.Workspace

open System
open System.Collections.Generic
open System.Text
open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds
open ClefArena.ArenaCursor
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.ProjectService
open Clef.LSP.Protocol

// ============================================================================
// 1. EditorRevision State Machine (ClefSpec.Phg.EditorRevision)
//    - Monotonic generation bump and immediate invalidation on every edit.
//    - Superseded checks are rejected and never overwrite a newer snapshot.
//    - Stale-generation queries return QContentModified (LSP -32801).
// ============================================================================

type QueryReply<'A> =
    | QOk of 'A
    | QContentModified
    | QNotReady

type EditorState<'Snap> =
    { Generation: int
      Current: (int * 'Snap) option }

module EditorState =
    let init<'Snap> : EditorState<'Snap> =
        { Generation = 0; Current = None }

    let onEdit (st: EditorState<'Snap>) : EditorState<'Snap> =
        { Generation = st.Generation + 1; Current = None }

    let commitCheck (reqGen: int) (snap: 'Snap) (st: EditorState<'Snap>) : bool * EditorState<'Snap> =
        if reqGen = st.Generation then
            (true, { st with Current = Some (reqGen, snap) })
        else
            (false, st)

    let serveQuery (reqGen: int) (proj: 'Snap -> 'A) (st: EditorState<'Snap>) : QueryReply<'A> =
        if reqGen = st.Generation then
            match st.Current with
            | Some (_, snap) -> QOk (proj snap)
            | None -> QNotReady
        else
            QContentModified

// ============================================================================
// 2. UTF-8 <-> LSP 0-Based UTF-16 Position & Span Helpers
// ============================================================================

let private uriToFilePath (uri: string) : string =
    try
        let u = Uri(uri)
        if u.IsFile then u.LocalPath else uri
    with _ -> uri

/// Convert a UTF-8 byte offset inside `arena` into an exact 0-based LSP UTF-16 position.
let byteOffsetToLspPosition (arena: ParseArena) (rawByteOffset: int) : LspPosition =
    let src = arena.Source
    let byteOffset = max 0 (min rawByteOffset src.Length)
    if arena.LineCount <= 0 then
        { Line = 0; Character = 0 }
    else
        let mutable lo = 0
        let mutable hi = arena.LineCount - 1
        while lo < hi do
            let mid = (lo + hi + 1) >>> 1
            if arena.LineStarts.[mid] <= byteOffset then lo <- mid
            else hi <- mid - 1
        let lineStart = arena.LineStarts.[lo]
        let mutable i = lineStart
        let mutable utf16 = 0
        while i < byteOffset && i < src.Length do
            let b = src.[i]
            if b < 0x80uy then
                utf16 <- utf16 + 1
                i <- i + 1
            elif (b &&& 0xE0uy) = 0xC0uy then
                utf16 <- utf16 + 1
                i <- i + 2
            elif (b &&& 0xF0uy) = 0xE0uy then
                utf16 <- utf16 + 1
                i <- i + 3
            elif (b &&& 0xF8uy) = 0xF0uy then
                utf16 <- utf16 + 2
                i <- i + 4
            else
                utf16 <- utf16 + 1
                i <- i + 1
        { Line = lo; Character = utf16 }

/// Convert a 0-based LSP UTF-16 position into a UTF-8 byte offset inside `arena`.
let lspPositionToByteOffset (arena: ParseArena) (pos: LspPosition) : int =
    let src = arena.Source
    if arena.LineCount <= 0 || src.Length = 0 then 0
    else
        let line = max 0 (min pos.Line (arena.LineCount - 1))
        let lineStart = arena.LineStarts.[line]
        let lineEnd =
            if line + 1 < arena.LineCount then arena.LineStarts.[line + 1]
            else src.Length
        let mutable i = lineStart
        let mutable utf16 = 0
        while i < lineEnd && utf16 < pos.Character && src.[i] <> byte '\n' && src.[i] <> byte '\r' do
            let b = src.[i]
            if b < 0x80uy then
                utf16 <- utf16 + 1
                i <- i + 1
            elif (b &&& 0xE0uy) = 0xC0uy then
                utf16 <- utf16 + 1
                i <- i + 2
            elif (b &&& 0xF0uy) = 0xE0uy then
                utf16 <- utf16 + 1
                i <- i + 3
            elif (b &&& 0xF8uy) = 0xF0uy then
                utf16 <- utf16 + 2
                i <- i + 4
            else
                utf16 <- utf16 + 1
                i <- i + 1
        min i src.Length

let private byteRangeToLspRange (arena: ParseArena) (startByte: int) (endByte: int) : LspRange =
    let s = max 0 (min startByte arena.Source.Length)
    let e = max s (min endByte arena.Source.Length)
    { Start = byteOffsetToLspPosition arena s
      End = byteOffsetToLspPosition arena e }

let private tokenRange (arena: ParseArena) (tokIdx: int) : LspRange =
    if tokIdx >= 0 && tokIdx < arena.TokenCount then
        let t = arena.Tokens.[tokIdx]
        let e = if t.Length > 0 then t.End else min arena.Source.Length (t.Start + 1)
        byteRangeToLspRange arena t.Start e
    else
        { Start = { Line = 0; Character = 0 }; End = { Line = 0; Character = 0 } }

let private posLess (a: LspPosition) (b: LspPosition) : bool =
    a.Line < b.Line || (a.Line = b.Line && a.Character < b.Character)

let private expandRangeToContain (outer: LspRange) (inner: LspRange) : LspRange =
    let s = if posLess inner.Start outer.Start then inner.Start else outer.Start
    let e = if posLess outer.End inner.End then inner.End else outer.End
    { Start = s; End = e }

// ============================================================================
// 3. NTU Type Formatting (with user Record/Union/Enum/NamedApp name lookup)
// ============================================================================

let private formatNtuType (rev: PhgRevision) (typeNames: Dictionary<int, string>) (tyId: int) : string =
    let ts = rev.Types
    let sb = StringBuilder()
    let rec fmt (t: int) (depth: int) =
        if depth > 16 then sb.Append("...") |> ignore
        else
            let r = ts.Find(t)
            match ts.Kinds.[r] with
            | PhgTypeKind.Unit -> sb.Append("unit") |> ignore
            | PhgTypeKind.Bool -> sb.Append("bool") |> ignore
            | PhgTypeKind.Char -> sb.Append("char") |> ignore
            | PhgTypeKind.String -> sb.Append("string") |> ignore
            | PhgTypeKind.Int8 -> sb.Append("int8") |> ignore
            | PhgTypeKind.UInt8 -> sb.Append("uint8") |> ignore
            | PhgTypeKind.Int16 -> sb.Append("int16") |> ignore
            | PhgTypeKind.UInt16 -> sb.Append("uint16") |> ignore
            | PhgTypeKind.Int32 | PhgTypeKind.Int -> sb.Append("int") |> ignore
            | PhgTypeKind.UInt32 | PhgTypeKind.UInt -> sb.Append("uint") |> ignore
            | PhgTypeKind.Int64 -> sb.Append("int64") |> ignore
            | PhgTypeKind.UInt64 -> sb.Append("uint64") |> ignore
            | 12uy -> sb.Append("int") |> ignore
            | 13uy -> sb.Append("uint") |> ignore
            | PhgTypeKind.Float32 -> sb.Append("float32") |> ignore
            | PhgTypeKind.Float64 -> sb.Append("float") |> ignore
            | PhgTypeKind.Decimal -> sb.Append("decimal") |> ignore
            | PhgTypeKind.Void -> sb.Append("void") |> ignore
            | PhgTypeKind.ByteArray -> sb.Append("byte[]") |> ignore
            | PhgTypeKind.Error -> sb.Append("<error>") |> ignore
            | PhgTypeKind.Unknown -> sb.Append("_") |> ignore
            | PhgTypeKind.TypeVar -> sb.Append($"'a{ts.Data1.[r]}") |> ignore
            | PhgTypeKind.Fun ->
                let a = ts.Find(ts.Data0.[r])
                if ts.Kinds.[a] = PhgTypeKind.Fun then
                    sb.Append('(') |> ignore
                    fmt a (depth + 1)
                    sb.Append(')') |> ignore
                else
                    fmt a (depth + 1)
                sb.Append(" -> ") |> ignore
                fmt ts.Data1.[r] (depth + 1)
            | PhgTypeKind.Tuple ->
                sb.Append('(') |> ignore
                let s, n = ts.Data0.[r], ts.Data1.[r]
                for i = 0 to n - 1 do
                    if i > 0 then sb.Append(" * ") |> ignore
                    fmt ts.Args.[s + i] (depth + 1)
                sb.Append(')') |> ignore
            | PhgTypeKind.Array ->
                fmt ts.Data0.[r] (depth + 1)
                sb.Append("[]") |> ignore
            | PhgTypeKind.List ->
                fmt ts.Data0.[r] (depth + 1)
                sb.Append(" list") |> ignore
            | PhgTypeKind.Seq ->
                sb.Append("seq<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.Option ->
                fmt ts.Data0.[r] (depth + 1)
                sb.Append(" option") |> ignore
            | PhgTypeKind.Result ->
                sb.Append("Result<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append(", ") |> ignore
                fmt ts.Data1.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.Map ->
                sb.Append("Map<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append(", ") |> ignore
                fmt ts.Data1.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.Set ->
                sb.Append("Set<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.Async ->
                sb.Append("Async<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.CHandle ->
                sb.Append("CHandle<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.FnPtr ->
                sb.Append("FnPtr<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.ReadOnlyView ->
                sb.Append("ReadOnlyView<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.View ->
                sb.Append("View<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.Arena ->
                sb.Append("Arena<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.Incremental ->
                sb.Append("Incremental<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.Signal ->
                sb.Append("Signal<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.Effect -> sb.Append("Effect") |> ignore
            | PhgTypeKind.Store ->
                sb.Append("Store<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.Owner -> sb.Append("Owner") |> ignore
            | PhgTypeKind.JsValue -> sb.Append("JsValue") |> ignore
            | PhgTypeKind.JsRef ->
                sb.Append("JsRef<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.MbsHandle ->
                sb.Append("Handle<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.CredToken -> sb.Append("CredToken") |> ignore
            | PhgTypeKind.Observable ->
                sb.Append("Observable<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.Subscription -> sb.Append("Subscription") |> ignore
            | PhgTypeKind.ActorRef ->
                sb.Append("ActorRef<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.ReplyChannel ->
                sb.Append("ReplyChannel<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.ByRef ->
                sb.Append("byref<") |> ignore
                fmt ts.Data0.[r] (depth + 1)
                sb.Append('>') |> ignore
            | PhgTypeKind.Record | PhgTypeKind.Union | PhgTypeKind.Enum ->
                let symId = ts.Data0.[r]
                let mutable nm = ""
                if typeNames.TryGetValue(symId, &nm) then sb.Append(nm) |> ignore
                else sb.Append(ts.FormatType(r)) |> ignore
            | PhgTypeKind.NamedApp ->
                let symId = ts.Data0.[r]
                let mutable nm = ""
                if typeNames.TryGetValue(symId, &nm) then
                    sb.Append(nm) |> ignore
                    let pack = ts.Data1.[r]
                    let s, n = pack >>> 8, pack &&& 0xFF
                    if n > 0 then
                        sb.Append('<') |> ignore
                        for i = 0 to n - 1 do
                            if i > 0 then sb.Append(", ") |> ignore
                            fmt ts.Args.[s + i] (depth + 1)
                        sb.Append('>') |> ignore
                else
                    sb.Append(ts.FormatType(r)) |> ignore
            | PhgTypeKind.Measure ->
                fmt ts.Data0.[r] (depth + 1)
                sb.Append($"<dim#{ts.Data1.[r]}>") |> ignore
            | _ ->
                sb.Append(ts.FormatType(r)) |> ignore
    fmt tyId 0
    sb.ToString()

// ============================================================================
// 4. AST Extraction Helpers (ClefArena Node Layouts)
// ============================================================================

let private extractBindingNameTok (a: ParseArena) (bindId: int) : int =
    if bindId < 0 || bindId >= a.NodeCount then -1
    else
        let n = a.Nodes.[bindId]
        if byte (n.Header &&& 0xFF) <> NodeKind.Binding || n.Right < 1 then -1
        else
            let patId = a.Extra.[n.Left]
            let rec go (pid: int) =
                if pid < 0 || pid >= a.NodeCount then -1
                else
                    let p = a.Nodes.[pid]
                    match byte (p.Header &&& 0xFF) with
                    | NodeKind.PatNamed -> p.Token
                    | NodeKind.PatTyped | NodeKind.PatParen -> go p.Left
                    | NodeKind.PatLongIdent when p.Right >= 1 ->
                        let fl = byte ((p.Header >>> 8) &&& 0xFF)
                        if fl = 0uy then a.Extra.[p.Left + p.Right - 1]
                        elif fl = 1uy || fl = 2uy then
                            let hId = a.Extra.[p.Left]
                            if hId >= 0 && hId < a.NodeCount then
                                let h = a.Nodes.[hId]
                                match byte (h.Header &&& 0xFF) with
                                | NodeKind.PatNamed -> h.Token
                                | NodeKind.ExprLongIdent when h.Right >= 1 -> a.Extra.[h.Left + h.Right - 1]
                                | NodeKind.PatLongIdent when h.Right >= 1 -> a.Extra.[h.Left + h.Right - 1]
                                | _ -> h.Token
                            else -1
                        else p.Token
                    | _ -> -1
            go patId

let private extractTypeDefnNameTok (a: ParseArena) (tdId: int) : int =
    if tdId < 0 || tdId >= a.NodeCount then -1
    else
        let td = a.Nodes.[tdId]
        if td.Right >= 1 then
            let nameId = a.Extra.[td.Left]
            if nameId >= 0 && nameId < a.NodeCount then
                let nn = a.Nodes.[nameId]
                if byte (nn.Header &&& 0xFF) = NodeKind.ExprLongIdent && nn.Right >= 1 then
                    a.Extra.[nn.Left + nn.Right - 1]
                else nn.Token
            else td.Token
        else td.Token

let private extractDeclNameTok (a: ParseArena) (localId: int) : int =
    if localId < 0 || localId >= a.NodeCount then -1
    else
        let n = a.Nodes.[localId]
        match byte (n.Header &&& 0xFF) with
        | NodeKind.Binding -> extractBindingNameTok a localId
        | NodeKind.PatNamed -> n.Token
        | NodeKind.TypeDefn -> extractTypeDefnNameTok a localId
        | NodeKind.NestedModule
        | NodeKind.SignatureDecl
        | NodeKind.RecordField
        | NodeKind.UnionCase
        | NodeKind.EnumCase
        | NodeKind.ValDecl
        | NodeKind.ModuleAbbrev ->
            let auxTok = int ((uint32 n.Header) >>> 16)
            if auxTok >= 0 && auxTok < a.TokenCount then auxTok else n.Token
        | NodeKind.Module | NodeKind.Namespace ->
            if n.Right >= 1 then
                let nameId = a.Extra.[n.Left]
                if nameId >= 0 && nameId < a.NodeCount then
                    let nn = a.Nodes.[nameId]
                    if byte (nn.Header &&& 0xFF) = NodeKind.ExprLongIdent && nn.Right >= 1 then
                        a.Extra.[nn.Left + nn.Right - 1]
                    else n.Token
                else n.Token
            else n.Token
        | _ -> n.Token

let private bindingTypeId (rev: PhgRevision) (a: ParseArena) (fBase: int) (bindId: int) : int =
    let t0 = rev.NodeType.[fBase + bindId]
    if rev.Types.KindOf(t0) <> PhgTypeKind.Unknown then t0
    else
        let bn = a.Nodes.[bindId]
        if bn.Right >= 1 then
            let hp = a.Extra.[bn.Left]
            if hp >= 0 && hp < a.NodeCount then rev.NodeType.[fBase + hp]
            else t0
        else t0

let private diagMessage (code: int) : string =
    match code with
    | CompilerDiagCode.TypeMismatch -> "Type mismatch."
    | CompilerDiagCode.SyntaxError -> "Syntax error."
    | CompilerDiagCode.UndefinedIdent -> "Undefined value, type, module, or field."
    | CompilerDiagCode.OperatorMismatch -> "Operator type mismatch."
    | CompilerDiagCode.OffsideIndentation -> "Possible incorrect indentation."
    | CompilerDiagCode.TightApplication -> "Successive arguments must be separated by spaces or tupled."
    | CompilerDiagCode.NotNumeric -> "Operand is not numeric."
    | CompilerDiagCode.ConversionNotNumeric -> "Conversion source is not numeric."
    | CompilerDiagCode.NtuTypeMismatch -> "NTU unification type mismatch."
    | CompilerDiagCode.ArityMismatch -> "Function or constructor arity mismatch."
    | CompilerDiagCode.InfiniteType -> "Occurs-check failure: infinite type."
    | CompilerDiagCode.TupleMismatch -> "Tuple length or kind mismatch."
    | CompilerDiagCode.ByrefMismatch -> "Byref/inref/outref kind mismatch."
    | CompilerDiagCode.NullLiteralForbidden -> "Null literal is disallowed in Clef."
    | CompilerDiagCode.RangeOverflow -> "Integer range coeffect overflow or unobservable range."
    | CompilerDiagCode.CoverageFailure -> "Numeric representation coverage failure."
    | CompilerDiagCode.LiteralSuffixForbidden -> "Width-bearing numeric literal suffix is forbidden in pure NTU."
    | CompilerDiagCode.AccessWriteToReadOnly -> "Cannot write to ReadOnly storage, view, projection, or register."
    | CompilerDiagCode.AccessReadFromWriteOnly -> "Cannot read from WriteOnly storage, location, or register."
    | CompilerDiagCode.AccessKindWidening -> "Access kind widening or incompatible permission at boundary."
    | CompilerDiagCode.RegionUnavailableOnTarget -> "Region or storage construct unavailable on target."
    | CompilerDiagCode.RegionLifetimeEscape -> "View/region lifetime escape or feasible synchronous RPC cycle."
    | CompilerDiagCode.MeasureMismatch -> "Unit-of-measure dimension mismatch."
    | CompilerDiagCode.MeasureNotInScope -> "Undeclared measure name."
    | CompilerDiagCode.CyclicMeasure -> "Cyclic measure abbreviation."
    | CompilerDiagCode.ExceptionSyntaxDisallowed -> "Exception syntax is disallowed in native Clef; use Result."
    | CompilerDiagCode.ObligationCounterexampleSat -> "Decidable obligation solver found a counterexample."
    | CompilerDiagCode.SignatureConformanceError -> "Module implementation does not conform to its inline signature."
    | CompilerDiagCode.AbstractTypeOpaqueViolation -> "Attempted to access concealed representation of an abstract signature type."
    | CompilerDiagCode.WidthNamedTypeForbidden -> "Width-named numeric type is forbidden in pure NTU."
    | CompilerDiagCode.UnresolvedSrtp -> "Unresolved static member constraint."
    | _ -> $"Compiler diagnostic CCS{code:D4}."

// ============================================================================
// 5. Frozen Checked Snapshot & Declaration Index
// ============================================================================

type DeclKind =
    | DeclVal
    | DeclFun
    | DeclParam
    | DeclType
    | DeclSignature
    | DeclModule
    | DeclField
    | DeclUnionCase
    | DeclEnumCase

type DeclInfo =
    { Name: string
      Kind: DeclKind
      LocalNodeId: int
      GlobalNodeId: int
      NameTokIdx: int
      DeclRange: LspRange
      SelectionRange: LspRange
      FormattedType: string
      TypeId: int
      ParentName: string
      IsTopLevel: bool
      StartByte: int
      EndByte: int }

type CheckedSnapshot =
    { Uri: string
      DocVersion: int
      Generation: int
      FilePath: string
      SourceText: string
      SourceBytes: byte[]
      Result: CheckResult
      TypeNames: Dictionary<int, string>
      Diagnostics: LspDiagnostic[]
      Symbols: LspDocumentSymbol[]
      Decls: DeclInfo[]
      DeclsByGlobalNode: Dictionary<int, DeclInfo>
      DeclsByNameTok: Dictionary<int, DeclInfo> }

let private buildTypeNameMap (rev: PhgRevision) (a: ParseArena) (fBase: int) : Dictionary<int, string> =
    let map = Dictionary<int, string>()
    let ts = rev.Types
    for nid = 0 to a.NodeCount - 1 do
        let k = byte (a.Nodes.[nid].Header &&& 0xFF)
        if k = NodeKind.TypeDefn then
            let nameTok = extractTypeDefnNameTok a nid
            if nameTok >= 0 && nameTok < a.TokenCount then
                let name = a.TokenText(nameTok)
                let tyId = rev.NodeType.[fBase + nid]
                let r = ts.Find(tyId)
                let tk = ts.Kinds.[r]
                if tk = PhgTypeKind.Record || tk = PhgTypeKind.Union || tk = PhgTypeKind.Enum || tk = PhgTypeKind.NamedApp then
                    let symId = ts.Data0.[r]
                    map.[symId] <- name
    map

let private freezeDiagnostics (res: CheckResult) : LspDiagnostic[] =
    if res.DiagCount <= 0 then Array.empty
    else
        let out = Array.zeroCreate<LspDiagnostic> res.DiagCount
        for i = 0 to res.DiagCount - 1 do
            let d = res.Diagnostics.[i]
            let range =
                if d.FileIndex >= 0 && d.FileIndex < res.FileArenas.Length then
                    let a = res.FileArenas.[d.FileIndex]
                    if d.NodeId >= 0 && d.NodeId < a.NodeCount then
                        let struct (sByte, eByte) = NodeCursor(a, d.NodeId).ByteExtent()
                        if eByte > sByte then
                            byteRangeToLspRange a sByte eByte
                        else
                            let t = a.Nodes.[d.NodeId].Token
                            if t >= 0 && t < a.TokenCount then tokenRange a t
                            else { Start = { Line = 0; Character = 0 }; End = { Line = 0; Character = 1 } }
                    elif d.Aux >= 0 && d.Aux < a.TokenCount then
                        tokenRange a d.Aux
                    else
                        { Start = { Line = 0; Character = 0 }; End = { Line = 0; Character = 1 } }
                else
                    { Start = { Line = 0; Character = 0 }; End = { Line = 0; Character = 1 } }
            let sev =
                match d.Severity with
                | CompilerSeverity.Error -> DiagnosticSeverity.Error
                | CompilerSeverity.Warning -> DiagnosticSeverity.Warning
                | _ -> DiagnosticSeverity.Information
            let codePad = d.Code.ToString("D4")
            let codeStr = $"CCS{codePad}"
            out.[i] <-
                { Range = range
                  Severity = sev
                  Code = codeStr
                  Source = "clef"
                  Message = diagMessage d.Code }
        out

let private nodeFullRange (a: ParseArena) (localId: int) (selRange: LspRange) : LspRange * int * int =
    let struct (sByte, eByte) = NodeCursor(a, localId).ByteExtent()
    if eByte > sByte then
        let r = expandRangeToContain (byteRangeToLspRange a sByte eByte) selRange
        r, sByte, eByte
    else
        selRange, 0, 0

let private buildDeclsAndSymbols (rev: PhgRevision) (a: ParseArena) (fBase: int) (typeNames: Dictionary<int, string>) : DeclInfo[] * LspDocumentSymbol[] =
    let decls = ResizeArray<DeclInfo>(32)

    let addDecl (d: DeclInfo) =
        if d.Name.Length > 0 && d.Name <> "_" then
            decls.Add(d)

    let rec collectPatternParams (patId: int) (parentName: string) =
        if patId >= 0 && patId < a.NodeCount then
            let p = a.Nodes.[patId]
            match byte (p.Header &&& 0xFF) with
            | NodeKind.PatNamed when p.Token >= 0 && p.Token < a.TokenCount ->
                let nm = a.TokenText(p.Token)
                if nm.Length > 0 && nm <> "_" then
                    let sel = tokenRange a p.Token
                    let t = a.Tokens.[p.Token]
                    let tyId = rev.NodeType.[fBase + patId]
                    addDecl
                        { Name = nm
                          Kind = DeclParam
                          LocalNodeId = patId
                          GlobalNodeId = fBase + patId
                          NameTokIdx = p.Token
                          DeclRange = sel
                          SelectionRange = sel
                          FormattedType = formatNtuType rev typeNames tyId
                          TypeId = tyId
                          ParentName = parentName
                          IsTopLevel = false
                          StartByte = t.Start
                          EndByte = t.End }
            | NodeKind.PatParen | NodeKind.PatTyped ->
                collectPatternParams p.Left parentName
            | NodeKind.PatTuple | NodeKind.PatList | NodeKind.PatArray ->
                for i = 0 to p.Right - 1 do
                    collectPatternParams a.Extra.[p.Left + i] parentName
            | NodeKind.PatAs ->
                collectPatternParams p.Left parentName
                collectPatternParams p.Right parentName
            | NodeKind.PatCons ->
                collectPatternParams p.Left parentName
                collectPatternParams p.Right parentName
            | _ -> ()

    let rec collectLocalBindingsInExpr (exprId: int) (parentName: string) =
        if exprId >= 0 && exprId < a.NodeCount then
            let n = a.Nodes.[exprId]
            let k = byte (n.Header &&& 0xFF)
            if k = NodeKind.ExprLetOrUse && n.Right >= 2 then
                // Extra: [bindings..., body]
                for i = 0 to n.Right - 2 do
                    let bid = a.Extra.[n.Left + i]
                    collectBindingDecl bid parentName false |> ignore
                collectLocalBindingsInExpr a.Extra.[n.Left + n.Right - 1] parentName
            elif k = NodeKind.ExprLambda && n.Right >= 2 then
                for i = 0 to n.Right - 2 do
                    collectPatternParams a.Extra.[n.Left + i] parentName
                collectLocalBindingsInExpr a.Extra.[n.Left + n.Right - 1] parentName
            else
                let layout = childLayoutTable.[int k]
                match layout with
                | 0uy -> ()
                | 1uy -> collectLocalBindingsInExpr n.Left parentName
                | 2uy -> collectLocalBindingsInExpr n.Right parentName
                | 3uy ->
                    let fl = byte ((n.Header >>> 8) &&& 0xFF)
                    if k = NodeKind.ExprIndexRange && fl = 1uy && n.Left >= 0 then
                        for i = 0 to n.Right - 1 do
                            collectLocalBindingsInExpr a.Extra.[n.Left + i] parentName
                    else
                        collectLocalBindingsInExpr n.Left parentName
                        collectLocalBindingsInExpr n.Right parentName
                | 4uy ->
                    if n.Left >= 0 then
                        for i = 0 to n.Right - 1 do
                            collectLocalBindingsInExpr a.Extra.[n.Left + i] parentName
                | 5uy ->
                    if n.Left >= 0 && n.Right > 1 then
                        for i = 1 to n.Right - 1 do
                            collectLocalBindingsInExpr a.Extra.[n.Left + i] parentName
                | _ -> ()

    and collectBindingDecl (bid: int) (parentName: string) (isTopLevel: bool) : LspDocumentSymbol option =
        if bid < 0 || bid >= a.NodeCount then None
        else
            let bn = a.Nodes.[bid]
            let nameTok = extractBindingNameTok a bid
            let nm = if nameTok >= 0 && nameTok < a.TokenCount then a.TokenText(nameTok) else ""
            let tyId = bindingTypeId rev a fBase bid
            let tyStr = formatNtuType rev typeNames tyId
            let isFunc = rev.Types.KindOf(tyId) = PhgTypeKind.Fun
            if nm.Length > 0 && nm <> "_" then
                let sel = tokenRange a nameTok
                let fullRange, sb, eb = nodeFullRange a bid sel
                addDecl
                    { Name = nm
                      Kind = if isFunc then DeclFun else DeclVal
                      LocalNodeId = bid
                      GlobalNodeId = fBase + bid
                      NameTokIdx = nameTok
                      DeclRange = fullRange
                      SelectionRange = sel
                      FormattedType = tyStr
                      TypeId = tyId
                      ParentName = parentName
                      IsTopLevel = isTopLevel
                      StartByte = sb
                      EndByte = eb }
                // Collect function parameters & local bindings in RHS
                if bn.Right >= 1 then
                    let hp = a.Extra.[bn.Left]
                    if hp >= 0 && hp < a.NodeCount then
                        let pn = a.Nodes.[hp]
                        let pk = byte (pn.Header &&& 0xFF)
                        let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                        if pk = NodeKind.PatLongIdent && (fl = 1uy || fl = 2uy) && pn.Right >= 2 then
                            for pi = 1 to pn.Right - 1 do
                                collectPatternParams a.Extra.[pn.Left + pi] nm
                if bn.Right >= 2 then
                    collectLocalBindingsInExpr a.Extra.[bn.Left + 1] nm
                Some
                    { Name = nm
                      Detail = tyStr
                      Kind = if isFunc then SymbolKind.Function else SymbolKind.Variable
                      Range = fullRange
                      SelectionRange = sel
                      Children = Array.empty }
            else None

    let collectTypeDefn (tdId: int) (parentName: string) (isTopLevel: bool) : LspDocumentSymbol option =
        if tdId < 0 || tdId >= a.NodeCount then None
        else
            let td = a.Nodes.[tdId]
            let nameTok = extractTypeDefnNameTok a tdId
            let nm = if nameTok >= 0 && nameTok < a.TokenCount then a.TokenText(nameTok) else ""
            if nm.Length = 0 then None
            else
                let sel = tokenRange a nameTok
                let fullRange, sb, eb = nodeFullRange a tdId sel
                let reprId = if td.Right >= 2 then a.Extra.[td.Left + 1] else -1
                let rk = if reprId >= 0 && reprId < a.NodeCount then byte (a.Nodes.[reprId].Header &&& 0xFF) else NodeKind.ReprNone
                let symKind, detail =
                    match rk with
                    | NodeKind.ReprRecord -> SymbolKind.Struct, "record"
                    | NodeKind.ReprUnion -> SymbolKind.Enum, "union"
                    | NodeKind.ReprEnum -> SymbolKind.Enum, "enum"
                    | NodeKind.ReprAbbrev -> SymbolKind.Class, "type alias"
                    | _ -> SymbolKind.Class, "type"
                let tyId = rev.NodeType.[fBase + tdId]
                addDecl
                    { Name = nm
                      Kind = DeclType
                      LocalNodeId = tdId
                      GlobalNodeId = fBase + tdId
                      NameTokIdx = nameTok
                      DeclRange = fullRange
                      SelectionRange = sel
                      FormattedType = detail
                      TypeId = tyId
                      ParentName = parentName
                      IsTopLevel = isTopLevel
                      StartByte = sb
                      EndByte = eb }

                let childSyms = ResizeArray<LspDocumentSymbol>()
                if reprId >= 0 && reprId < a.NodeCount then
                    let rn = a.Nodes.[reprId]
                    match rk with
                    | NodeKind.ReprRecord ->
                        for j = 0 to rn.Right - 1 do
                            let rfId = a.Extra.[rn.Left + j]
                            if rfId >= 0 && rfId < a.NodeCount then
                                let rf = a.Nodes.[rfId]
                                let fTok = int ((uint32 rf.Header) >>> 16)
                                if fTok >= 0 && fTok < a.TokenCount then
                                    let fName = a.TokenText(fTok)
                                    let fSel = tokenRange a fTok
                                    let fRange, fsb, feb = nodeFullRange a rfId fSel
                                    let fTyId = rev.NodeType.[fBase + rfId]
                                    let fTyStr = formatNtuType rev typeNames fTyId
                                    addDecl
                                        { Name = fName
                                          Kind = DeclField
                                          LocalNodeId = rfId
                                          GlobalNodeId = fBase + rfId
                                          NameTokIdx = fTok
                                          DeclRange = fRange
                                          SelectionRange = fSel
                                          FormattedType = fTyStr
                                          TypeId = fTyId
                                          ParentName = nm
                                          IsTopLevel = false
                                          StartByte = fsb
                                          EndByte = feb }
                                    childSyms.Add
                                        { Name = fName
                                          Detail = fTyStr
                                          Kind = SymbolKind.Field
                                          Range = fRange
                                          SelectionRange = fSel
                                          Children = Array.empty }
                    | NodeKind.ReprUnion ->
                        for j = 0 to rn.Right - 1 do
                            let ucId = a.Extra.[rn.Left + j]
                            if ucId >= 0 && ucId < a.NodeCount then
                                let uc = a.Nodes.[ucId]
                                let cTok = int ((uint32 uc.Header) >>> 16)
                                if cTok >= 0 && cTok < a.TokenCount then
                                    let cName = a.TokenText(cTok)
                                    let cSel = tokenRange a cTok
                                    let cRange, csb, ceb = nodeFullRange a ucId cSel
                                    let cTyId = rev.NodeType.[fBase + ucId]
                                    let cTyStr = formatNtuType rev typeNames cTyId
                                    addDecl
                                        { Name = cName
                                          Kind = DeclUnionCase
                                          LocalNodeId = ucId
                                          GlobalNodeId = fBase + ucId
                                          NameTokIdx = cTok
                                          DeclRange = cRange
                                          SelectionRange = cSel
                                          FormattedType = cTyStr
                                          TypeId = cTyId
                                          ParentName = nm
                                          IsTopLevel = isTopLevel
                                          StartByte = csb
                                          EndByte = ceb }
                                    childSyms.Add
                                        { Name = cName
                                          Detail = cTyStr
                                          Kind = SymbolKind.EnumMember
                                          Range = cRange
                                          SelectionRange = cSel
                                          Children = Array.empty }
                    | NodeKind.ReprEnum ->
                        for j = 0 to rn.Right - 1 do
                            let ecId = a.Extra.[rn.Left + j]
                            if ecId >= 0 && ecId < a.NodeCount then
                                let ec = a.Nodes.[ecId]
                                let cTok = int ((uint32 ec.Header) >>> 16)
                                if cTok >= 0 && cTok < a.TokenCount then
                                    let cName = a.TokenText(cTok)
                                    let cSel = tokenRange a cTok
                                    let cRange, csb, ceb = nodeFullRange a ecId cSel
                                    let cTyId = rev.NodeType.[fBase + ecId]
                                    addDecl
                                        { Name = cName
                                          Kind = DeclEnumCase
                                          LocalNodeId = ecId
                                          GlobalNodeId = fBase + ecId
                                          NameTokIdx = cTok
                                          DeclRange = cRange
                                          SelectionRange = cSel
                                          FormattedType = nm
                                          TypeId = cTyId
                                          ParentName = nm
                                          IsTopLevel = false
                                          StartByte = csb
                                          EndByte = ceb }
                                    childSyms.Add
                                        { Name = cName
                                          Detail = nm
                                          Kind = SymbolKind.EnumMember
                                          Range = cRange
                                          SelectionRange = cSel
                                          Children = Array.empty }
                    | _ -> ()

                Some
                    { Name = nm
                      Detail = detail
                      Kind = symKind
                      Range = fullRange
                      SelectionRange = sel
                      Children = childSyms.ToArray() }

    let rec collectDeclNode (declId: int) (parentName: string) (outSyms: ResizeArray<LspDocumentSymbol>) =
        if declId >= 0 && declId < a.NodeCount then
            let dn = a.Nodes.[declId]
            match byte (dn.Header &&& 0xFF) with
            | NodeKind.LetDecl ->
                for bi = 0 to dn.Right - 1 do
                    let bid = a.Extra.[dn.Left + bi]
                    match collectBindingDecl bid parentName true with
                    | Some sym -> outSyms.Add(sym)
                    | None -> ()
            | NodeKind.TypesDecl ->
                for ti = 0 to dn.Right - 1 do
                    let tid = a.Extra.[dn.Left + ti]
                    match collectTypeDefn tid parentName true with
                    | Some sym -> outSyms.Add(sym)
                    | None -> ()
            | NodeKind.SignatureDecl ->
                let sigTok = int ((uint32 dn.Header) >>> 16)
                if sigTok >= 0 && sigTok < a.TokenCount then
                    let nm = a.TokenText(sigTok)
                    let sel = tokenRange a sigTok
                    let mutable fullRange, sb, eb = nodeFullRange a declId sel
                    let childSyms = ResizeArray<LspDocumentSymbol>()
                    for j = 1 to dn.Right - 1 do
                        collectDeclNode a.Extra.[dn.Left + j] nm childSyms
                    for c in childSyms do
                        fullRange <- expandRangeToContain fullRange c.Range
                    addDecl
                        { Name = nm
                          Kind = DeclSignature
                          LocalNodeId = declId
                          GlobalNodeId = fBase + declId
                          NameTokIdx = sigTok
                          DeclRange = fullRange
                          SelectionRange = sel
                          FormattedType = "signature"
                          TypeId = PrimType.Unit
                          ParentName = parentName
                          IsTopLevel = true
                          StartByte = sb
                          EndByte = eb }
                    outSyms.Add
                        { Name = nm
                          Detail = "signature"
                          Kind = SymbolKind.Interface
                          Range = fullRange
                          SelectionRange = sel
                          Children = childSyms.ToArray() }
            | NodeKind.NestedModule ->
                let nameTok = int ((uint32 dn.Header) >>> 16)
                if nameTok >= 0 && nameTok < a.TokenCount then
                    let nm = a.TokenText(nameTok)
                    let sel = tokenRange a nameTok
                    let fullRange, sb, eb = nodeFullRange a declId sel
                    addDecl
                        { Name = nm
                          Kind = DeclModule
                          LocalNodeId = declId
                          GlobalNodeId = fBase + declId
                          NameTokIdx = nameTok
                          DeclRange = fullRange
                          SelectionRange = sel
                          FormattedType = "module"
                          TypeId = PrimType.Unit
                          ParentName = parentName
                          IsTopLevel = true
                          StartByte = sb
                          EndByte = eb }
                    let childSyms = ResizeArray<LspDocumentSymbol>()
                    for j = 1 to dn.Right - 1 do
                        collectDeclNode a.Extra.[dn.Left + j] nm childSyms
                    outSyms.Add
                        { Name = nm
                          Detail = "module"
                          Kind = SymbolKind.Module
                          Range = fullRange
                          SelectionRange = sel
                          Children = childSyms.ToArray() }
            | NodeKind.ValDecl ->
                let nameTok = int ((uint32 dn.Header) >>> 16)
                if nameTok >= 0 && nameTok < a.TokenCount then
                    let nm = a.TokenText(nameTok)
                    let sel = tokenRange a nameTok
                    let fullRange, sb, eb = nodeFullRange a declId sel
                    let tyId = rev.NodeType.[fBase + declId]
                    let tyStr = formatNtuType rev typeNames tyId
                    let isFunc = rev.Types.KindOf(tyId) = PhgTypeKind.Fun
                    addDecl
                        { Name = nm
                          Kind = if isFunc then DeclFun else DeclVal
                          LocalNodeId = declId
                          GlobalNodeId = fBase + declId
                          NameTokIdx = nameTok
                          DeclRange = fullRange
                          SelectionRange = sel
                          FormattedType = tyStr
                          TypeId = tyId
                          ParentName = parentName
                          IsTopLevel = true
                          StartByte = sb
                          EndByte = eb }
                    outSyms.Add
                        { Name = nm
                          Detail = tyStr
                          Kind = if isFunc then SymbolKind.Function else SymbolKind.Variable
                          Range = fullRange
                          SelectionRange = sel
                          Children = Array.empty }
            | NodeKind.DoDecl ->
                collectLocalBindingsInExpr dn.Left parentName
            | _ -> ()

    let topSyms = ResizeArray<LspDocumentSymbol>()
    if a.Root >= 0 && a.Root < a.NodeCount then
        let root = a.Nodes.[a.Root]
        if byte (root.Header &&& 0xFF) = NodeKind.File then
            for i = 0 to root.Right - 1 do
                let topId = a.Extra.[root.Left + i]
                if topId >= 0 && topId < a.NodeCount then
                    let tn = a.Nodes.[topId]
                    let tk = byte (tn.Header &&& 0xFF)
                    if (tk = NodeKind.Module || tk = NodeKind.Namespace) && tn.Right >= 2 then
                        let nameId = a.Extra.[tn.Left]
                        let isNamed = nameId >= 0 && nameId < a.NodeCount
                        if isNamed then
                            let nameTok = extractDeclNameTok a topId
                            let nn = a.Nodes.[nameId]
                            let modName =
                                if byte (nn.Header &&& 0xFF) = NodeKind.ExprLongIdent && nn.Right >= 1 then
                                    let parts = Array.init nn.Right (fun k -> a.TokenText(a.Extra.[nn.Left + k]))
                                    String.Join(".", parts)
                                elif nameTok >= 0 && nameTok < a.TokenCount then a.TokenText(nameTok)
                                else "Module"
                            let sel = tokenRange a nameTok
                            let fullRange, sb, eb = nodeFullRange a topId sel
                            addDecl
                                { Name = modName
                                  Kind = DeclModule
                                  LocalNodeId = topId
                                  GlobalNodeId = fBase + topId
                                  NameTokIdx = nameTok
                                  DeclRange = fullRange
                                  SelectionRange = sel
                                  FormattedType = if tk = NodeKind.Namespace then "namespace" else "module"
                                  TypeId = PrimType.Unit
                                  ParentName = ""
                                  IsTopLevel = true
                                  StartByte = sb
                                  EndByte = eb }
                            let modChildren = ResizeArray<LspDocumentSymbol>()
                            for j = 2 to tn.Right - 1 do
                                collectDeclNode a.Extra.[tn.Left + j] modName modChildren
                            topSyms.Add
                                { Name = modName
                                  Detail = if tk = NodeKind.Namespace then "namespace" else "module"
                                  Kind = if tk = NodeKind.Namespace then SymbolKind.Namespace else SymbolKind.Module
                                  Range = fullRange
                                  SelectionRange = sel
                                  Children = modChildren.ToArray() }
                        else
                            for j = 2 to tn.Right - 1 do
                                collectDeclNode a.Extra.[tn.Left + j] "" topSyms
                    else
                        collectDeclNode topId "" topSyms

    decls.ToArray(), topSyms.ToArray()

let private buildSnapshot (uri: string) (docVersion: int) (generation: int) (text: string) : CheckedSnapshot =
    let filePath = uriToFilePath uri
    let bytes = Encoding.UTF8.GetBytes(text)
    let res = parseAndCheckWithPlatform bytes filePath PlatformProfile.Default64
    let diags = freezeDiagnostics res
    let typeNames, decls, symbols =
        if res.FileArenas.Length > 0 && res.Revision.FileCount > 0 then
            let a = res.FileArenas.[0]
            let fBase = res.Revision.FileNodeBases.[0]
            let tn = buildTypeNameMap res.Revision a fBase
            let ds, syms = buildDeclsAndSymbols res.Revision a fBase tn
            tn, ds, syms
        else
            Dictionary<int, string>(), Array.empty, Array.empty
    let byGid = Dictionary<int, DeclInfo>(decls.Length)
    let byTok = Dictionary<int, DeclInfo>(decls.Length)
    for d in decls do
        if d.GlobalNodeId >= 0 && not (byGid.ContainsKey(d.GlobalNodeId)) then
            byGid.[d.GlobalNodeId] <- d
        if d.NameTokIdx >= 0 && not (byTok.ContainsKey(d.NameTokIdx)) then
            byTok.[d.NameTokIdx] <- d
    { Uri = uri
      DocVersion = docVersion
      Generation = generation
      FilePath = filePath
      SourceText = text
      SourceBytes = bytes
      Result = res
      TypeNames = typeNames
      Diagnostics = diags
      Symbols = symbols
      Decls = decls
      DeclsByGlobalNode = byGid
      DeclsByNameTok = byTok }

// ============================================================================
// 6. Token & Node Hit-Testing for Hover & Go-to-Definition
// ============================================================================

let private findTokenAtByte (a: ParseArena) (byteOffset: int) : int =
    if a.TokenCount <= 0 then -1
    else
        let mutable lo = 0
        let mutable hi = a.TokenCount - 1
        let mutable hit = -1
        while lo <= hi && hit < 0 do
            let mid = (lo + hi) >>> 1
            let t = a.Tokens.[mid]
            if t.Kind = TokKind.Eof then
                hi <- mid - 1
            elif byteOffset < t.Start then
                hi <- mid - 1
            elif byteOffset >= t.End then
                lo <- mid + 1
            else
                hit <- mid
        if hit >= 0 then hit
        else
            // Cursor positioned immediately at the end of an identifier token
            let prev = lo - 1
            if prev >= 0 && prev < a.TokenCount then
                let t = a.Tokens.[prev]
                if t.End = byteOffset && (t.Kind = TokKind.Ident || t.Kind = TokKind.TypeVar) then prev
                else -1
            else -1

let private nodePriority (k: byte) : int =
    match k with
    | NodeKind.ExprIdent
    | NodeKind.ExprLongIdent
    | NodeKind.TypeLongIdent
    | NodeKind.ExprDotGet
    | NodeKind.PatNamed
    | NodeKind.ExprConst
    | NodeKind.ExprBool
    | NodeKind.ExprUnit -> 100
    | NodeKind.Binding
    | NodeKind.TypeDefn
    | NodeKind.SignatureDecl
    | NodeKind.NestedModule
    | NodeKind.RecordField
    | NodeKind.UnionCase
    | NodeKind.EnumCase
    | NodeKind.ValDecl -> 90
    | NodeKind.PatLongIdent
    | NodeKind.ExprRecordField
    | NodeKind.ExprApp
    | NodeKind.ExprInfix -> 60
    | _ -> 10

let private nodeUsesToken (a: ParseArena) (nid: int) (tokIdx: int) : bool =
    let n = a.Nodes.[nid]
    if n.Token = tokIdx then true
    else
        let k = byte (n.Header &&& 0xFF)
        let fl = byte ((n.Header >>> 8) &&& 0xFF)
        match k with
        | NodeKind.ExprLongIdent | NodeKind.TypeLongIdent | NodeKind.Open | NodeKind.MemberOpen | NodeKind.SigOpen ->
            if n.Left >= 0 then
                let mutable found = false
                let mutable j = 0
                while j < n.Right && not found do
                    if a.Extra.[n.Left + j] = tokIdx then found <- true
                    j <- j + 1
                found
            else false
        | NodeKind.PatLongIdent when fl = 0uy ->
            if n.Left >= 0 then
                let mutable found = false
                let mutable j = 0
                while j < n.Right && not found do
                    if a.Extra.[n.Left + j] = tokIdx then found <- true
                    j <- j + 1
                found
            else false
        | NodeKind.ExprDotGet ->
            n.Right = tokIdx
        | NodeKind.NestedModule | NodeKind.SignatureDecl | NodeKind.RecordField | NodeKind.UnionCase | NodeKind.EnumCase | NodeKind.ValDecl ->
            int ((uint32 n.Header) >>> 16) = tokIdx
        | _ -> false

let private findBestNodeForToken (a: ParseArena) (tokIdx: int) : int =
    let mutable bestId = -1
    let mutable bestPrio = -1
    let mutable bestSpanLen = Int32.MaxValue
    for nid = 0 to a.NodeCount - 1 do
        if nodeUsesToken a nid tokIdx then
            let k = byte (a.Nodes.[nid].Header &&& 0xFF)
            let prio = nodePriority k
            let struct (sb, eb) = NodeCursor(a, nid).ByteExtent()
            let spanLen = if eb >= sb then eb - sb else Int32.MaxValue
            if prio > bestPrio || (prio = bestPrio && spanLen < bestSpanLen) then
                bestId <- nid
                bestPrio <- prio
                bestSpanLen <- spanLen
    bestId

let private formatDeclHover (d: DeclInfo) : string =
    let header =
        match d.Kind with
        | DeclVal | DeclFun | DeclParam -> $"val {d.Name} : {d.FormattedType}"
        | DeclType -> $"type {d.Name}"
        | DeclSignature -> $"signature {d.Name}"
        | DeclModule -> $"module {d.Name}"
        | DeclField -> $"field {d.ParentName}.{d.Name} : {d.FormattedType}"
        | DeclUnionCase -> $"case {d.ParentName}.{d.Name} : {d.FormattedType}"
        | DeclEnumCase -> $"enum {d.ParentName}.{d.Name} : {d.FormattedType}"
    $"```clef\n{header}\n```"

let private resolveHover (snap: CheckedSnapshot) (pos: LspPosition) : LspHover option =
    if snap.Result.FileArenas.Length = 0 || snap.Result.Revision.FileCount = 0 then None
    else
        let a = snap.Result.FileArenas.[0]
        let rev = snap.Result.Revision
        let fBase = rev.FileNodeBases.[0]
        let byteOff = lspPositionToByteOffset a pos
        let tokIdx = findTokenAtByte a byteOff
        if tokIdx < 0 || tokIdx >= a.TokenCount then None
        else
            let tokRange = tokenRange a tokIdx
            // 1. Direct hit on a declaration name token
            let mutable declHit = Unchecked.defaultof<DeclInfo>
            if snap.DeclsByNameTok.TryGetValue(tokIdx, &declHit) then
                Some { ContentsMarkdown = formatDeclHover declHit; Range = Some tokRange }
            else
                // 2. Hit on AST node referencing a declaration or carrying an inferred NTU type
                let nid = findBestNodeForToken a tokIdx
                if nid < 0 then None
                else
                    let g = fBase + nid
                    let tokText = a.TokenText(tokIdx)
                    let k = byte (a.Nodes.[nid].Header &&& 0xFF)
                    let refT = if g >= 0 && g < rev.SyntaxNodeCount then rev.RefTarget.[g] else -1
                    if refT >= 0 && refT < rev.SyntaxNodeCount then
                        let mutable targetDecl = Unchecked.defaultof<DeclInfo>
                        if snap.DeclsByGlobalNode.TryGetValue(refT, &targetDecl) then
                            match targetDecl.Kind with
                            | DeclType | DeclSignature | DeclModule ->
                                Some { ContentsMarkdown = formatDeclHover targetDecl; Range = Some tokRange }
                            | DeclVal | DeclFun | DeclParam | DeclField | DeclUnionCase | DeclEnumCase ->
                                let useTy = rev.NodeType.[g]
                                let useKind = rev.Types.KindOf(useTy)
                                let tyStr =
                                    if useKind <> PhgTypeKind.Unknown && useKind <> PhgTypeKind.Error && useKind <> PhgTypeKind.TypeVar then
                                        formatNtuType rev snap.TypeNames useTy
                                    else
                                        targetDecl.FormattedType
                                Some { ContentsMarkdown = $"```clef\nval {targetDecl.Name} : {tyStr}\n```"; Range = Some tokRange }
                        else
                            let tyId =
                                let t0 = rev.NodeType.[g]
                                if rev.Types.KindOf(t0) <> PhgTypeKind.Unknown then t0 else rev.NodeType.[refT]
                            let tyStr = formatNtuType rev snap.TypeNames tyId
                            Some { ContentsMarkdown = $"```clef\nval {tokText} : {tyStr}\n```"; Range = Some tokRange }
                    else
                        // Check if token is a known type/signature/module name or field name
                        let nameMatch =
                            snap.Decls
                            |> Array.tryFind (fun d ->
                                d.Name = tokText &&
                                (match k with
                                 | NodeKind.TypeLongIdent -> d.Kind = DeclType
                                 | NodeKind.ExprDotGet | NodeKind.ExprRecordField -> d.Kind = DeclField || d.Kind = DeclVal || d.Kind = DeclFun
                                 | _ -> d.Kind = DeclType || d.Kind = DeclSignature || d.Kind = DeclModule))
                        match nameMatch with
                        | Some d ->
                            Some { ContentsMarkdown = formatDeclHover d; Range = Some tokRange }
                        | None ->
                            let tyId = if g >= 0 && g < rev.SyntaxNodeCount then rev.NodeType.[g] else PrimType.Unknown
                            let tk = rev.Types.KindOf(tyId)
                            if tk <> PhgTypeKind.Unknown && tk <> PhgTypeKind.Error then
                                let tyStr = formatNtuType rev snap.TypeNames tyId
                                let label =
                                    match k with
                                    | NodeKind.ExprIdent | NodeKind.ExprLongIdent | NodeKind.PatNamed ->
                                        $"val {tokText} : {tyStr}"
                                    | NodeKind.TypeLongIdent ->
                                        $"type {tyStr}"
                                    | _ -> tyStr
                                Some { ContentsMarkdown = $"```clef\n{label}\n```"; Range = Some tokRange }
                            else None

let private resolveDefinition (snap: CheckedSnapshot) (pos: LspPosition) : LspLocation option =
    if snap.Result.FileArenas.Length = 0 || snap.Result.Revision.FileCount = 0 then None
    else
        let a = snap.Result.FileArenas.[0]
        let rev = snap.Result.Revision
        let fBase = rev.FileNodeBases.[0]
        let byteOff = lspPositionToByteOffset a pos
        let tokIdx = findTokenAtByte a byteOff
        if tokIdx < 0 || tokIdx >= a.TokenCount then None
        else
            let mutable declHit = Unchecked.defaultof<DeclInfo>
            if snap.DeclsByNameTok.TryGetValue(tokIdx, &declHit) then
                Some { Uri = snap.Uri; Range = declHit.SelectionRange }
            else
                let nid = findBestNodeForToken a tokIdx
                if nid < 0 then None
                else
                    let g = fBase + nid
                    let refT = if g >= 0 && g < rev.SyntaxNodeCount then rev.RefTarget.[g] else -1
                    if refT >= 0 && refT < rev.SyntaxNodeCount then
                        let mutable targetDecl = Unchecked.defaultof<DeclInfo>
                        if snap.DeclsByGlobalNode.TryGetValue(refT, &targetDecl) then
                            Some { Uri = snap.Uri; Range = targetDecl.SelectionRange }
                        else
                            let fileIdx = int rev.NodeFile.[refT]
                            let localTarget = refT - rev.FileNodeBases.[fileIdx]
                            if fileIdx >= 0 && fileIdx < snap.Result.FileArenas.Length then
                                let ta = snap.Result.FileArenas.[fileIdx]
                                let nameTok = extractDeclNameTok ta localTarget
                                let targetRange =
                                    if nameTok >= 0 && nameTok < ta.TokenCount then tokenRange ta nameTok
                                    else
                                        let struct (sb, eb) = NodeCursor(ta, localTarget).ByteExtent()
                                        byteRangeToLspRange ta sb eb
                                Some { Uri = snap.Uri; Range = targetRange }
                            else None
                    else
                        let tokText = a.TokenText(tokIdx)
                        let k = byte (a.Nodes.[nid].Header &&& 0xFF)
                        // Fallback lookup for fields, signatures, modules, or hoisted types
                        let candidate =
                            snap.Decls
                            |> Array.tryFind (fun d ->
                                d.Name = tokText &&
                                (match k with
                                 | NodeKind.TypeLongIdent -> d.Kind = DeclType
                                 | NodeKind.ExprDotGet | NodeKind.ExprRecordField -> d.Kind = DeclField || d.IsTopLevel
                                 | _ -> d.IsTopLevel || d.StartByte <= byteOff))
                        match candidate with
                        | Some d -> Some { Uri = snap.Uri; Range = d.SelectionRange }
                        | None -> None

// ============================================================================
// 7. Completion Engine (Local/Top-Level Symbols + Clef Intrinsics + Keywords)
// ============================================================================

let private intrinsicModules : (string * string)[] =
    [| "Console", "Native standard I/O console operations"
       "Format", "Zero-reflection NTU value formatting"
       "Parse", "Total string-to-value parsers returning Result/option"
       "String", "UTF-8 string operations"
       "Array", "Contiguous array operations"
       "List", "Immutable singly-linked list operations"
       "Seq", "Lazy sequence operations"
       "Map", "Immutable ordered map operations"
       "Set", "Immutable ordered set operations"
       "Option", "Option combinators"
       "Result", "Explicit error-handling Result combinators"
       "Math", "Native floating-point math intrinsics"
       "Bits", "Bitwise and unsigned arithmetic intrinsics"
       "Convert", "Explicit numeric conversions"
       "Crypto", "Cryptographic hashing and primitives"
       "DateTime", "Timestamp and calendar intrinsics"
       "TimeSpan", "Duration arithmetic"
       "FnPtr", "Closed top-level/extern function pointer operations"
       "Mmio", "Memory-mapped I/O register operations"
       "View", "Bounded access-kinded memory views"
       "ReadOnlyView", "Borrowed read-only bounded views"
       "Arena", "Bump-allocated region arenas"
       "Region", "Explicit memory region scopes"
       "Lazy", "Deferred computation combinators"
       "NativeDefault", "Zero-initialized value and layout size intrinsics"
       "Atomic", "Lock-free atomic memory operations"
       "Signal", "Reactive source cells"
       "Memo", "Reactive memoized derivations"
       "Incremental", "Reactive incremental graph combinators"
       "Effect", "Reactive side-effect observers"
       "Store", "Per-field reactive state stores"
       "Owner", "Deterministic reactive ownership scopes"
       "Batch", "Batched reactive updates"
       "Untrack", "Untracked reactive reads"
       "Observable", "Push-based event streams"
       "Actor", "Typed actor supervision and message passing"
       "Js", "JSIR foreign JavaScript interop boundary"
       "Hw", "Hardware/CIRCT synthesis intrinsics"
       "Gpu", "GPU compute kernel intrinsics"
       "Mbs", "Modular Blob Storage durability intrinsics"
       "Nss", "Non-volatile structured storage intrinsics"
       "Sys", "System-level platform intrinsics"
       "Environment", "Process environment queries"
       "Platform", "Target platform predicates" |]

let private intrinsicMembers (modName: string) : (string * string * string)[] =
    match modName with
    | "Console" ->
        [| "writeln", "string -> unit", "Write a line to standard output."
           "write", "string -> unit", "Write text to standard output."
           "eprintln", "string -> unit", "Write a line to standard error."
           "readln", "unit -> string", "Read a line from standard input." |]
    | "Format" ->
        [| "int", "int -> string", "Format an integer value."
           "float", "float -> string", "Format a floating-point value."
           "bool", "bool -> string", "Format a boolean value."
           "hex", "int -> string", "Format an integer as hexadecimal." |]
    | "String" ->
        [| "length", "string -> int", "Return byte/character length of a string."
           "concat", "string -> string[] -> string", "Concatenate strings with a separator."
           "substring", "int -> int -> string -> string", "Extract a substring."
           "contains", "string -> string -> bool", "Check whether a string contains a substring."
           "trim", "string -> string", "Trim leading and trailing whitespace." |]
    | "Array" ->
        [| "length", "'a[] -> int", "Return the number of elements in the array."
           "zeroCreate", "int -> 'a[]", "Allocate a zero-initialized array."
           "init", "int -> (int -> 'a) -> 'a[]", "Create an array via an initializer function."
           "map", "('a -> 'b) -> 'a[] -> 'b[]", "Transform each element of an array."
           "fold", "('s -> 'a -> 's) -> 's -> 'a[] -> 's", "Left fold over array elements."
           "iter", "('a -> unit) -> 'a[] -> unit", "Invoke a function on each array element." |]
    | "List" ->
        [| "length", "'a list -> int", "Return the length of the list."
           "map", "('a -> 'b) -> 'a list -> 'b list", "Transform each element of a list."
           "filter", "('a -> bool) -> 'a list -> 'a list", "Filter list elements matching a predicate."
           "fold", "('s -> 'a -> 's) -> 's -> 'a list -> 's", "Left fold over a list." |]
    | "Option" ->
        [| "map", "('a -> 'b) -> 'a option -> 'b option", "Transform an option value if Some."
           "bind", "('a -> 'b option) -> 'a option -> 'b option", "Monadic bind on option."
           "defaultValue", "'a -> 'a option -> 'a", "Unwrap an option with a fallback value."
           "isSome", "'a option -> bool", "Return true if Some."
           "isNone", "'a option -> bool", "Return true if None." |]
    | "Result" ->
        [| "map", "('a -> 'b) -> Result<'a, 'e> -> Result<'b, 'e>", "Transform the Ok value."
           "mapError", "('e -> 'f) -> Result<'a, 'e> -> Result<'a, 'f>", "Transform the Error value."
           "bind", "('a -> Result<'b, 'e>) -> Result<'a, 'e> -> Result<'b, 'e>", "Monadic bind on Result." |]
    | "Observable" ->
        [| "create", "(('a -> unit) -> Subscription) -> Observable<'a>", "Create a push-based Observable stream."
           "map", "('a -> 'b) -> Observable<'a> -> Observable<'b>", "Transform observed events."
           "filter", "('a -> bool) -> Observable<'a> -> Observable<'a>", "Filter observed events."
           "subscribe", "('a -> unit) -> Observable<'a> -> Subscription", "Subscribe to an Observable within the active Owner." |]
    | "Incremental" ->
        [| "create", "'a -> Incremental<'a>", "Create a constant incremental node."
           "map", "('a -> 'b) -> Incremental<'a> -> Incremental<'b>", "Derive an incremental computation."
           "bind", "('a -> Incremental<'b>) -> Incremental<'a> -> Incremental<'b>", "Dynamically switch incremental dependencies."
           "read", "Incremental<'a> -> 'a", "Read the current stabilized value." |]
    | "Actor" ->
        [| "spawn", "(ActorRef<'m> -> 'm -> unit) -> ActorRef<'m>", "Spawn a typed actor."
           "send", "ActorRef<'m> -> 'm -> unit", "Asynchronously send a message to an actor."
           "ask", "ActorRef<'m> -> (ReplyChannel<'r> -> 'm) -> 'r", "Perform a typed synchronous RPC request." |]
    | "Js" ->
        [| "import", "string -> JsValue", "Import a foreign JavaScript module at the JSIR boundary."
           "global", "string -> JsValue", "Reference a global JavaScript binding."
           "call", "JsValue -> string -> JsValue[] -> JsValue", "Invoke a method on a foreign JsValue." |]
    | "Signal" ->
        [| "create", "'a -> Signal<'a>", "Create a reactive source signal."
           "get", "Signal<'a> -> 'a", "Read the current signal value."
           "set", "Signal<'a> -> 'a -> unit", "Update the signal value." |]
    | _ -> Array.empty

let private clefKeywords : string[] =
    [| "let"; "rec"; "in"; "fun"; "function"; "match"; "with"
       "if"; "then"; "elif"; "else"; "type"; "module"
       "open"; "signature"; "val"; "do"; "for"; "to"
       "while"; "mutable"; "of"; "and"; "as"; "when"; "true"; "false"
       "inline"; "struct"; "private"; "internal"; "public"; "member"; "static"
       "yield"; "return"; "use"; "lazy"; "eager"; "assert"; "begin"; "end"
       "require"; "ensure"; "prove"; "check"; "invariant"; "decreases" |]

let private isIdentChar (b: byte) : bool =
    (b >= byte 'a' && b <= byte 'z') ||
    (b >= byte 'A' && b <= byte 'Z') ||
    (b >= byte '0' && b <= byte '9') ||
    b = byte '_' || b = byte '\''

let private extractCompletionContext (src: byte[]) (byteOff: int) : string * string option =
    let off = max 0 (min byteOff src.Length)
    let mutable pStart = off
    while pStart > 0 && isIdentChar src.[pStart - 1] do
        pStart <- pStart - 1
    let prefix = Encoding.UTF8.GetString(src, pStart, off - pStart)
    if pStart > 0 && src.[pStart - 1] = byte '.' then
        let qEnd = pStart - 1
        let mutable qStart = qEnd
        while qStart > 0 && isIdentChar src.[qStart - 1] do
            qStart <- qStart - 1
        if qEnd > qStart then
            let qual = Encoding.UTF8.GetString(src, qStart, qEnd - qStart)
            prefix, Some qual
        else
            prefix, None
    else
        prefix, None

let private resolveCompletion (snap: CheckedSnapshot) (pos: LspPosition) : LspCompletionItem[] =
    let byteOff =
        if snap.Result.FileArenas.Length > 0 then
            lspPositionToByteOffset snap.Result.FileArenas.[0] pos
        else 0
    let prefix, qualOpt = extractCompletionContext snap.SourceBytes byteOff
    let matchesPrefix (label: string) =
        prefix.Length = 0 || label.StartsWith(prefix, StringComparison.OrdinalIgnoreCase)

    let items = ResizeArray<LspCompletionItem>(64)
    let seen = HashSet<string>(StringComparer.Ordinal)
    let addItem (label: string) (kind: int) (detail: string) (doc: string option) =
        if label.Length > 0 && matchesPrefix label && seen.Add(label) then
            items.Add({ Label = label; Kind = kind; Detail = detail; Documentation = doc })

    match qualOpt with
    | Some qual ->
        // Dot-qualified completion: intrinsic module members, user module members, or record fields
        for (nm, ty, doc) in intrinsicMembers qual do
            addItem nm CompletionItemKind.Function ty (Some doc)
        for d in snap.Decls do
            if d.ParentName = qual then
                let ck =
                    match d.Kind with
                    | DeclFun -> CompletionItemKind.Function
                    | DeclVal | DeclParam -> CompletionItemKind.Variable
                    | DeclType -> CompletionItemKind.Struct
                    | DeclField -> CompletionItemKind.Field
                    | DeclUnionCase | DeclEnumCase -> CompletionItemKind.EnumMember
                    | DeclSignature -> CompletionItemKind.Interface
                    | DeclModule -> CompletionItemKind.Module
                addItem d.Name ck d.FormattedType None
        // If `qual` is a value binding of a record type, offer that record's fields
        match snap.Decls |> Array.tryFind (fun d -> d.Name = qual && (d.Kind = DeclVal || d.Kind = DeclParam)) with
        | Some vDecl ->
            let rev = snap.Result.Revision
            let r = rev.Types.Find(vDecl.TypeId)
            if rev.Types.Kinds.[r] = PhgTypeKind.Record then
                let mutable recName = ""
                if snap.TypeNames.TryGetValue(rev.Types.Data0.[r], &recName) then
                    for d in snap.Decls do
                        if d.Kind = DeclField && d.ParentName = recName then
                            addItem d.Name CompletionItemKind.Field d.FormattedType None
        | None -> ()
    | None ->
        // 1. Visible local & top-level document declarations
        for d in snap.Decls do
            let isVisible =
                d.IsTopLevel ||
                d.Kind = DeclType ||
                d.Kind = DeclSignature ||
                d.Kind = DeclModule ||
                d.StartByte <= byteOff
            if isVisible && d.Kind <> DeclField then
                let ck =
                    match d.Kind with
                    | DeclFun -> CompletionItemKind.Function
                    | DeclVal | DeclParam -> CompletionItemKind.Variable
                    | DeclType -> CompletionItemKind.Struct
                    | DeclSignature -> CompletionItemKind.Interface
                    | DeclModule -> CompletionItemKind.Module
                    | DeclUnionCase | DeclEnumCase -> CompletionItemKind.EnumMember
                    | DeclField -> CompletionItemKind.Field
                addItem d.Name ck d.FormattedType None

        // 2. Clef intrinsic modules
        for (modName, doc) in intrinsicModules do
            addItem modName CompletionItemKind.Module "Clef intrinsic module" (Some doc)

        // 3. Clef keywords
        for kw in clefKeywords do
            addItem kw CompletionItemKind.Keyword "keyword" None

    items.ToArray()

// ============================================================================
// 8. LspWorkspace — Versioned Per-Document Manager Honoring EditorRevision
// ============================================================================

type private DocumentEntry =
    { mutable State: EditorState<CheckedSnapshot>
      mutable CurrentVersion: int
      SnapshotsByVersion: Dictionary<int, CheckedSnapshot> }

[<Sealed>]
type LspWorkspace() =
    let docs = Dictionary<string, DocumentEntry>(StringComparer.Ordinal)

    let getOrCreate (uri: string) : DocumentEntry =
        let mutable entry = Unchecked.defaultof<DocumentEntry>
        if docs.TryGetValue(uri, &entry) then entry
        else
            let created =
                { State = EditorState.init
                  CurrentVersion = -1
                  SnapshotsByVersion = Dictionary<int, CheckedSnapshot>() }
            docs.[uri] <- created
            created

    let checkAndCommit (uri: string) (version: int) (text: string) : CheckedSnapshot =
        let entry = getOrCreate uri
        // EditorRevision.on_edit: atomically bump generation & invalidate current snapshot
        entry.State <- EditorState.onEdit entry.State
        entry.CurrentVersion <- version
        let reqGen = entry.State.Generation
        let snap = buildSnapshot uri version reqGen text
        // EditorRevision.commit_check: commit iff reqGen = current generation
        let committed, nextState = EditorState.commitCheck reqGen snap entry.State
        entry.State <- nextState
        if committed then
            entry.SnapshotsByVersion.Clear()
            entry.SnapshotsByVersion.[version] <- snap
        snap

    /// Open a document, check synchronously, commit at its generation, and return frozen diagnostics.
    member _.DidOpen(uri: string, version: int, text: string) : CheckedSnapshot =
        checkAndCommit uri version text

    /// Update a document (Full sync), invalidate previous snapshot, re-check, and commit at new generation.
    member _.DidChange(uri: string, version: int, text: string) : CheckedSnapshot =
        checkAndCommit uri version text

    /// Close a document and clear all cached snapshots for it.
    member _.DidClose(uri: string) : unit =
        docs.Remove(uri) |> ignore

    /// Query a document using EditorRevision.serve_query (rejects stale generations with QContentModified).
    member _.Query<'A>(uri: string, reqGenOpt: int option, proj: CheckedSnapshot -> 'A) : QueryReply<'A> =
        let mutable entry = Unchecked.defaultof<DocumentEntry>
        if not (docs.TryGetValue(uri, &entry)) then
            QNotReady
        else
            let reqGen = defaultArg reqGenOpt entry.State.Generation
            EditorState.serveQuery reqGen proj entry.State

    member this.Hover(uri: string, pos: LspPosition, reqGenOpt: int option) : QueryReply<LspHover option> =
        this.Query(uri, reqGenOpt, fun snap -> resolveHover snap pos)

    member this.Definition(uri: string, pos: LspPosition, reqGenOpt: int option) : QueryReply<LspLocation option> =
        this.Query(uri, reqGenOpt, fun snap -> resolveDefinition snap pos)

    member this.DocumentSymbols(uri: string, reqGenOpt: int option) : QueryReply<LspDocumentSymbol[]> =
        this.Query(uri, reqGenOpt, fun snap -> snap.Symbols)

    member this.Completion(uri: string, pos: LspPosition, reqGenOpt: int option) : QueryReply<LspCompletionItem[]> =
        this.Query(uri, reqGenOpt, fun snap -> resolveCompletion snap pos)
