module Clef.LSP.Workspace

open System
open System.Collections.Generic
open System.IO
open System.Text
open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds
open ClefArena.ArenaCursor
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgBehavioralStores
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.ProjectService
open Clef.LSP.Protocol
open Clef.LSP.ProjectGraph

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

let private posLessEq (a: LspPosition) (b: LspPosition) : bool =
    a.Line < b.Line || (a.Line = b.Line && a.Character <= b.Character)

let private rangesOverlap (a: LspRange) (b: LspRange) : bool =
    posLessEq a.Start b.End && posLessEq b.Start a.End

let private linesOverlap (a: LspRange) (b: LspRange) : bool =
    a.Start.Line <= b.End.Line && b.Start.Line <= a.End.Line

let private expandRangeToContain (outer: LspRange) (inner: LspRange) : LspRange =
    let s = if posLess inner.Start outer.Start then inner.Start else outer.Start
    let e = if posLess outer.End inner.End then inner.End else outer.End
    { Start = s; End = e }

let private lineEndPosition (arena: ParseArena) (line: int) : LspPosition =
    if arena.LineCount <= 0 then { Line = max 0 line; Character = 0 }
    else
        let ln = max 0 (min line (arena.LineCount - 1))
        let lineStart = arena.LineStarts.[ln]
        let mutable lineEnd =
            if ln + 1 < arena.LineCount then arena.LineStarts.[ln + 1]
            else arena.Source.Length
        while lineEnd > lineStart && (arena.Source.[lineEnd - 1] = byte '\n' || arena.Source.[lineEnd - 1] = byte '\r') do
            lineEnd <- lineEnd - 1
        byteOffsetToLspPosition arena lineEnd

let private lineIndentString (arena: ParseArena) (line: int) : string =
    if arena.LineCount <= 0 then ""
    else
        let ln = max 0 (min line (arena.LineCount - 1))
        let s = arena.LineStarts.[ln]
        let e = if ln + 1 < arena.LineCount then arena.LineStarts.[ln + 1] else arena.Source.Length
        let mutable i = s
        while i < e && (arena.Source.[i] = byte ' ' || arena.Source.[i] = byte '\t') do
            i <- i + 1
        if i > s then Encoding.UTF8.GetString(arena.Source, s, i - s)
        else ""

let private nodeSourceText (arena: ParseArena) (localId: int) : string =
    if localId < 0 || localId >= arena.NodeCount then ""
    else
        let struct (sb, eb) = NodeCursor(arena, localId).ByteExtent()
        if eb > sb && sb >= 0 && eb <= arena.Source.Length then
            Encoding.UTF8.GetString(arena.Source, sb, eb - sb).Trim()
        else
            let t = arena.Nodes.[localId].Token
            if t >= 0 && t < arena.TokenCount then arena.TokenText(t)
            else ""

// ============================================================================
// 3. NTU Type & PHG Metadata Formatting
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

let private formatPlacement (rev: PhgRevision) (g: int) : string =
    if g < 0 || g >= rev.TotalNodeCount then "Register"
    else
        match rev.Placement.[g] with
        | PhgPlacement.Register -> "Register"
        | PhgPlacement.Stack -> "Stack"
        | PhgPlacement.StaticData -> "StaticData"
        | PhgPlacement.Arena -> "Arena"
        | PhgPlacement.Heap -> "Heap"
        | _ -> "Register"

let private formatEscape (rev: PhgRevision) (g: int) : string =
    if g < 0 || g >= rev.TotalNodeCount then "LocalStack"
    else
        match rev.EscapeClass.[g] with
        | PhgEscapeClass.LocalStack -> "LocalStack"
        | PhgEscapeClass.EscapesScope -> "EscapesScope"
        | PhgEscapeClass.CapturedByClosure -> "CapturedByClosure"
        | PhgEscapeClass.Returned -> "Returned"
        | PhgEscapeClass.GlobalRoot -> "GlobalRoot"
        | _ -> "LocalStack"

let private formatDemand (rev: PhgRevision) (g: int) : string =
    if g < 0 || g >= rev.TotalNodeCount then "Pure"
    else
        match rev.DemandClass.[g] with
        | PhgDemandClass.Pure -> "Pure"
        | PhgDemandClass.Eager -> "Eager"
        | PhgDemandClass.Deferred -> "Deferred"
        | PhgDemandClass.Effectful -> "Effectful"
        | PhgDemandClass.Boundary -> "Boundary"
        | _ -> "Pure"

let private formatCarrierKind (c: byte) : string =
    match c with
    | PhgCallableCarrier.DirectFnPtr -> "DirectFnPtr"
    | PhgCallableCarrier.ClosurePair -> "ClosurePair"
    | PhgCallableCarrier.PartialApp -> "PartialApp"
    | PhgCallableCarrier.IndirectSlot -> "IndirectSlot"
    | PhgCallableCarrier.IntrinsicDirect -> "IntrinsicDirect"
    | _ -> ""

let private findCarrierForNode (rev: PhgRevision) (g: int) : string =
    let mutable found = ""
    let mutable i = 0
    while i < rev.Callables.Count && found.Length = 0 do
        let c = rev.Callables.Entries.[i]
        if c.NodeId = g || c.TargetFuncNodeId = g then
            found <- formatCarrierKind c.Carrier
        i <- i + 1
    found

let private formatWidthShort (rev: PhgRevision) (g: int) : string =
    if g < 0 || g >= rev.TotalNodeCount then ""
    else
        let fl = rev.SelectedFlags.[g]
        let sw = rev.SelectedWidth.[g]
        if (fl &&& PhgNumericFlags.RealF32) <> 0uy then "f32"
        elif (fl &&& PhgNumericFlags.RealF64) <> 0uy then "f64"
        elif sw > 0uy then
            if (fl &&& PhgNumericFlags.Unsigned) <> 0uy then $"u{sw}"
            else $"i{sw}"
        else
            let tk = rev.Types.KindOf(rev.NodeType.[g])
            match tk with
            | PhgTypeKind.Int8 -> "i8"
            | PhgTypeKind.UInt8 -> "u8"
            | PhgTypeKind.Int16 -> "i16"
            | PhgTypeKind.UInt16 -> "u16"
            | PhgTypeKind.Int32 -> "i32"
            | PhgTypeKind.UInt32 -> "u32"
            | PhgTypeKind.Int64 -> "i64"
            | PhgTypeKind.UInt64 -> "u64"
            | PhgTypeKind.Float32 -> "f32"
            | PhgTypeKind.Float64 -> "f64"
            | PhgTypeKind.Int -> "i64"
            | PhgTypeKind.UInt -> "u64"
            | _ -> ""

let private formatWidthDetailed (rev: PhgRevision) (g: int) : string =
    if g < 0 || g >= rev.TotalNodeCount then ""
    else
        let baseW = formatWidthShort rev g
        if baseW.Length = 0 then ""
        else
            let fl = rev.SelectedFlags.[g]
            let notes = ResizeArray<string>(3)
            if (fl &&& PhgNumericFlags.Settled) <> 0uy then notes.Add("settled")
            if (fl &&& PhgNumericFlags.Unsigned) <> 0uy then notes.Add("unsigned")
            if (fl &&& PhgNumericFlags.RoundToward0) <> 0uy then notes.Add("round-toward-0")
            elif (fl &&& PhgNumericFlags.RoundDirected) <> 0uy then notes.Add("round-directed")
            if notes.Count > 0 then
                let joined = String.Join(", ", notes)
                $"{baseW} ({joined})"
            else baseW

let private formatRangeStr (rev: PhgRevision) (g: int) : string =
    if g < 0 || g >= rev.TotalNodeCount then ""
    elif Bitset.test rev.RangeValid g && rev.RangeMin.[g] <= rev.RangeMax.[g] then
        $"[{rev.RangeMin.[g]}..{rev.RangeMax.[g]}]"
    elif Bitset.test rev.RealRangeValid g && rev.RealRangeMin.[g] <= rev.RealRangeMax.[g] then
        $"[{rev.RealRangeMin.[g]:G4}..{rev.RealRangeMax.[g]:G4}]"
    else ""

let private obligationStatusKey (st: byte) : string =
    match st with
    | PhgObligationStatus.DischargedStatically -> "static"
    | PhgObligationStatus.DischargedBySolver -> "solver"
    | PhgObligationStatus.PendingSolver -> "pending"
    | _ -> "violated"

let private obligationBadge (ob: PhgObligation) : string =
    match ob.Status with
    | PhgObligationStatus.DischargedStatically -> "✓ elided"
    | PhgObligationStatus.DischargedBySolver -> $"◆ {PhgSmtEmitter.selectLogic ob}"
    | PhgObligationStatus.PendingSolver ->
        match ob.Kind with
        | PhgObligationKind.ContractCheck -> "⚡ check"
        | PhgObligationKind.ArrayIndexBounds -> "⚡ bounds"
        | PhgObligationKind.DivisorNonZero -> "⚡ div≠0"
        | PhgObligationKind.RangeBounds -> "⚡ range"
        | PhgObligationKind.BitwiseBounds -> "⚡ shift"
        | PhgObligationKind.NonNullHandle -> "⚡ non-null"
        | PhgObligationKind.MatchExhaustive -> "⚡ exhaustive"
        | PhgObligationKind.FractionalConservation | PhgObligationKind.FracValueDischarge -> "⚡ share"
        | PhgObligationKind.RegionLifetime -> "◫ arena"
        | _ -> "⚡ pending"
    | _ -> "✗ violated"

let private obligationDetail (ob: PhgObligation) : string =
    let kindName = PhgObligationKind.name ob.Kind
    let logic = PhgSmtEmitter.selectLogic ob
    let hasBounds = ob.LoBound <= ob.HiBound
    let boundsPart = if hasBounds then $" bounds=[{ob.LoBound}..{ob.HiBound}]" else ""
    let statusPart =
        match ob.Status with
        | PhgObligationStatus.DischargedStatically -> "discharged statically (elided in MLIR)"
        | PhgObligationStatus.DischargedBySolver -> $"discharged by {logic} solver (elided in MLIR)"
        | PhgObligationStatus.PendingSolver ->
            match ob.Kind with
            | PhgObligationKind.RegionLifetime -> "arena / heap-backed region (non-stack allocation)"
            | PhgObligationKind.ArrayIndexBounds -> "prove 0 <= index < length (add require/ensure or bounds guard to elide)"
            | PhgObligationKind.DivisorNonZero -> "prove divisor <> 0 (add require/check guard to elide)"
            | _ -> $"pending {logic} proof / runtime check"
        | _ -> "VIOLATED (counterexample / static refutation)"
    $"{kindName}: {statusPart}{boundsPart}"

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
    | CompilerDiagCode.ByrefMismatch -> "Byref/inref kind mismatch."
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
    | CompilerDiagCode.ContractImpureExpr -> "Side-effecting or impure expression inside contract clause."
    | CompilerDiagCode.ContractUndefinedExpr -> "Unguarded partial operation in contract clause."
    | CompilerDiagCode.ContractRefuted -> "Contract predicate statically refuted."
    | CompilerDiagCode.ContractUnsettled -> "Contract predicate could not be discharged statically."
    | CompilerDiagCode.ContractInvalidPlacement -> "Contract clause in invalid placement."
    | CompilerDiagCode.ErasedContractAtRuntime -> "Named require/prove declaration referenced from ordinary runtime code."
    | CompilerDiagCode.LemmaMissingDecreases -> "Recursive prove rec lemma missing mandatory decreases measure."
    | CompilerDiagCode.DecreasesNotWellFounded -> "Decreases measure not provably non-negative and strictly decreasing."
    | CompilerDiagCode.WidthNamedTypeForbidden -> "Width-named numeric type is forbidden in pure NTU."
    | CompilerDiagCode.UnresolvedSrtp -> "Unresolved static member constraint."
    | _ -> $"Compiler diagnostic CCS{code:D4}."

// ============================================================================
// 5. Frozen Checked Snapshot & Multi-File Declaration Index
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
      Uri: string
      FileIndex: int
      LocalNodeId: int
      GlobalNodeId: int
      NameTokIdx: int
      DeclRange: LspRange
      SelectionRange: LspRange
      FormattedType: string
      TypeId: int
      ParentName: string
      IsTopLevel: bool
      IsMutable: bool
      IsErased: bool
      IsLemma: bool
      StartByte: int
      EndByte: int }

type CheckedSnapshot =
    { Uri: string
      DocVersion: int
      Generation: int
      FilePath: string
      FileIndex: int
      FileUris: string[]
      SourceText: string
      SourceBytes: byte[]
      Result: CheckResult
      TypeNames: Dictionary<int, string>
      Diagnostics: LspDiagnostic[]
      Symbols: LspDocumentSymbol[]
      Decls: DeclInfo[]
      AllDecls: DeclInfo[]
      DeclsByGlobalNode: Dictionary<int, DeclInfo>
      DeclsByNameTok: Dictionary<int, DeclInfo> }

let private buildTypeNameMapAll (rev: PhgRevision) (arenas: ParseArena[]) : Dictionary<int, string> =
    let map = Dictionary<int, string>()
    let ts = rev.Types
    let fileCount = min arenas.Length rev.FileCount
    for fi = 0 to fileCount - 1 do
        let a = arenas.[fi]
        let fBase = rev.FileNodeBases.[fi]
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

let private globalNodeSourceSnippet (rev: PhgRevision) (arenas: ParseArena[]) (gId: int) : string =
    if gId < 0 || gId >= rev.SyntaxNodeCount then ""
    else
        let fi = int rev.NodeFile.[gId]
        if fi < 0 || fi >= arenas.Length then ""
        else
            let a = arenas.[fi]
            let loc = rev.SyntaxOrigin.[gId]
            if loc < 0 || loc >= a.NodeCount then ""
            else
                let struct (s, e) = NodeCursor(a, loc).ByteExtent()
                if e > s && s >= 0 && e <= a.Source.Length then
                    let raw = Encoding.UTF8.GetString(a.Source, s, e - s).Trim().Replace("\r\n", " ").Replace("\n", " ")
                    if raw.Length > 100 then raw.Substring(0, 97) + "..." else raw
                else ""

let private globalNodeFileLine (rev: PhgRevision) (arenas: ParseArena[]) (fileNames: string[]) (gId: int) : string =
    if gId < 0 || gId >= rev.SyntaxNodeCount then ""
    else
        let fi = int rev.NodeFile.[gId]
        if fi < 0 || fi >= arenas.Length then ""
        else
            let a = arenas.[fi]
            let loc = rev.SyntaxOrigin.[gId]
            if loc < 0 || loc >= a.NodeCount then ""
            else
                let struct (s, _) = NodeCursor(a, loc).ByteExtent()
                let pos = byteOffsetToLspPosition a (max 0 s)
                let fn = if fi < fileNames.Length then System.IO.Path.GetFileName(fileNames.[fi]) else $"file#{fi}"
                $"{fn}:{pos.Line + 1}"

let private globalBindingName (rev: PhgRevision) (arenas: ParseArena[]) (gId: int) : string =
    if gId < 0 || gId >= rev.SyntaxNodeCount then ""
    else
        let fi = int rev.NodeFile.[gId]
        if fi < 0 || fi >= arenas.Length then ""
        else
            let a = arenas.[fi]
            let loc = rev.SyntaxOrigin.[gId]
            if loc < 0 || loc >= a.NodeCount then ""
            else
                let tok = extractBindingNameTok a loc
                if tok >= 0 && tok < a.TokenCount then a.TokenText(tok) else ""

let private formatRichDiagMessage (res: CheckResult) (typeNames: Dictionary<int, string>) (d: CompilerDiag) : string =
    let rev = res.Revision
    let arenas = res.FileArenas
    let gId =
        if d.FileIndex >= 0 && d.FileIndex < rev.FileCount && d.NodeId >= 0 then
            let candidate = rev.FileNodeBases.[d.FileIndex] + d.NodeId
            if candidate >= 0 && candidate < rev.SyntaxNodeCount then candidate else -1
        else -1
    let snippet = globalNodeSourceSnippet rev arenas gId

    match d.Code with
    | CompilerDiagCode.ContractUnsettled
    | CompilerDiagCode.ContractRefuted ->
        let isRefuted = (d.Code = CompilerDiagCode.ContractRefuted)
        let targetDischarge = if isRefuted then PhgContractDischarge.Refuted else PhgContractDischarge.Unsettled
        let mutable matchedEntry : PhgContractEntry option = None
        let mutable ci = 0
        while ci < rev.Contracts.EntryCount && matchedEntry.IsNone do
            let ce = rev.Contracts.Entries.[ci]
            if ce.ClauseNodeId = gId && ce.Discharge = targetDischarge then
                matchedEntry <- Some ce
            ci <- ci + 1
        match matchedEntry with
        | Some ce ->
            let predText = globalNodeSourceSnippet rev arenas ce.PredNodeId
            let predLoc = globalNodeFileLine rev arenas res.FileNames ce.PredNodeId
            let verdict = if isRefuted then "statically refuted (counterexample exists)" else "could not be discharged statically"
            let locSuffix = if predLoc.Length > 0 then $" ({predLoc})" else ""
            match ce.ClauseKind with
            | PhgContractClauseKind.Require ->
                let calleeName =
                    let nm = globalBindingName rev arenas ce.AuxNodeId
                    if nm.Length > 0 then nm
                    elif snippet.Length > 0 then snippet.Split([| ' '; '(' |], StringSplitOptions.RemoveEmptyEntries) |> Array.tryHead |> Option.defaultValue "callee"
                    else "callee"
                if predText.Length > 0 then
                    $"Precondition of '{calleeName}' {verdict}: requires '{predText}'{locSuffix}. Add a matching 'require' or 'check' before calling."
                else
                    $"Precondition of '{calleeName}' {verdict}{locSuffix}."
            | PhgContractClauseKind.Ensure ->
                if predText.Length > 0 then
                    $"Postcondition {verdict}: ensures '{predText}'{locSuffix}."
                else
                    $"Postcondition {verdict}{locSuffix}."
            | PhgContractClauseKind.Prove ->
                if predText.Length > 0 then
                    $"Proof obligation {verdict}: 'prove {predText}'. Strengthen preconditions or convert to runtime 'check'."
                else
                    $"Proof obligation {verdict}."
            | PhgContractClauseKind.Invariant ->
                if predText.Length > 0 then
                    $"Loop invariant {verdict}: 'invariant {predText}'."
                else
                    $"Loop invariant {verdict}."
            | _ ->
                if predText.Length > 0 then $"{diagMessage d.Code} Predicate: '{predText}'{locSuffix}."
                else diagMessage d.Code
        | None ->
            if snippet.Length > 0 then $"{diagMessage d.Code} At '{snippet}'."
            else diagMessage d.Code
    | CompilerDiagCode.UndefinedIdent ->
        if gId >= 0 && d.FileIndex >= 0 && d.FileIndex < arenas.Length then
            let a = arenas.[d.FileIndex]
            let n = a.Nodes.[d.NodeId]
            let nk = byte (n.Header &&& 0xFF)
            if nk = NodeKind.ExprLongIdent && n.Right >= 2 && rev.RefTarget.[gId] >= 0 && rev.RefTarget.[gId] < rev.SyntaxNodeCount then
                let recvG = rev.RefTarget.[gId]
                let recvTy = formatNtuType rev typeNames rev.NodeType.[recvG]
                let recvText = a.TokenText(a.Extra.[n.Left])
                let memText = a.TokenText(a.Extra.[n.Left + n.Right - 1])
                $"Undefined field or member '{memText}' on '{recvText}' (type '{recvTy}')."
            elif nk = NodeKind.ExprDotGet && n.Left >= 0 && n.Left < a.NodeCount then
                let recvG = rev.FileNodeBases.[d.FileIndex] + n.Left
                let recvTy = if recvG >= 0 && recvG < rev.SyntaxNodeCount then formatNtuType rev typeNames rev.NodeType.[recvG] else "_"
                let memText = if n.Right >= 0 && n.Right < a.TokenCount then a.TokenText(n.Right) else ""
                $"Undefined field or member '{memText}' on expression of type '{recvTy}'."
            elif snippet.Length > 0 then
                $"Undefined value, type, module, or field '{snippet}'."
            else diagMessage d.Code
        elif snippet.Length > 0 then
            $"Undefined value, type, module, or field '{snippet}'."
        else diagMessage d.Code
    | CompilerDiagCode.TypeMismatch
    | CompilerDiagCode.NtuTypeMismatch ->
        if gId >= 0 && snippet.Length > 0 then
            let ty = formatNtuType rev typeNames rev.NodeType.[gId]
            if ty.Length > 0 && ty <> "_" && ty <> "error" then
                $"{diagMessage d.Code} At '{snippet}' (inferred '{ty}')."
            else
                $"{diagMessage d.Code} At '{snippet}'."
        else diagMessage d.Code
    | CompilerDiagCode.ContractUndefinedExpr
    | CompilerDiagCode.ContractImpureExpr
    | CompilerDiagCode.DecreasesNotWellFounded ->
        if snippet.Length > 0 then $"{diagMessage d.Code} At '{snippet}'."
        else diagMessage d.Code
    | _ -> diagMessage d.Code

let private freezeDiagnosticsForFile (res: CheckResult) (typeNames: Dictionary<int, string>) (targetFileIdx: int) : LspDiagnostic[] =
    if res.DiagCount <= 0 then Array.empty
    else
        let out = ResizeArray<LspDiagnostic>(res.DiagCount)
        for i = 0 to res.DiagCount - 1 do
            let d = res.Diagnostics.[i]
            if res.FileArenas.Length <= 1 || d.FileIndex = targetFileIdx then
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
                out.Add
                    { Range = range
                      Severity = sev
                      Code = codeStr
                      Source = "clef"
                      Message = formatRichDiagMessage res typeNames d }
        out.ToArray()

let private nodeFullRange (a: ParseArena) (localId: int) (selRange: LspRange) : LspRange * int * int =
    let struct (sByte, eByte) = NodeCursor(a, localId).ByteExtent()
    if eByte > sByte then
        let r = expandRangeToContain (byteRangeToLspRange a sByte eByte) selRange
        r, sByte, eByte
    else
        selRange, 0, 0

let private buildDeclsAndSymbolsForFile
    (rev: PhgRevision)
    (a: ParseArena)
    (fileIndex: int)
    (fileUri: string)
    (fBase: int)
    (typeNames: Dictionary<int, string>)
    : DeclInfo[] * LspDocumentSymbol[] =
    let decls = ResizeArray<DeclInfo>(32)

    let addDecl (d: DeclInfo) =
        if d.Name.Length > 0 && d.Name <> "_" then
            decls.Add(d)

    let rec collectPatternParams (patId: int) (parentName: string) (isErased: bool) =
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
                          Uri = fileUri
                          FileIndex = fileIndex
                          LocalNodeId = patId
                          GlobalNodeId = fBase + patId
                          NameTokIdx = p.Token
                          DeclRange = sel
                          SelectionRange = sel
                          FormattedType = formatNtuType rev typeNames tyId
                          TypeId = tyId
                          ParentName = parentName
                          IsTopLevel = false
                          IsMutable = false
                          IsErased = isErased
                          IsLemma = false
                          StartByte = t.Start
                          EndByte = t.End }
            | NodeKind.PatParen | NodeKind.PatTyped ->
                collectPatternParams p.Left parentName isErased
            | NodeKind.PatTuple | NodeKind.PatList | NodeKind.PatArray ->
                for i = 0 to p.Right - 1 do
                    collectPatternParams a.Extra.[p.Left + i] parentName isErased
            | NodeKind.PatAs ->
                collectPatternParams p.Left parentName isErased
                collectPatternParams p.Right parentName isErased
            | NodeKind.PatCons ->
                collectPatternParams p.Left parentName isErased
                collectPatternParams p.Right parentName isErased
            | _ -> ()

    let rec collectLocalBindingsInExpr (exprId: int) (parentName: string) (isErased: bool) =
        if exprId >= 0 && exprId < a.NodeCount then
            let n = a.Nodes.[exprId]
            let k = byte (n.Header &&& 0xFF)
            if k = NodeKind.ExprLetOrUse && n.Right >= 2 then
                for i = 0 to n.Right - 2 do
                    let bid = a.Extra.[n.Left + i]
                    collectBindingDecl bid parentName false isErased false |> ignore
                collectLocalBindingsInExpr a.Extra.[n.Left + n.Right - 1] parentName isErased
            elif k = NodeKind.ExprLambda && n.Right >= 2 then
                for i = 0 to n.Right - 2 do
                    collectPatternParams a.Extra.[n.Left + i] parentName isErased
                collectLocalBindingsInExpr a.Extra.[n.Left + n.Right - 1] parentName isErased
            else
                let layout = childLayoutTable.[int k]
                match layout with
                | 0uy -> ()
                | 1uy -> collectLocalBindingsInExpr n.Left parentName isErased
                | 2uy -> collectLocalBindingsInExpr n.Right parentName isErased
                | 3uy ->
                    let fl = byte ((n.Header >>> 8) &&& 0xFF)
                    if k = NodeKind.ExprIndexRange && fl = 1uy && n.Left >= 0 then
                        for i = 0 to n.Right - 1 do
                            collectLocalBindingsInExpr a.Extra.[n.Left + i] parentName isErased
                    else
                        collectLocalBindingsInExpr n.Left parentName isErased
                        collectLocalBindingsInExpr n.Right parentName isErased
                | 4uy ->
                    if n.Left >= 0 then
                        for i = 0 to n.Right - 1 do
                            collectLocalBindingsInExpr a.Extra.[n.Left + i] parentName isErased
                | 5uy ->
                    if n.Left >= 0 && n.Right > 1 then
                        for i = 1 to n.Right - 1 do
                            collectLocalBindingsInExpr a.Extra.[n.Left + i] parentName isErased
                | _ -> ()

    and collectBindingDecl (bid: int) (parentName: string) (isTopLevel: bool) (isErased: bool) (isLemma: bool) : LspDocumentSymbol option =
        if bid < 0 || bid >= a.NodeCount then None
        else
            let bn = a.Nodes.[bid]
            let fl = byte ((bn.Header >>> 8) &&& 0xFF)
            let isMut = (fl &&& 2uy) <> 0uy
            let nameTok = extractBindingNameTok a bid
            let nm = if nameTok >= 0 && nameTok < a.TokenCount then a.TokenText(nameTok) else ""
            let tyId = bindingTypeId rev a fBase bid
            let tyStr = formatNtuType rev typeNames tyId
            let isFunc = rev.Types.KindOf(tyId) = PhgTypeKind.Fun || isLemma
            let gId = fBase + bid
            let erasedFlag =
                isErased ||
                rev.Contracts.IsNamedRequire(gId) ||
                rev.Contracts.IsNamedProve(gId)
            let lemmaFlag = isLemma || rev.Contracts.IsNamedProve(gId)
            if nm.Length > 0 && nm <> "_" then
                let sel = tokenRange a nameTok
                let fullRange, sb, eb = nodeFullRange a bid sel
                addDecl
                    { Name = nm
                      Kind = if isFunc then DeclFun else DeclVal
                      Uri = fileUri
                      FileIndex = fileIndex
                      LocalNodeId = bid
                      GlobalNodeId = gId
                      NameTokIdx = nameTok
                      DeclRange = fullRange
                      SelectionRange = sel
                      FormattedType = tyStr
                      TypeId = tyId
                      ParentName = parentName
                      IsTopLevel = isTopLevel
                      IsMutable = isMut
                      IsErased = erasedFlag
                      IsLemma = lemmaFlag
                      StartByte = sb
                      EndByte = eb }
                if bn.Right >= 1 then
                    let hp = a.Extra.[bn.Left]
                    if hp >= 0 && hp < a.NodeCount then
                        let pn = a.Nodes.[hp]
                        let pk = byte (pn.Header &&& 0xFF)
                        let pfl = byte ((pn.Header >>> 8) &&& 0xFF)
                        if pk = NodeKind.PatLongIdent && (pfl = 1uy || pfl = 2uy) && pn.Right >= 2 then
                            for pi = 1 to pn.Right - 1 do
                                collectPatternParams a.Extra.[pn.Left + pi] nm erasedFlag
                if bn.Right >= 2 then
                    collectLocalBindingsInExpr a.Extra.[bn.Left + 1] nm erasedFlag
                Some
                    { Name = nm
                      Detail = if lemmaFlag then $"lemma : {tyStr}" else tyStr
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
                      Uri = fileUri
                      FileIndex = fileIndex
                      LocalNodeId = tdId
                      GlobalNodeId = fBase + tdId
                      NameTokIdx = nameTok
                      DeclRange = fullRange
                      SelectionRange = sel
                      FormattedType = detail
                      TypeId = tyId
                      ParentName = parentName
                      IsTopLevel = isTopLevel
                      IsMutable = false
                      IsErased = false
                      IsLemma = false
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
                                let rfMut = (byte ((rf.Header >>> 8) &&& 0xFF) &&& 1uy) <> 0uy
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
                                          Uri = fileUri
                                          FileIndex = fileIndex
                                          LocalNodeId = rfId
                                          GlobalNodeId = fBase + rfId
                                          NameTokIdx = fTok
                                          DeclRange = fRange
                                          SelectionRange = fSel
                                          FormattedType = fTyStr
                                          TypeId = fTyId
                                          ParentName = nm
                                          IsTopLevel = false
                                          IsMutable = rfMut
                                          IsErased = false
                                          IsLemma = false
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
                                          Uri = fileUri
                                          FileIndex = fileIndex
                                          LocalNodeId = ucId
                                          GlobalNodeId = fBase + ucId
                                          NameTokIdx = cTok
                                          DeclRange = cRange
                                          SelectionRange = cSel
                                          FormattedType = cTyStr
                                          TypeId = cTyId
                                          ParentName = nm
                                          IsTopLevel = isTopLevel
                                          IsMutable = false
                                          IsErased = false
                                          IsLemma = false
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
                                          Uri = fileUri
                                          FileIndex = fileIndex
                                          LocalNodeId = ecId
                                          GlobalNodeId = fBase + ecId
                                          NameTokIdx = cTok
                                          DeclRange = cRange
                                          SelectionRange = cSel
                                          FormattedType = nm
                                          TypeId = cTyId
                                          ParentName = nm
                                          IsTopLevel = false
                                          IsMutable = false
                                          IsErased = false
                                          IsLemma = false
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
                    match collectBindingDecl bid parentName true false false with
                    | Some sym -> outSyms.Add(sym)
                    | None -> ()
            | NodeKind.RequireDecl ->
                for bi = 0 to dn.Right - 1 do
                    let bid = a.Extra.[dn.Left + bi]
                    match collectBindingDecl bid parentName true true false with
                    | Some sym -> outSyms.Add(sym)
                    | None -> ()
            | NodeKind.ProveDecl ->
                for bi = 0 to dn.Right - 1 do
                    let bid = a.Extra.[dn.Left + bi]
                    match collectBindingDecl bid parentName true true true with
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
                          Uri = fileUri
                          FileIndex = fileIndex
                          LocalNodeId = declId
                          GlobalNodeId = fBase + declId
                          NameTokIdx = sigTok
                          DeclRange = fullRange
                          SelectionRange = sel
                          FormattedType = "signature"
                          TypeId = PrimType.Unit
                          ParentName = parentName
                          IsTopLevel = true
                          IsMutable = false
                          IsErased = false
                          IsLemma = false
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
                          Uri = fileUri
                          FileIndex = fileIndex
                          LocalNodeId = declId
                          GlobalNodeId = fBase + declId
                          NameTokIdx = nameTok
                          DeclRange = fullRange
                          SelectionRange = sel
                          FormattedType = "module"
                          TypeId = PrimType.Unit
                          ParentName = parentName
                          IsTopLevel = true
                          IsMutable = false
                          IsErased = false
                          IsLemma = false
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
                          Uri = fileUri
                          FileIndex = fileIndex
                          LocalNodeId = declId
                          GlobalNodeId = fBase + declId
                          NameTokIdx = nameTok
                          DeclRange = fullRange
                          SelectionRange = sel
                          FormattedType = tyStr
                          TypeId = tyId
                          ParentName = parentName
                          IsTopLevel = true
                          IsMutable = false
                          IsErased = false
                          IsLemma = false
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
                collectLocalBindingsInExpr dn.Left parentName false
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
                                  Uri = fileUri
                                  FileIndex = fileIndex
                                  LocalNodeId = topId
                                  GlobalNodeId = fBase + topId
                                  NameTokIdx = nameTok
                                  DeclRange = fullRange
                                  SelectionRange = sel
                                  FormattedType = if tk = NodeKind.Namespace then "namespace" else "module"
                                  TypeId = PrimType.Unit
                                  ParentName = ""
                                  IsTopLevel = true
                                  IsMutable = false
                                  IsErased = false
                                  IsLemma = false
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

let private buildSnapshotFromResult
    (uri: string)
    (docVersion: int)
    (generation: int)
    (filePath: string)
    (text: string)
    (bytes: byte[])
    (res: CheckResult)
    (fileIndex: int)
    (fileUris: string[])
    : CheckedSnapshot =
    let typeNames = buildTypeNameMapAll res.Revision res.FileArenas
    let diags = freezeDiagnosticsForFile res typeNames fileIndex
    let allDeclsList = ResizeArray<DeclInfo>(64)
    let mutable curDecls = Array.empty<DeclInfo>
    let mutable curSymbols = Array.empty<LspDocumentSymbol>
    let fc = min res.FileArenas.Length res.Revision.FileCount
    for fi = 0 to fc - 1 do
        let a = res.FileArenas.[fi]
        let fBase = res.Revision.FileNodeBases.[fi]
        let fUri =
            if fi = fileIndex then uri
            elif fi < fileUris.Length && fileUris.[fi].Length > 0 then fileUris.[fi]
            elif fi < res.FileNames.Length then filePathToUri res.FileNames.[fi]
            else uri
        let ds, syms = buildDeclsAndSymbolsForFile res.Revision a fi fUri fBase typeNames
        allDeclsList.AddRange(ds)
        if fi = fileIndex then
            curDecls <- ds
            curSymbols <- syms

    let allDecls = allDeclsList.ToArray()
    let byGid = Dictionary<int, DeclInfo>(allDecls.Length)
    for d in allDecls do
        if d.GlobalNodeId >= 0 && not (byGid.ContainsKey(d.GlobalNodeId)) then
            byGid.[d.GlobalNodeId] <- d

    let byTok = Dictionary<int, DeclInfo>(curDecls.Length)
    for d in curDecls do
        if d.NameTokIdx >= 0 && not (byTok.ContainsKey(d.NameTokIdx)) then
            byTok.[d.NameTokIdx] <- d

    { Uri = uri
      DocVersion = docVersion
      Generation = generation
      FilePath = filePath
      FileIndex = fileIndex
      FileUris = fileUris
      SourceText = text
      SourceBytes = bytes
      Result = res
      TypeNames = typeNames
      Diagnostics = diags
      Symbols = curSymbols
      Decls = curDecls
      AllDecls = allDecls
      DeclsByGlobalNode = byGid
      DeclsByNameTok = byTok }

let private buildStandaloneSnapshot (uri: string) (docVersion: int) (generation: int) (text: string) : CheckedSnapshot =
    let filePath = uriToFilePath uri
    let bytes = Encoding.UTF8.GetBytes(text)
    let res = parseAndCheckWithPlatform bytes filePath PlatformProfile.Default64
    buildSnapshotFromResult uri docVersion generation filePath text bytes res 0 [| uri |]

// ============================================================================
// 6. Token & Node Hit-Testing, Hover (with PHG Metadata) & Go-to-Definition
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

let private obligationSiteRange (rev: PhgRevision) (arenas: ParseArena[]) (siteG: int) : (int * LspRange) option =
    if siteG < 0 || siteG >= rev.SyntaxNodeCount then None
    else
        let fi = int rev.NodeFile.[siteG]
        if fi < 0 || fi >= arenas.Length then None
        else
            let a = arenas.[fi]
            let localId = rev.SyntaxOrigin.[siteG]
            if localId >= 0 && localId < a.NodeCount then
                let struct (sb, eb) = NodeCursor(a, localId).ByteExtent()
                if eb > sb then
                    Some (fi, byteRangeToLspRange a sb eb)
                else
                    let t = a.Nodes.[localId].Token
                    if t >= 0 && t < a.TokenCount then Some (fi, tokenRange a t)
                    else Some (fi, { Start = { Line = 0; Character = 0 }; End = { Line = 0; Character = 1 } })
            else None

let private formatPhgMetadataMarkdown (rev: PhgRevision) (arenas: ParseArena[]) (g: int) (hoverLine: int) (fileIndex: int) : string =
    if g < 0 || g >= rev.TotalNodeCount then ""
    else
        let sb = StringBuilder()
        sb.Append("\n\n---\n**PHG Node #").Append(g).Append("**") |> ignore
        let w = formatWidthDetailed rev g
        let rng = formatRangeStr rev g
        let plc = formatPlacement rev g
        let esc = formatEscape rev g
        let dem = formatDemand rev g
        let car = findCarrierForNode rev g
        let reach = Bitset.test rev.Reachable g
        let parts = ResizeArray<string>(8)
        if w.Length > 0 then parts.Add($"Width: `{w}`")
        if rng.Length > 0 then parts.Add($"Range: `{rng}`")
        parts.Add($"Placement: `{plc}`")
        parts.Add($"Escape: `{esc}`")
        parts.Add($"Demand: `{dem}`")
        if car.Length > 0 then parts.Add($"Carrier: `{car}`")
        parts.Add(if reach then "Reachable: `true`" else "Reachable: `false` (dead)")
        sb.Append(" · ").Append(String.Join(" · ", parts)) |> ignore

        let matchedObs = ResizeArray<PhgObligation>()
        for i = 0 to rev.Obligations.Count - 1 do
            let ob = rev.Obligations.Items.[i]
            if ob.SiteNodeId = g then
                matchedObs.Add(ob)
            else
                match obligationSiteRange rev arenas ob.SiteNodeId with
                | Some (fi, r) when fi = fileIndex && r.Start.Line = hoverLine ->
                    matchedObs.Add(ob)
                | _ -> ()

        if matchedObs.Count > 0 then
            sb.Append("\n\n**Obligations:**") |> ignore
            let limit = min 5 matchedObs.Count
            for i = 0 to limit - 1 do
                let ob = matchedObs.[i]
                sb.Append("\n- `").Append(ob.AnchorName).Append("` ")
                  .Append(obligationBadge ob).Append(" — ")
                  .Append(obligationDetail ob) |> ignore
        sb.ToString()

let private formatDeclHover (rev: PhgRevision) (arenas: ParseArena[]) (d: DeclInfo) (hoverNodeG: int) (hoverLine: int) (fileIndex: int) : string =
    let header =
        match d.Kind with
        | DeclVal | DeclFun | DeclParam -> $"val {d.Name} : {d.FormattedType}"
        | DeclType -> $"type {d.Name}"
        | DeclSignature -> $"signature {d.Name}"
        | DeclModule -> $"module {d.Name}"
        | DeclField -> $"field {d.ParentName}.{d.Name} : {d.FormattedType}"
        | DeclUnionCase -> $"case {d.ParentName}.{d.Name} : {d.FormattedType}"
        | DeclEnumCase -> $"enum {d.ParentName}.{d.Name} : {d.FormattedType}"
    let g = if hoverNodeG >= 0 && hoverNodeG < rev.TotalNodeCount then hoverNodeG else d.GlobalNodeId
    let meta = formatPhgMetadataMarkdown rev arenas g hoverLine fileIndex
    $"```clef\n{header}\n```{meta}"

let private resolveHover (snap: CheckedSnapshot) (pos: LspPosition) : LspHover option =
    if snap.FileIndex < 0 || snap.FileIndex >= snap.Result.FileArenas.Length || snap.FileIndex >= snap.Result.Revision.FileCount then None
    else
        let a = snap.Result.FileArenas.[snap.FileIndex]
        let rev = snap.Result.Revision
        let fBase = rev.FileNodeBases.[snap.FileIndex]
        let byteOff = lspPositionToByteOffset a pos
        let tokIdx = findTokenAtByte a byteOff
        if tokIdx < 0 || tokIdx >= a.TokenCount then None
        else
            let tokRange = tokenRange a tokIdx
            let mutable declHit = Unchecked.defaultof<DeclInfo>
            if snap.DeclsByNameTok.TryGetValue(tokIdx, &declHit) then
                Some { ContentsMarkdown = formatDeclHover rev snap.Result.FileArenas declHit declHit.GlobalNodeId pos.Line snap.FileIndex; Range = Some tokRange }
            else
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
                                Some { ContentsMarkdown = formatDeclHover rev snap.Result.FileArenas targetDecl targetDecl.GlobalNodeId pos.Line snap.FileIndex; Range = Some tokRange }
                            | DeclVal | DeclFun | DeclParam | DeclField | DeclUnionCase | DeclEnumCase ->
                                let useTy = rev.NodeType.[g]
                                let useKind = rev.Types.KindOf(useTy)
                                let tyStr =
                                    if useKind <> PhgTypeKind.Unknown && useKind <> PhgTypeKind.Error && useKind <> PhgTypeKind.TypeVar then
                                        formatNtuType rev snap.TypeNames useTy
                                    else
                                        targetDecl.FormattedType
                                let meta = formatPhgMetadataMarkdown rev snap.Result.FileArenas g pos.Line snap.FileIndex
                                Some { ContentsMarkdown = $"```clef\nval {targetDecl.Name} : {tyStr}\n```{meta}"; Range = Some tokRange }
                        else
                            let tyId =
                                let t0 = rev.NodeType.[g]
                                if rev.Types.KindOf(t0) <> PhgTypeKind.Unknown then t0 else rev.NodeType.[refT]
                            let tyStr = formatNtuType rev snap.TypeNames tyId
                            let meta = formatPhgMetadataMarkdown rev snap.Result.FileArenas g pos.Line snap.FileIndex
                            Some { ContentsMarkdown = $"```clef\nval {tokText} : {tyStr}\n```{meta}"; Range = Some tokRange }
                    else
                        let nameMatch =
                            snap.AllDecls
                            |> Array.tryFind (fun d ->
                                d.Name = tokText &&
                                (match k with
                                 | NodeKind.TypeLongIdent -> d.Kind = DeclType
                                 | NodeKind.ExprDotGet | NodeKind.ExprRecordField -> d.Kind = DeclField || d.Kind = DeclVal || d.Kind = DeclFun
                                 | _ -> d.Kind = DeclType || d.Kind = DeclSignature || d.Kind = DeclModule))
                        match nameMatch with
                        | Some d ->
                            Some { ContentsMarkdown = formatDeclHover rev snap.Result.FileArenas d g pos.Line snap.FileIndex; Range = Some tokRange }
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
                                let meta = formatPhgMetadataMarkdown rev snap.Result.FileArenas g pos.Line snap.FileIndex
                                Some { ContentsMarkdown = $"```clef\n{label}\n```{meta}"; Range = Some tokRange }
                            else None

let private resolveDefinition (snap: CheckedSnapshot) (pos: LspPosition) : LspLocation option =
    if snap.FileIndex < 0 || snap.FileIndex >= snap.Result.FileArenas.Length || snap.FileIndex >= snap.Result.Revision.FileCount then None
    else
        let a = snap.Result.FileArenas.[snap.FileIndex]
        let rev = snap.Result.Revision
        let fBase = rev.FileNodeBases.[snap.FileIndex]
        let byteOff = lspPositionToByteOffset a pos
        let tokIdx = findTokenAtByte a byteOff
        if tokIdx < 0 || tokIdx >= a.TokenCount then None
        else
            let mutable declHit = Unchecked.defaultof<DeclInfo>
            if snap.DeclsByNameTok.TryGetValue(tokIdx, &declHit) then
                Some { Uri = declHit.Uri; Range = declHit.SelectionRange }
            else
                let nid = findBestNodeForToken a tokIdx
                if nid < 0 then None
                else
                    let g = fBase + nid
                    let refT = if g >= 0 && g < rev.SyntaxNodeCount then rev.RefTarget.[g] else -1
                    if refT >= 0 && refT < rev.SyntaxNodeCount then
                        let mutable targetDecl = Unchecked.defaultof<DeclInfo>
                        if snap.DeclsByGlobalNode.TryGetValue(refT, &targetDecl) then
                            Some { Uri = targetDecl.Uri; Range = targetDecl.SelectionRange }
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
                                let targetUri =
                                    if fileIdx < snap.FileUris.Length && snap.FileUris.[fileIdx].Length > 0 then snap.FileUris.[fileIdx]
                                    elif fileIdx < snap.Result.FileNames.Length then filePathToUri snap.Result.FileNames.[fileIdx]
                                    else snap.Uri
                                Some { Uri = targetUri; Range = targetRange }
                            else None
                    else
                        let tokText = a.TokenText(tokIdx)
                        let k = byte (a.Nodes.[nid].Header &&& 0xFF)
                        let candidate =
                            snap.AllDecls
                            |> Array.tryFind (fun d ->
                                d.Name = tokText &&
                                (match k with
                                 | NodeKind.TypeLongIdent -> d.Kind = DeclType
                                 | NodeKind.ExprDotGet | NodeKind.ExprRecordField -> d.Kind = DeclField || d.IsTopLevel
                                 | _ -> d.IsTopLevel || (d.FileIndex = snap.FileIndex && d.StartByte <= byteOff)))
                        match candidate with
                        | Some d -> Some { Uri = d.Uri; Range = d.SelectionRange }
                        | None -> None

// ============================================================================
// 7. Semantic Tokens (`textDocument/semanticTokens/full`)
// ============================================================================

let private intrinsicModuleSet =
    HashSet<string>(
        [| "Console"; "Format"; "Parse"; "String"; "Array"; "List"; "Seq"; "Map"; "Set"
           "Option"; "Result"; "Math"; "Bits"; "Convert"; "Crypto"; "DateTime"; "TimeSpan"
           "FnPtr"; "Mmio"; "View"; "ReadOnlyView"; "Arena"; "Region"; "Lazy"; "NativeDefault"
           "Atomic"; "Signal"; "Memo"; "Incremental"; "Effect"; "Store"; "Owner"; "Batch"
           "Untrack"; "Observable"; "Actor"; "Js"; "Hw"; "Gpu"; "Mbs"; "Nss"; "Sys"
           "Environment"; "Platform"; "Contract"; "Frac"; "Neg"; "Clifford" |],
        StringComparer.Ordinal
    )

let private primitiveTypeSet =
    HashSet<string>(
        [| "int"; "uint"; "int8"; "uint8"; "sbyte"; "byte"; "int16"; "uint16"
           "int32"; "uint32"; "int64"; "uint64"; "float"; "float32"; "float64"
           "decimal"; "bool"; "char"; "string"; "unit"; "void"; "option"; "list"
           "seq"; "Result"; "Map"; "Set"; "Async"; "CHandle"; "FnPtr"; "View"
           "ReadOnlyView"; "Arena"; "Signal"; "Incremental"; "Effect"; "Store"
           "Owner"; "Observable"; "Subscription"; "ActorRef"; "ReplyChannel"
           "JsValue"; "JsRef"; "byref"; "inref"; "outref" |],
        StringComparer.Ordinal
    )

[<Struct>]
type private RawSemToken =
    { Line: int
      StartChar: int
      Length: int
      TokenType: int
      Modifiers: int }

let private appendSpanAsSingleLineTokens
    (a: ParseArena)
    (startByte: int)
    (endByte: int)
    (tokType: int)
    (mods: int)
    (acc: ResizeArray<RawSemToken>) =
    let s = max 0 (min startByte a.Source.Length)
    let e = max s (min endByte a.Source.Length)
    if e > s then
        let sp = byteOffsetToLspPosition a s
        let ep = byteOffsetToLspPosition a e
        if sp.Line = ep.Line then
            let len = ep.Character - sp.Character
            if len > 0 then
                acc.Add({ Line = sp.Line; StartChar = sp.Character; Length = len; TokenType = tokType; Modifiers = mods })
        else
            for ln = sp.Line to ep.Line do
                let lStartPos =
                    if ln = sp.Line then sp
                    else { Line = ln; Character = 0 }
                let lEndPos =
                    if ln = ep.Line then ep
                    else lineEndPosition a ln
                let len = lEndPos.Character - lStartPos.Character
                if len > 0 then
                    acc.Add({ Line = ln; StartChar = lStartPos.Character; Length = len; TokenType = tokType; Modifiers = mods })

let private collectCommentTokens (a: ParseArena) (acc: ResizeArray<RawSemToken>) =
    let src = a.Source
    let n = src.Length
    let mutable i = 0
    while i < n do
        let b = src.[i]
        if b = byte '"' then
            // Skip string literal (triple or normal)
            if i + 2 < n && src.[i + 1] = byte '"' && src.[i + 2] = byte '"' then
                i <- i + 3
                while i + 2 < n && not (src.[i] = byte '"' && src.[i + 1] = byte '"' && src.[i + 2] = byte '"') do
                    i <- i + 1
                i <- min n (i + 3)
            else
                i <- i + 1
                while i < n && src.[i] <> byte '"' do
                    if src.[i] = byte '\\' then i <- i + 2
                    else i <- i + 1
                i <- min n (i + 1)
        elif b = byte '/' && i + 1 < n && src.[i + 1] = byte '/' then
            let s = i
            while i < n && src.[i] <> byte '\n' && src.[i] <> byte '\r' do
                i <- i + 1
            appendSpanAsSingleLineTokens a s i SemanticTokenType.Comment SemanticTokenMod.None acc
        elif b = byte '(' && i + 1 < n && src.[i + 1] = byte '*' then
            let s = i
            i <- i + 2
            let mutable depth = 1
            while i < n && depth > 0 do
                if src.[i] = byte '(' && i + 1 < n && src.[i + 1] = byte '*' then
                    depth <- depth + 1
                    i <- i + 2
                elif src.[i] = byte '*' && i + 1 < n && src.[i + 1] = byte ')' then
                    depth <- depth - 1
                    i <- i + 2
                else
                    i <- i + 1
            appendSpanAsSingleLineTokens a s i SemanticTokenType.Comment SemanticTokenMod.None acc
        else
            i <- i + 1

let private declToSemType (d: DeclInfo) : int =
    match d.Kind with
    | DeclModule ->
        if d.FormattedType = "namespace" then SemanticTokenType.Namespace
        else SemanticTokenType.Module
    | DeclSignature -> SemanticTokenType.Interface
    | DeclType ->
        match d.FormattedType with
        | "record" -> SemanticTokenType.Struct
        | "union" | "enum" -> SemanticTokenType.Enum
        | _ -> SemanticTokenType.Type
    | DeclFun -> SemanticTokenType.Function
    | DeclParam -> SemanticTokenType.Parameter
    | DeclVal -> SemanticTokenType.Variable
    | DeclField -> SemanticTokenType.Property
    | DeclUnionCase | DeclEnumCase -> SemanticTokenType.EnumMember

let private resolveSemanticTokens (snap: CheckedSnapshot) : int[] =
    if snap.FileIndex < 0 || snap.FileIndex >= snap.Result.FileArenas.Length || snap.FileIndex >= snap.Result.Revision.FileCount then
        Array.empty
    else
        let a = snap.Result.FileArenas.[snap.FileIndex]
        let rev = snap.Result.Revision
        let fBase = rev.FileNodeBases.[snap.FileIndex]
        let raw = ResizeArray<RawSemToken>(a.TokenCount + 16)

        // 1. Collect comment spans
        collectCommentTokens a raw

        // 2. Build a fast map from tokIdx -> best local nodeId for O(N) classification
        let tokToNode = Array.create a.TokenCount -1
        let tokToPrio = Array.create a.TokenCount -1
        for nid = 0 to a.NodeCount - 1 do
            let n = a.Nodes.[nid]
            let k = byte (n.Header &&& 0xFF)
            let prio = nodePriority k
            let registerTok tIdx =
                if tIdx >= 0 && tIdx < a.TokenCount && prio >= tokToPrio.[tIdx] then
                    tokToNode.[tIdx] <- nid
                    tokToPrio.[tIdx] <- prio
            registerTok n.Token
            match k with
            | NodeKind.ExprLongIdent | NodeKind.TypeLongIdent | NodeKind.Open | NodeKind.MemberOpen | NodeKind.SigOpen ->
                if n.Left >= 0 then
                    for j = 0 to n.Right - 1 do
                        registerTok a.Extra.[n.Left + j]
            | NodeKind.ExprDotGet -> registerTok n.Right
            | NodeKind.NestedModule | NodeKind.SignatureDecl | NodeKind.RecordField | NodeKind.UnionCase | NodeKind.EnumCase | NodeKind.ValDecl ->
                registerTok (int ((uint32 n.Header) >>> 16))
            | _ -> ()

        let hasAnyReachable = Bitset.popCount rev.Reachable rev.TotalNodeCount > 0

        let declModifiers (d: DeclInfo) (isDeclSite: bool) : int =
            let mutable m = if isDeclSite then SemanticTokenMod.Declaration else SemanticTokenMod.None
            if d.IsMutable then m <- m ||| SemanticTokenMod.Mutable
            elif d.Kind = DeclVal || d.Kind = DeclParam then m <- m ||| SemanticTokenMod.Readonly
            if d.IsErased || rev.Contracts.IsNamedRequire(d.GlobalNodeId) || rev.Contracts.IsNamedProve(d.GlobalNodeId) then
                m <- m ||| SemanticTokenMod.Erased
            if hasAnyReachable && d.GlobalNodeId >= 0 && d.GlobalNodeId < rev.TotalNodeCount && not (Bitset.test rev.Reachable d.GlobalNodeId) then
                if d.Kind = DeclFun || d.Kind = DeclVal then
                    m <- m ||| SemanticTokenMod.Dead
            m

        // 3. Walk ParseArena.Tokens
        for ti = 0 to a.TokenCount - 1 do
            let t = a.Tokens.[ti]
            if t.Kind <> TokKind.Eof && t.Length > 0 then
                let mutable emitted = false
                let emit ty mods =
                    appendSpanAsSingleLineTokens a t.Start t.End ty mods raw
                    emitted <- true
                match t.Kind with
                | TokKind.KwRequire
                | TokKind.KwEnsure
                | TokKind.KwProve
                | TokKind.KwInvariant
                | TokKind.KwDecreases ->
                    emit SemanticTokenType.ClefContract SemanticTokenMod.Erased
                | TokKind.KwCheck ->
                    let nid = tokToNode.[ti]
                    let isElided =
                        nid >= 0 && rev.Contracts.IsCheckElided(fBase + nid)
                    let mods = if isElided then SemanticTokenMod.Erased else SemanticTokenMod.None
                    emit SemanticTokenType.ClefContract mods
                | k when (k >= TokKind.KwAbstract && k <= TokKind.KwConstraint) || k = TokKind.KeywordString || k = TokKind.HashDirective ->
                    emit SemanticTokenType.Keyword SemanticTokenMod.None
                | TokKind.Int | TokKind.Float ->
                    emit SemanticTokenType.Number SemanticTokenMod.None
                | TokKind.String | TokKind.Char | TokKind.ByteArray
                | TokKind.InterpStart | TokKind.InterpPart | TokKind.InterpEnd | TokKind.InterpFull ->
                    emit SemanticTokenType.String SemanticTokenMod.None
                | k when (k >= TokKind.OpOr && k <= TokKind.OpDynamic) ->
                    emit SemanticTokenType.Operator SemanticTokenMod.None
                | TokKind.Plus | TokKind.Minus | TokKind.Star | TokKind.Equals
                | TokKind.Less | TokKind.Greater | TokKind.AmpAmp | TokKind.BarBar
                | TokKind.RArrow | TokKind.LArrow | TokKind.ColonColon | TokKind.ColonEquals
                | TokKind.ColonGreater | TokKind.ColonQMark | TokKind.ColonQMarkGreater
                | TokKind.QMarkQMark | TokKind.Caret ->
                    emit SemanticTokenType.Operator SemanticTokenMod.None
                | TokKind.TypeVar ->
                    emit SemanticTokenType.Type SemanticTokenMod.None
                | TokKind.Ident ->
                    let mutable d = Unchecked.defaultof<DeclInfo>
                    if snap.DeclsByNameTok.TryGetValue(ti, &d) then
                        emit (declToSemType d) (declModifiers d true)
                    else
                        let nid = tokToNode.[ti]
                        let tokText = a.TokenText(ti)
                        if nid >= 0 then
                            let g = fBase + nid
                            let refT = if g >= 0 && g < rev.SyntaxNodeCount then rev.RefTarget.[g] else -1
                            let mutable targetDecl = Unchecked.defaultof<DeclInfo>
                            if refT >= 0 && snap.DeclsByGlobalNode.TryGetValue(refT, &targetDecl) then
                                emit (declToSemType targetDecl) (declModifiers targetDecl false)
                            elif intrinsicModuleSet.Contains(tokText) then
                                emit SemanticTokenType.Module SemanticTokenMod.DefaultLibrary
                            elif primitiveTypeSet.Contains(tokText) then
                                emit SemanticTokenType.Type SemanticTokenMod.DefaultLibrary
                            else
                                let nk = byte (a.Nodes.[nid].Header &&& 0xFF)
                                if nk = NodeKind.TypeLongIdent then
                                    emit SemanticTokenType.Type SemanticTokenMod.None
                                elif nk = NodeKind.ExprDotGet && a.Nodes.[nid].Right = ti then
                                    let isFun = g >= 0 && g < rev.SyntaxNodeCount && rev.Types.KindOf(rev.NodeType.[g]) = PhgTypeKind.Fun
                                    emit (if isFun then SemanticTokenType.Function else SemanticTokenType.Property) SemanticTokenMod.None
                                else
                                    let isFun = g >= 0 && g < rev.SyntaxNodeCount && rev.Types.KindOf(rev.NodeType.[g]) = PhgTypeKind.Fun
                                    emit (if isFun then SemanticTokenType.Function else SemanticTokenType.Variable) SemanticTokenMod.None
                        elif intrinsicModuleSet.Contains(tokText) then
                            emit SemanticTokenType.Module SemanticTokenMod.DefaultLibrary
                        elif primitiveTypeSet.Contains(tokText) then
                            emit SemanticTokenType.Type SemanticTokenMod.DefaultLibrary
                | _ -> ()
                ignore emitted

        // 4. Sort strictly monotonically by (Line, StartChar) and delta-encode 5-int tuples
        raw.Sort(fun x y ->
            let c = compare x.Line y.Line
            if c <> 0 then c else compare x.StartChar y.StartChar)

        let out = ResizeArray<int>(raw.Count * 5)
        let mutable prevLine = 0
        let mutable prevChar = 0
        let mutable lastEndLine = -1
        let mutable lastEndChar = -1

        for tok in raw do
            let overlapsPrev =
                tok.Line = lastEndLine && tok.StartChar < lastEndChar
            if tok.Length > 0 && tok.Line >= prevLine && not overlapsPrev then
                let deltaLine = tok.Line - prevLine
                let deltaStart =
                    if deltaLine = 0 then tok.StartChar - prevChar
                    else tok.StartChar
                if deltaLine >= 0 && deltaStart >= 0 then
                    out.Add(deltaLine)
                    out.Add(deltaStart)
                    out.Add(tok.Length)
                    out.Add(tok.TokenType)
                    out.Add(tok.Modifiers)
                    prevLine <- tok.Line
                    prevChar <- tok.StartChar
                    lastEndLine <- tok.Line
                    lastEndChar <- tok.StartChar + tok.Length

        out.ToArray()

// ============================================================================
// 8. Inlay Hints (`textDocument/inlayHint`)
// ============================================================================

let private resolveInlayHints (snap: CheckedSnapshot) (reqRange: LspRange) : LspInlayHint[] =
    if snap.FileIndex < 0 || snap.FileIndex >= snap.Result.FileArenas.Length || snap.FileIndex >= snap.Result.Revision.FileCount then
        Array.empty
    else
        let a = snap.Result.FileArenas.[snap.FileIndex]
        let rev = snap.Result.Revision
        let hints = ResizeArray<LspInlayHint>(32)

        // 1. Bindings / functions / parameters: settled width, [lo..hi] range, callable carrier
        //    Skip parameters that already have an explicit `: Type` annotation (`PatTyped` parent)
        //    so we never inject `: u64` right in front of `: int`.
        for d in snap.Decls do
            if (d.Kind = DeclVal || d.Kind = DeclFun || d.Kind = DeclParam) && rangesOverlap d.SelectionRange reqRange then
                let g = d.GlobalNodeId
                let isExplicitlyTypedParam =
                    d.Kind = DeclParam
                    && g >= 0 && g < rev.SyntaxNodeCount
                    && rev.Parent.[g] >= 0 && rev.Parent.[g] < rev.SyntaxNodeCount
                    && rev.NodeKind.[rev.Parent.[g]] = NodeKind.PatTyped
                if not isExplicitlyTypedParam then
                    let w = formatWidthShort rev g
                    let rng = formatRangeStr rev g
                    let car = if d.Kind = DeclFun then findCarrierForNode rev g else ""
                    let parts = ResizeArray<string>(3)
                    if w.Length > 0 then parts.Add($": {w}")
                    elif d.Kind = DeclFun && d.FormattedType.Length > 0 && d.FormattedType.Length <= 32 && d.FormattedType <> "_" then
                        parts.Add($": {d.FormattedType}")
                    if rng.Length > 0 then parts.Add(rng)
                    if car.Length > 0 then parts.Add(car)
                    if parts.Count > 0 then
                        let label = " " + String.Join(" ", parts)
                        let tip =
                            $"PHG `{d.Name}` · type `{d.FormattedType}`"
                            + (if w.Length > 0 then $" · width `{w}`" else "")
                            + (if rng.Length > 0 then $" · range `{rng}`" else "")
                            + (if car.Length > 0 then $" · carrier `{car}`" else "")
                        hints.Add
                            { Position = d.SelectionRange.End
                              Label = label
                              Kind = InlayHintKind.Type
                              PaddingLeft = false
                              PaddingRight = true
                              Tooltip = Some tip }

        // Note: Obligation badges (`✓ elided`, `⚡ check`, `⚡ pending`, `✗ violated`) are emitted
        // once per line via `clef/gutter` (`inlineHint`) so they never duplicate at end-of-line.
        hints.ToArray()

// ============================================================================
// 9. CodeLens (`textDocument/codeLens`)
// ============================================================================

let private resolveCodeLenses (snap: CheckedSnapshot) : LspCodeLens[] =
    if snap.FileIndex < 0 || snap.FileIndex >= snap.Result.FileArenas.Length || snap.FileIndex >= snap.Result.Revision.FileCount then
        Array.empty
    else
        let rev = snap.Result.Revision
        let lenses = ResizeArray<LspCodeLens>(16)

        // Precompute obligation lines for this file
        let fileObs = ResizeArray<int * PhgObligation>()
        for i = 0 to rev.Obligations.Count - 1 do
            let ob = rev.Obligations.Items.[i]
            match obligationSiteRange rev snap.Result.FileArenas ob.SiteNodeId with
            | Some (fi, r) when fi = snap.FileIndex -> fileObs.Add((r.Start.Line, ob))
            | _ -> ()

        for d in snap.Decls do
            if d.IsTopLevel && (d.Kind = DeclFun || d.Kind = DeclModule || d.IsLemma) then
                let sLine = d.DeclRange.Start.Line
                let eLine = d.DeclRange.End.Line
                let mutable proved = 0
                let mutable pending = 0
                let mutable violated = 0
                for (obLine, ob) in fileObs do
                    if obLine >= sLine && obLine <= eLine then
                        match ob.Status with
                        | PhgObligationStatus.DischargedStatically
                        | PhgObligationStatus.DischargedBySolver -> proved <- proved + 1
                        | PhgObligationStatus.PendingSolver -> pending <- pending + 1
                        | _ -> violated <- violated + 1

                let parts = ResizeArray<string>(5)
                if d.IsLemma then parts.Add("◆ lemma (erased)")
                if proved > 0 then parts.Add($"✓ {proved} proved")
                if pending > 0 then parts.Add($"⚡ {pending} check")
                if violated > 0 then parts.Add($"✗ {violated} violated")

                let w = formatWidthShort rev d.GlobalNodeId
                if w.Length > 0 then parts.Add(w)
                let car = if d.Kind = DeclFun then findCarrierForNode rev d.GlobalNodeId else ""
                if car.Length > 0 then parts.Add(car)

                if parts.Count = 0 then
                    if d.Kind = DeclModule then parts.Add("PHG · module")
                    else parts.Add($"PHG · {d.FormattedType}")

                let title = String.Join(" · ", parts)
                let lensRange =
                    { Start = { Line = d.SelectionRange.Start.Line; Character = 0 }
                      End = { Line = d.SelectionRange.Start.Line; Character = 0 } }
                lenses.Add
                    { Range = lensRange
                      Command =
                        Some
                            { Title = title
                              Command = "clef.openWorkbenchForNode"
                              Arguments =
                                [| ArgString snap.Uri
                                   ArgInt d.GlobalNodeId
                                   ArgInt d.SelectionRange.Start.Line |] } }

        lenses.ToArray()

// ============================================================================
// 10. Code Actions (`textDocument/codeAction`)
// ============================================================================

let private findProveTokenOnRange (a: ParseArena) (reqRange: LspRange) : LspRange option =
    let mutable found : LspRange option = None
    let mutable i = 0
    while i < a.TokenCount && found.IsNone do
        let t = a.Tokens.[i]
        if t.Kind = TokKind.KwProve then
            let r = tokenRange a i
            if linesOverlap r reqRange then
                found <- Some r
        i <- i + 1
    found

let private resolveCodeActions (snap: CheckedSnapshot) (reqRange: LspRange) : LspCodeAction[] =
    if snap.FileIndex < 0 || snap.FileIndex >= snap.Result.FileArenas.Length || snap.FileIndex >= snap.Result.Revision.FileCount then
        Array.empty
    else
        let a = snap.Result.FileArenas.[snap.FileIndex]
        let rev = snap.Result.Revision
        let actions = ResizeArray<LspCodeAction>(8)
        let mutable workbenchTarget : (int * int) option = None
        let mutable addedProveToCheck = false

        // 1. Inspect obligations overlapping the requested range
        for i = 0 to rev.Obligations.Count - 1 do
            let ob = rev.Obligations.Items.[i]
            match obligationSiteRange rev snap.Result.FileArenas ob.SiteNodeId with
            | Some (fi, r) when fi = snap.FileIndex && linesOverlap r reqRange ->
                if workbenchTarget.IsNone then
                    workbenchTarget <- Some (ob.SiteNodeId, r.Start.Line)

                let isActionable =
                    ob.Status = PhgObligationStatus.Violated || ob.Status = PhgObligationStatus.PendingSolver

                match ob.Kind with
                | PhgObligationKind.DivisorNonZero when isActionable ->
                    let localId = rev.SyntaxOrigin.[ob.SiteNodeId]
                    let rhsText =
                        if localId >= 0 && localId < a.NodeCount then
                            let n = a.Nodes.[localId]
                            let t = nodeSourceText a n.Right
                            if t.Length > 0 then t else "divisor"
                        else "divisor"
                    let insertLine = r.Start.Line
                    let indent = lineIndentString a insertLine
                    let insertPos = { Line = insertLine; Character = 0 }
                    actions.Add
                        { Title = $"Insert guard: require ({rhsText} <> 0)"
                          Kind = "quickfix"
                          IsPreferred = true
                          Edit = Some (snap.Uri, [| { Range = { Start = insertPos; End = insertPos }; NewText = $"{indent}require ({rhsText} <> 0)\n" } |])
                          Command = None }

                | PhgObligationKind.ArrayIndexBounds when isActionable ->
                    let mutable idxText = ""
                    let mutable oi = 0
                    while oi < rev.Regions.OpCount && idxText.Length = 0 do
                        let cop = rev.Regions.Ops.[oi]
                        if cop.SiteNodeId = ob.SiteNodeId && cop.CallbackOrIndexNodeId >= 0 && cop.CallbackOrIndexNodeId < rev.SyntaxNodeCount then
                            let idxLoc = rev.SyntaxOrigin.[cop.CallbackOrIndexNodeId]
                            idxText <- nodeSourceText a idxLoc
                        oi <- oi + 1
                    if idxText.Length = 0 then
                        let localId = rev.SyntaxOrigin.[ob.SiteNodeId]
                        if localId >= 0 && localId < a.NodeCount then
                            idxText <- nodeSourceText a a.Nodes.[localId].Right
                    if idxText.Length = 0 then idxText <- "i"
                    let insertLine = r.Start.Line
                    let indent = lineIndentString a insertLine
                    let insertPos = { Line = insertLine; Character = 0 }
                    actions.Add
                        { Title = $"Insert bounds guard: require ({idxText} >= 0)"
                          Kind = "quickfix"
                          IsPreferred = true
                          Edit = Some (snap.Uri, [| { Range = { Start = insertPos; End = insertPos }; NewText = $"{indent}require ({idxText} >= 0)\n" } |])
                          Command = None }

                | PhgObligationKind.ContractCheck ->
                    if not addedProveToCheck then
                        match findProveTokenOnRange a r with
                        | Some proveRange ->
                            addedProveToCheck <- true
                            actions.Add
                                { Title = "Convert prove to runtime check"
                                  Kind = "quickfix"
                                  IsPreferred = true
                                  Edit = Some (snap.Uri, [| { Range = proveRange; NewText = "check" } |])
                                  Command = None }
                        | None -> ()
                | _ -> ()
            | _ -> ()

        // 2. Also offer prove -> check whenever cursor is directly on a `prove` clause
        if not addedProveToCheck then
            match findProveTokenOnRange a reqRange with
            | Some proveRange ->
                addedProveToCheck <- true
                actions.Add
                    { Title = "Convert prove to runtime check"
                      Kind = "quickfix"
                      IsPreferred = false
                      Edit = Some (snap.Uri, [| { Range = proveRange; NewText = "check" } |])
                      Command = None }
            | None -> ()

        // 2b. Unsettled call-site `require` precondition quick fixes (`Insert require` / `Insert check`)
        let seenReqPreds = HashSet<string>(StringComparer.Ordinal)
        for ci = 0 to rev.Contracts.EntryCount - 1 do
            let ce = rev.Contracts.Entries.[ci]
            if ce.ClauseKind = PhgContractClauseKind.Require && ce.Discharge = PhgContractDischarge.Unsettled then
                match obligationSiteRange rev snap.Result.FileArenas ce.ClauseNodeId with
                | Some (fi, r) when fi = snap.FileIndex && linesOverlap r reqRange ->
                    let predText = globalNodeSourceSnippet rev snap.Result.FileArenas ce.PredNodeId
                    if predText.Length > 0 && seenReqPreds.Add(predText) then
                        let insertLine = r.Start.Line
                        let indent = lineIndentString a insertLine
                        let insertPos = { Line = insertLine; Character = 0 }
                        actions.Add
                            { Title = $"Insert precondition: require ({predText})"
                              Kind = "quickfix"
                              IsPreferred = true
                              Edit = Some (snap.Uri, [| { Range = { Start = insertPos; End = insertPos }; NewText = $"{indent}require ({predText})\n" } |])
                              Command = None }
                        actions.Add
                            { Title = $"Insert runtime guard: check ({predText})"
                              Kind = "quickfix"
                              IsPreferred = false
                              Edit = Some (snap.Uri, [| { Range = { Start = insertPos; End = insertPos }; NewText = $"{indent}check ({predText})\n" } |])
                              Command = None }
                | _ -> ()

        // 3. Find enclosing function/lemma/module for Workbench inspection action
        if workbenchTarget.IsNone then
            let declOpt =
                snap.Decls
                |> Array.tryFind (fun d -> (d.Kind = DeclFun || d.Kind = DeclVal || d.IsLemma) && linesOverlap d.DeclRange reqRange)
            match declOpt with
            | Some d -> workbenchTarget <- Some (d.GlobalNodeId, d.SelectionRange.Start.Line)
            | None -> ()

        match workbenchTarget with
        | Some (nodeId, line) ->
            actions.Add
                { Title = "Inspect in Clef Hypergraph Workbench"
                  Kind = "source"
                  IsPreferred = false
                  Edit = None
                  Command =
                    Some
                        { Title = "Inspect in Clef Hypergraph Workbench"
                          Command = "clef.openWorkbenchForNode"
                          Arguments = [| ArgString snap.Uri; ArgInt nodeId; ArgInt line |] } }
        | None -> ()

        actions.ToArray()

// ============================================================================
// 11. Completion Engine (Cross-File Symbols + Intrinsics + Contract Keywords)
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
       "Platform", "Target platform predicates"
       "Contract", "RFC 0004 erasable contract helpers (`Contract.old`)" |]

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
    | "Contract" ->
        [| "old", "'a -> 'a", "Refer to the pre-state value of a binding inside an `ensure` postcondition." |]
    | _ -> Array.empty

let private contractKeywords : (string * string * string)[] =
    [| "require", "RFC 0004 erasable precondition", "```clef\nrequire (x > 0)\n```\nStatic precondition discharged at call sites and erased in MLIR."
       "ensure", "RFC 0004 erasable postcondition", "```clef\nensure (fun r -> r >= 0)\n```\nStatic postcondition verified on function exit and erased in MLIR."
       "prove", "RFC 0004 static proof / lemma", "```clef\nprove (a + b = b + a)\n```\nErased proof obligation or reusable lemma verified statically."
       "check", "RFC 0004 elidable runtime guard", "```clef\ncheck (i < arr.Length) else Error \"oob\"\n```\nRuntime check automatically elided in MLIR when statically proved."
       "invariant", "RFC 0004 loop/type invariant", "```clef\ninvariant (acc >= 0)\n```\nInductive loop or data invariant discharged statically."
       "decreases", "RFC 0004 termination measure", "```clef\ndecreases n\n```\nWell-founded non-negative termination measure for `prove rec` / loops." |]

let private clefKeywords : string[] =
    [| "let"; "rec"; "in"; "fun"; "function"; "match"; "with"
       "if"; "then"; "elif"; "else"; "type"; "module"
       "open"; "signature"; "val"; "do"; "for"; "to"
       "while"; "mutable"; "of"; "and"; "as"; "when"; "true"; "false"
       "inline"; "struct"; "private"; "internal"; "public"; "member"; "static"
       "yield"; "return"; "use"; "lazy"; "eager"; "assert"; "begin"; "end" |]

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
        if snap.FileIndex >= 0 && snap.FileIndex < snap.Result.FileArenas.Length then
            lspPositionToByteOffset snap.Result.FileArenas.[snap.FileIndex] pos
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
        for (nm, ty, doc) in intrinsicMembers qual do
            addItem nm CompletionItemKind.Function ty (Some doc)
        for d in snap.AllDecls do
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
        match snap.AllDecls |> Array.tryFind (fun d -> d.Name = qual && (d.Kind = DeclVal || d.Kind = DeclParam)) with
        | Some vDecl ->
            let rev = snap.Result.Revision
            let r = rev.Types.Find(vDecl.TypeId)
            if rev.Types.Kinds.[r] = PhgTypeKind.Record then
                let mutable recName = ""
                if snap.TypeNames.TryGetValue(rev.Types.Data0.[r], &recName) then
                    for d in snap.AllDecls do
                        if d.Kind = DeclField && d.ParentName = recName then
                            addItem d.Name CompletionItemKind.Field d.FormattedType None
        | None -> ()
    | None ->
        // 1. Current-file local & top-level declarations + cross-file top-level declarations from owning `.fidproj`
        for d in snap.AllDecls do
            let isVisible =
                if d.FileIndex = snap.FileIndex then
                    d.IsTopLevel || d.Kind = DeclType || d.Kind = DeclSignature || d.Kind = DeclModule || d.StartByte <= byteOff
                else
                    d.IsTopLevel || d.Kind = DeclType || d.Kind = DeclSignature || d.Kind = DeclModule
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
                let docOpt =
                    if d.FileIndex <> snap.FileIndex then
                        Some $"Defined in `{Path.GetFileName(uriToFilePath d.Uri)}`"
                    else None
                addItem d.Name ck d.FormattedType docOpt

        // 2. RFC 0004 contract keywords with rich documentation
        for (kw, detail, doc) in contractKeywords do
            addItem kw CompletionItemKind.Keyword detail (Some doc)

        // 3. Clef intrinsic modules
        for (modName, doc) in intrinsicModules do
            addItem modName CompletionItemKind.Module "Clef intrinsic module" (Some doc)

        // 4. Clef keywords
        for kw in clefKeywords do
            addItem kw CompletionItemKind.Keyword "keyword" None

    items.ToArray()

// ============================================================================
// 12. Custom `clef/*` Projection Engines (Obligations, Gutter, Hypergraph)
// ============================================================================

let private findEnclosingDeclName (decls: DeclInfo[]) (fileIndex: int) (line: int) : string =
    let mutable bestName = ""
    let mutable bestSpan = Int32.MaxValue
    for d in decls do
        if d.FileIndex = fileIndex && (d.Kind = DeclFun || d.Kind = DeclVal || d.Kind = DeclModule || d.IsLemma) then
            if line >= d.DeclRange.Start.Line && line <= d.DeclRange.End.Line then
                let span = d.DeclRange.End.Line - d.DeclRange.Start.Line
                if span < bestSpan then
                    bestSpan <- span
                    bestName <- d.Name
    if bestName.Length > 0 then bestName else "<top-level>"

let private collectObligationsFromCheckResult
    (res: CheckResult)
    (fileUris: string[])
    (decls: DeclInfo[])
    (filterFileIdxOpt: int option)
    (itemsOut: ResizeArray<ObligationItem>) =
    let rev = res.Revision
    for i = 0 to rev.Obligations.Count - 1 do
        let ob = rev.Obligations.Items.[i]
        match obligationSiteRange rev res.FileArenas ob.SiteNodeId with
        | Some (fi, r) ->
            let keep =
                match filterFileIdxOpt with
                | Some targetFi -> fi = targetFi
                | None -> true
            if keep then
                let u =
                    if fi >= 0 && fi < fileUris.Length && fileUris.[fi].Length > 0 then fileUris.[fi]
                    elif fi >= 0 && fi < res.FileNames.Length then filePathToUri res.FileNames.[fi]
                    else ""
                let siteName = findEnclosingDeclName decls fi r.Start.Line
                itemsOut.Add
                    { Id = ob.Id
                      Anchor = ob.AnchorName
                      Uri = u
                      Line = r.Start.Line
                      Character = r.Start.Character
                      EndLine = r.End.Line
                      EndCharacter = r.End.Character
                      SiteNodeId = ob.SiteNodeId
                      SiteName = siteName
                      Kind = PhgObligationKind.name ob.Kind
                      Status = obligationStatusKey ob.Status
                      Logic = PhgSmtEmitter.selectLogic ob
                      LoBound = ob.LoBound
                      HiBound = ob.HiBound
                      HasBounds = ob.LoBound <= ob.HiBound
                      AuxBits = ob.AuxBits
                      CanonicalKey = PhgSmtEmitter.canonicalObligationKey ob
                      Detail = obligationDetail ob
                      Elided = ob.IsDischarged }
        | None ->
            if filterFileIdxOpt.IsNone then
                itemsOut.Add
                    { Id = ob.Id
                      Anchor = ob.AnchorName
                      Uri = if fileUris.Length > 0 then fileUris.[0] else ""
                      Line = 0
                      Character = 0
                      EndLine = 0
                      EndCharacter = 0
                      SiteNodeId = ob.SiteNodeId
                      SiteName = "<top-level>"
                      Kind = PhgObligationKind.name ob.Kind
                      Status = obligationStatusKey ob.Status
                      Logic = PhgSmtEmitter.selectLogic ob
                      LoBound = ob.LoBound
                      HiBound = ob.HiBound
                      HasBounds = ob.LoBound <= ob.HiBound
                      AuxBits = ob.AuxBits
                      CanonicalKey = PhgSmtEmitter.canonicalObligationKey ob
                      Detail = obligationDetail ob
                      Elided = ob.IsDischarged }

let private summarizeObligations (items: ObligationItem[]) : ObligationsSummary =
    let mutable staticP = 0
    let mutable solverP = 0
    let mutable pend = 0
    let mutable viol = 0
    for it in items do
        match it.Status with
        | "static" -> staticP <- staticP + 1
        | "solver" -> solverP <- solverP + 1
        | "pending" -> pend <- pend + 1
        | _ -> viol <- viol + 1
    { Total = items.Length
      StaticProved = staticP
      SolverProved = solverP
      Pending = pend
      Violated = viol
      ElidedInMlir = staticP + solverP }

let private gutterPriority (kind: string) : int =
    match kind with
    | "violated" -> 100
    | "pending" -> 80
    | "solver" -> 60
    | "proved" -> 50
    | "lemma" -> 40
    | "region" -> 30
    | _ -> 10

let private buildGutterForSnapshot (snap: CheckedSnapshot) : GutterPayload =
    if snap.FileIndex < 0 || snap.FileIndex >= snap.Result.FileArenas.Length || snap.FileIndex >= snap.Result.Revision.FileCount then
        { Uri = snap.Uri; Generation = snap.Generation; Markers = Array.empty }
    else
        let rev = snap.Result.Revision
        let byLine = Dictionary<int, GutterMarker>()
        let setMarker (m: GutterMarker) =
            let mutable cur = Unchecked.defaultof<GutterMarker>
            if not (byLine.TryGetValue(m.Line, &cur)) || gutterPriority m.Kind > gutterPriority cur.Kind then
                byLine.[m.Line] <- m

        // 1. Obligations in this file (skip synthetic file-root / type-decl RegionLifetime spans)
        let rootG = if snap.FileIndex < rev.RootNodes.Length then rev.RootNodes.[snap.FileIndex] else -1
        for i = 0 to rev.Obligations.Count - 1 do
            let ob = rev.Obligations.Items.[i]
            let isRootOrTypeRegion =
                ob.Kind = PhgObligationKind.RegionLifetime
                && (ob.SiteNodeId = rootG
                    || (ob.SiteNodeId >= 0 && ob.SiteNodeId < rev.SyntaxNodeCount &&
                        let sk = rev.NodeKind.[ob.SiteNodeId]
                        sk = NodeKind.File || sk = NodeKind.TypesDecl || sk = NodeKind.TypeDefn || sk = NodeKind.Module))
            if not isRootOrTypeRegion then
                match obligationSiteRange rev snap.Result.FileArenas ob.SiteNodeId with
                | Some (fi, r) when fi = snap.FileIndex ->
                    let kind =
                        match ob.Status with
                        | PhgObligationStatus.DischargedStatically -> "proved"
                        | PhgObligationStatus.DischargedBySolver -> "solver"
                        | PhgObligationStatus.PendingSolver ->
                            if ob.Kind = PhgObligationKind.RegionLifetime then "region"
                            else "pending"
                        | _ -> "violated"
                    setMarker
                        { Line = r.Start.Line
                          Kind = kind
                          Tooltip = $"{ob.AnchorName}: {obligationDetail ob}"
                          InlineHint = obligationBadge ob
                          NodeId = ob.SiteNodeId }
                | _ -> ()

        // 2. Lemmas (`prove` / `prove rec`) in this file
        for d in snap.Decls do
            if d.IsLemma then
                setMarker
                    { Line = d.SelectionRange.Start.Line
                      Kind = "lemma"
                      Tooltip = $"Erased lemma `{d.Name}` : `{d.FormattedType}`"
                      InlineHint = "◆ lemma"
                      NodeId = d.GlobalNodeId }

        // 3. Memory regions in this file (skip synthetic file-root region on line 0)
        for ri = 0 to rev.Regions.RegionCount - 1 do
            let rg = rev.Regions.Regions.[ri]
            if rg.ScopeNodeId <> rootG then
                match obligationSiteRange rev snap.Result.FileArenas rg.ScopeNodeId with
                | Some (fi, r) when fi = snap.FileIndex ->
                    let allocKind = if rg.StackAllocaEligible then "stack-alloca" else "arena"
                    setMarker
                        { Line = r.Start.Line
                          Kind = "region"
                          Tooltip = $"Region #{ri} ({allocKind}, budget={rg.StaticByteBudget}B, allocs={rg.AllocCount})"
                          InlineHint = $"region ({rg.StaticByteBudget}B)"
                          NodeId = rg.ScopeNodeId }
                | _ -> ()

        let arr = byLine.Values |> Seq.toArray
        Array.sortInPlaceBy (fun (m: GutterMarker) -> m.Line) arr
        { Uri = snap.Uri; Generation = snap.Generation; Markers = arr }

let private buildHypergraphFromResult
    (uriOpt: string option)
    (generation: int)
    (res: CheckResult)
    (fileUris: string[])
    (allDecls: DeclInfo[])
    (filterFileIdxOpt: int option)
    : HypergraphPayload =
    let rev = res.Revision
    let st = res.Stats
    let stats =
        { SyntaxNodes = st.SyntaxNodes
          EnrichmentNodes = st.EnrichmentNodes
          TotalNodes = rev.TotalNodeCount
          StructuralEdges = st.StructuralEdges
          ReferenceEdges = st.ReferenceEdges
          SemanticEdges = st.SemanticEdges
          TypedNodes = st.TypedNodes
          ReachableNodes = st.ReachableNodes
          Obligations = rev.Obligations.Count
          Discharged = rev.Obligations.DischargedCount
          Callables = rev.Callables.Count
          Regions = rev.Regions.RegionCount
          Continuations = rev.Continuations.FrameCount }

    let nodes = ResizeArray<HypergraphNode>(64)
    let edges = ResizeArray<HypergraphEdge>(128)
    let nodeIdSet = HashSet<int>()
    let edgeKeySet = HashSet<string>(StringComparer.Ordinal)

    let addEdge (fromId: int) (toId: int) (kind: string) (label: string) =
        if fromId <> toId && nodeIdSet.Contains(fromId) && nodeIdSet.Contains(toId) then
            let key = $"{fromId}->{toId}:{kind}"
            if edgeKeySet.Add(key) then
                edges.Add({ From = fromId; To = toId; Kind = kind; Label = label })

    let keepFile (fi: int) =
        match filterFileIdxOpt with
        | Some target -> fi = target
        | None -> true

    // 1. Declaration nodes (modules, functions, values, types, lemmas)
    let declByName = Dictionary<string, int>(StringComparer.Ordinal)
    let declsByFile = Dictionary<int, ResizeArray<DeclInfo>>()

    for d in allDecls do
        if keepFile d.FileIndex && (d.IsTopLevel || d.Kind = DeclFun || d.Kind = DeclType || d.Kind = DeclModule || d.IsLemma) then
            let kindStr =
                if d.IsLemma then "lemma"
                else
                    match d.Kind with
                    | DeclModule -> "module"
                    | DeclFun -> "function"
                    | DeclVal | DeclParam -> "value"
                    | DeclType | DeclSignature -> "type"
                    | DeclField | DeclUnionCase | DeclEnumCase -> "value"
            let g = d.GlobalNodeId
            if nodeIdSet.Add(g) then
                let reach = g >= 0 && g < rev.TotalNodeCount && Bitset.test rev.Reachable g
                let w = formatWidthShort rev g
                let rng = formatRangeStr rev g
                let plc = formatPlacement rev g
                let esc = formatEscape rev g
                let dem = formatDemand rev g
                let car = if d.Kind = DeclFun then findCarrierForNode rev g else ""
                nodes.Add
                    { Id = g
                      Name = d.Name
                      Kind = kindStr
                      Uri = d.Uri
                      Line = d.SelectionRange.Start.Line
                      Character = d.SelectionRange.Start.Character
                      TypeStr = d.FormattedType
                      Width = w
                      Range = rng
                      Placement = plc
                      Escape = esc
                      Demand = dem
                      Carrier = car
                      Reachable = reach
                      Status = "none"
                      Detail = if d.ParentName.Length > 0 then $"{d.ParentName}.{d.Name}" else d.Name }
                if not (declByName.ContainsKey(d.Name)) then
                    declByName.[d.Name] <- g
                let mutable fl = Unchecked.defaultof<ResizeArray<DeclInfo>>
                if not (declsByFile.TryGetValue(d.FileIndex, &fl)) then
                    fl <- ResizeArray<DeclInfo>()
                    declsByFile.[d.FileIndex] <- fl
                fl.Add(d)

    // Module -> child `contains` edges
    for d in allDecls do
        if d.ParentName.Length > 0 && nodeIdSet.Contains(d.GlobalNodeId) then
            let mutable parentId = 0
            if declByName.TryGetValue(d.ParentName, &parentId) then
                addEdge parentId d.GlobalNodeId "contains" "contains"

    let findEnclosingNodeId (fi: int) (line: int) : int =
        let mutable bestId = -1
        let mutable bestSpan = Int32.MaxValue
        let mutable fl = Unchecked.defaultof<ResizeArray<DeclInfo>>
        if declsByFile.TryGetValue(fi, &fl) then
            for d in fl do
                if line >= d.DeclRange.Start.Line && line <= d.DeclRange.End.Line then
                    let sp = d.DeclRange.End.Line - d.DeclRange.Start.Line
                    if sp < bestSpan then
                        bestSpan <- sp
                        bestId <- d.GlobalNodeId
        bestId

    let mutable nextSynthId = max (rev.TotalNodeCount + 1000) 100000

    // 2. Region nodes
    for ri = 0 to rev.Regions.RegionCount - 1 do
        let rg = rev.Regions.Regions.[ri]
        match obligationSiteRange rev res.FileArenas rg.ScopeNodeId with
        | Some (fi, r) when keepFile fi ->
            let rid = if rg.EnrichmentNodeId >= 0 && not (nodeIdSet.Contains(rg.EnrichmentNodeId)) then rg.EnrichmentNodeId else (nextSynthId <- nextSynthId + 1; nextSynthId)
            if nodeIdSet.Add(rid) then
                let u = if fi < fileUris.Length then fileUris.[fi] else ""
                nodes.Add
                    { Id = rid
                      Name = $"region_{ri}"
                      Kind = "region"
                      Uri = u
                      Line = r.Start.Line
                      Character = r.Start.Character
                      TypeStr = "Region"
                      Width = ""
                      Range = ""
                      Placement = if rg.StackAllocaEligible then "Stack" else "Arena"
                      Escape = if rg.EscapesParent then "EscapesScope" else "LocalStack"
                      Demand = "Eager"
                      Carrier = ""
                      Reachable = true
                      Status = if rg.StackAllocaEligible && not rg.EscapesParent then "proved" else "pending"
                      Detail = $"budget={rg.StaticByteBudget}B, allocs={rg.AllocCount}" }
                let ownerId = findEnclosingNodeId fi r.Start.Line
                if ownerId >= 0 then addEdge ownerId rid "region" "region"
        | _ -> ()

    // 3. Continuation frame nodes
    for ci = 0 to rev.Continuations.FrameCount - 1 do
        let fr = rev.Continuations.Frames.[ci]
        match obligationSiteRange rev res.FileArenas fr.OwnerNodeId with
        | Some (fi, r) when keepFile fi ->
            let cid = if fr.EnrichmentNodeId >= 0 && not (nodeIdSet.Contains(fr.EnrichmentNodeId)) then fr.EnrichmentNodeId else (nextSynthId <- nextSynthId + 1; nextSynthId)
            if nodeIdSet.Add(cid) then
                let u = if fi < fileUris.Length then fileUris.[fi] else ""
                let cKind =
                    match fr.Kind with
                    | PhgContinuationKind.SeqStateMachine -> "seq"
                    | PhgContinuationKind.LazyThunk -> "lazy"
                    | _ -> "async"
                nodes.Add
                    { Id = cid
                      Name = $"{cKind}_frame_{ci}"
                      Kind = "continuation"
                      Uri = u
                      Line = r.Start.Line
                      Character = r.Start.Character
                      TypeStr = cKind
                      Width = ""
                      Range = ""
                      Placement = "Stack"
                      Escape = "LocalStack"
                      Demand = "Deferred"
                      Carrier = ""
                      Reachable = true
                      Status = "none"
                      Detail = $"{fr.StateCount} states, {fr.TotalBytes}B, {fr.SlotCount} slots" }
                let ownerId = findEnclosingNodeId fi r.Start.Line
                if ownerId >= 0 then addEdge ownerId cid "continuation" cKind
        | _ -> ()

    // 4. Obligation nodes
    for oi = 0 to rev.Obligations.Count - 1 do
        let ob = rev.Obligations.Items.[oi]
        match obligationSiteRange rev res.FileArenas ob.SiteNodeId with
        | Some (fi, r) when keepFile fi ->
            nextSynthId <- nextSynthId + 1
            let oid = nextSynthId
            if nodeIdSet.Add(oid) then
                let u = if fi < fileUris.Length then fileUris.[fi] else ""
                let stStr =
                    match ob.Status with
                    | PhgObligationStatus.DischargedStatically -> "proved"
                    | PhgObligationStatus.DischargedBySolver -> "solver"
                    | PhgObligationStatus.PendingSolver -> "pending"
                    | _ -> "violated"
                let rngStr = if ob.LoBound <= ob.HiBound then $"[{ob.LoBound}..{ob.HiBound}]" else ""
                nodes.Add
                    { Id = oid
                      Name = $"{ob.AnchorName}:{PhgObligationKind.name ob.Kind}"
                      Kind = "obligation"
                      Uri = u
                      Line = r.Start.Line
                      Character = r.Start.Character
                      TypeStr = PhgSmtEmitter.selectLogic ob
                      Width = ""
                      Range = rngStr
                      Placement = ""
                      Escape = ""
                      Demand = "Pure"
                      Carrier = ""
                      Reachable = ob.SiteNodeId >= 0 && ob.SiteNodeId < rev.TotalNodeCount && Bitset.test rev.Reachable ob.SiteNodeId
                      Status = stStr
                      Detail = obligationDetail ob }
                let ownerId = findEnclosingNodeId fi r.Start.Line
                if ownerId >= 0 then addEdge ownerId oid "obligation" (PhgObligationKind.name ob.Kind)
        | _ -> ()

    // 5. Call & Reference edges across declarations via `rev.RefTarget`
    let declByGid = Dictionary<int, DeclInfo>(allDecls.Length)
    for d in allDecls do
        if not (declByGid.ContainsKey(d.GlobalNodeId)) then
            declByGid.[d.GlobalNodeId] <- d

    let fc = min res.FileArenas.Length rev.FileCount
    for fi = 0 to fc - 1 do
        if keepFile fi then
            let a = res.FileArenas.[fi]
            let fBase = rev.FileNodeBases.[fi]
            for nid = 0 to a.NodeCount - 1 do
                let g = fBase + nid
                if g < rev.SyntaxNodeCount then
                    let refT = rev.RefTarget.[g]
                    if refT >= 0 && nodeIdSet.Contains(refT) then
                        let t = a.Nodes.[nid].Token
                        if t >= 0 && t < a.TokenCount then
                            let pos = byteOffsetToLspPosition a a.Tokens.[t].Start
                            let ownerId = findEnclosingNodeId fi pos.Line
                            if ownerId >= 0 && ownerId <> refT then
                                let mutable targetDecl = Unchecked.defaultof<DeclInfo>
                                let edgeKind, label =
                                    if declByGid.TryGetValue(refT, &targetDecl) && targetDecl.Kind = DeclFun then
                                        "call", targetDecl.Name
                                    else
                                        "reference", (if declByGid.TryGetValue(refT, &targetDecl) then targetDecl.Name else "ref")
                                addEdge ownerId refT edgeKind label

    { Uri = uriOpt
      Generation = generation
      Stats = stats
      Nodes = nodes.ToArray()
      Edges = edges.ToArray() }

// ============================================================================
// 13. LspWorkspace — Versioned Multi-Project & Per-Document Manager
// ============================================================================

type private DocumentEntry =
    { mutable State: EditorState<CheckedSnapshot>
      mutable CurrentVersion: int
      mutable LastText: string
      SnapshotsByVersion: Dictionary<int, CheckedSnapshot> }

[<Sealed>]
type LspWorkspace() =
    let docs = Dictionary<string, DocumentEntry>(StringComparer.Ordinal)
    let projectGraph = ProjectGraph()

    let getOrCreate (uri: string) : DocumentEntry =
        let mutable entry = Unchecked.defaultof<DocumentEntry>
        if docs.TryGetValue(uri, &entry) then entry
        else
            let created =
                { State = EditorState.init
                  CurrentVersion = -1
                  LastText = ""
                  SnapshotsByVersion = Dictionary<int, CheckedSnapshot>() }
            docs.[uri] <- created
            created

    let buildSnapshotForUri (uri: string) (version: int) (reqGen: int) (text: string) : CheckedSnapshot =
        match projectGraph.TryCheckFileInProject(uri) with
        | Some (projEntry, fileIdx) ->
            let filePath = projEntry.FilePaths.[fileIdx]
            let bytes = Encoding.UTF8.GetBytes(text)
            buildSnapshotFromResult uri version reqGen filePath text bytes projEntry.CheckResult fileIdx projEntry.FileUris
        | None ->
            buildStandaloneSnapshot uri version reqGen text

    let checkAndCommit (uri: string) (version: int) (text: string) : CheckedSnapshot =
        let entry = getOrCreate uri
        // EditorRevision.on_edit: atomically bump generation & invalidate current snapshot
        entry.State <- EditorState.onEdit entry.State
        entry.CurrentVersion <- version
        entry.LastText <- text
        projectGraph.SetOpenBuffer(uri, text)
        let reqGen = entry.State.Generation
        let snap = buildSnapshotForUri uri version reqGen text
        // EditorRevision.commit_check: commit iff reqGen = current generation
        let committed, nextState = EditorState.commitCheck reqGen snap entry.State
        entry.State <- nextState
        if committed then
            entry.SnapshotsByVersion.Clear()
            entry.SnapshotsByVersion.[version] <- snap
        snap

    let standaloneSummaries () : StandaloneFileSummary[] =
        let list = ResizeArray<StandaloneFileSummary>(docs.Count)
        for kv in docs do
            match kv.Value.State.Current with
            | Some (_, snap) ->
                list.Add
                    { Uri = snap.Uri
                      Path = snap.FilePath
                      NodeCount = snap.Result.Revision.TotalNodeCount
                      ObligationCount = snap.Result.Revision.Obligations.Count
                      ViolatedCount = snap.Result.Revision.Obligations.ViolatedCount }
            | None -> ()
        list.ToArray()

    member _.ProjectGraph : ProjectGraph = projectGraph

    /// Initialize workspace root directory (discover `.fidproj` projects & build `Ranvier.Dag` snapshot).
    member _.InitializeRoot(rootUriOrPath: string) : unit =
        projectGraph.InitializeRoot(rootUriOrPath)

    /// Open a document, check synchronously (in owning `.fidproj` if discovered), commit at generation.
    member _.DidOpen(uri: string, version: int, text: string) : CheckedSnapshot =
        checkAndCommit uri version text

    /// Update a document (Full sync), invalidate previous snapshot, re-check, and commit at new generation.
    member _.DidChange(uri: string, version: int, text: string) : CheckedSnapshot =
        checkAndCommit uri version text

    /// Save a document, refreshing snapshot if text is provided or already open.
    member _.DidSave(uri: string, textOpt: string option) : CheckedSnapshot option =
        let mutable entry = Unchecked.defaultof<DocumentEntry>
        match textOpt with
        | Some text ->
            let ver = if docs.TryGetValue(uri, &entry) then max 1 entry.CurrentVersion else 1
            Some (checkAndCommit uri ver text)
        | None ->
            if docs.TryGetValue(uri, &entry) then
                Some (checkAndCommit uri (max 1 entry.CurrentVersion) entry.LastText)
            else None

    /// Close a document, restore disk backing in `ProjectGraph`, and clear cached snapshots for it.
    member _.DidClose(uri: string) : unit =
        projectGraph.CloseOpenBuffer(uri)
        docs.Remove(uri) |> ignore

    /// Handle `workspace/didChangeWatchedFiles` and re-check open documents affected by disk changes.
    member _.DidChangeWatchedFiles(changedUris: string[]) : CheckedSnapshot[] =
        projectGraph.HandleWatchedFilesChanged(changedUris)
        let refreshed = ResizeArray<CheckedSnapshot>()
        let openKeys = docs.Keys |> Seq.toArray
        for u in openKeys do
            let mutable entry = Unchecked.defaultof<DocumentEntry>
            if docs.TryGetValue(u, &entry) then
                let snap = checkAndCommit u (max 1 entry.CurrentVersion) entry.LastText
                refreshed.Add(snap)
        refreshed.ToArray()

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

    member this.SemanticTokensFull(uri: string, reqGenOpt: int option) : QueryReply<int[]> =
        this.Query(uri, reqGenOpt, resolveSemanticTokens)

    member this.InlayHints(uri: string, range: LspRange, reqGenOpt: int option) : QueryReply<LspInlayHint[]> =
        this.Query(uri, reqGenOpt, fun snap -> resolveInlayHints snap range)

    member this.CodeLenses(uri: string, reqGenOpt: int option) : QueryReply<LspCodeLens[]> =
        this.Query(uri, reqGenOpt, resolveCodeLenses)

    member this.CodeActions(uri: string, range: LspRange, reqGenOpt: int option) : QueryReply<LspCodeAction[]> =
        this.Query(uri, reqGenOpt, fun snap -> resolveCodeActions snap range)

    // ------------------------------------------------------------------------
    // Custom `clef/*` LSP Endpoints
    // ------------------------------------------------------------------------

    member _.WorkspaceStatus() : WorkspaceStatusPayload =
        projectGraph.GetWorkspaceStatus(standaloneSummaries ())

    member _.RebuildDag(clearCache: bool) : WorkspaceStatusPayload =
        let status = projectGraph.RebuildDag(clearCache, standaloneSummaries ())
        // Refresh any open document snapshots against the rebuilt DAG
        let openKeys = docs.Keys |> Seq.toArray
        for u in openKeys do
            let mutable entry = Unchecked.defaultof<DocumentEntry>
            if docs.TryGetValue(u, &entry) then
                checkAndCommit u (max 1 entry.CurrentVersion) entry.LastText |> ignore
        status

    member this.Obligations(uriOpt: string option, reqGenOpt: int option) : QueryReply<ObligationsPayload> =
        match uriOpt with
        | Some uri when uri.Length > 0 ->
            match this.Query(uri, reqGenOpt, fun snap ->
                let items = ResizeArray<ObligationItem>()
                collectObligationsFromCheckResult snap.Result snap.FileUris snap.AllDecls (Some snap.FileIndex) items
                let arr = items.ToArray()
                { Uri = Some snap.Uri
                  Generation = snap.Generation
                  Summary = summarizeObligations arr
                  Items = arr }) with
            | QNotReady ->
                // Check if this URI is a closed file belonging to a discovered `.fidproj`
                match projectGraph.TryCheckFileInProject(uri) with
                | Some (projEntry, fi) ->
                    let res = projEntry.CheckResult
                    let tn = buildTypeNameMapAll res.Revision res.FileArenas
                    let decls, _ = buildDeclsAndSymbolsForFile res.Revision res.FileArenas.[fi] fi uri res.Revision.FileNodeBases.[fi] tn
                    let items = ResizeArray<ObligationItem>()
                    collectObligationsFromCheckResult res projEntry.FileUris decls (Some fi) items
                    let arr = items.ToArray()
                    QOk
                        { Uri = Some uri
                          Generation = 0
                          Summary = summarizeObligations arr
                          Items = arr }
                | None ->
                    QOk
                        { Uri = Some uri
                          Generation = 0
                          Summary = summarizeObligations Array.empty
                          Items = Array.empty }
            | other -> other
        | _ ->
            // Workspace-wide aggregation across all checked `.fidproj` projects + open standalone docs
            let items = ResizeArray<ObligationItem>()
            let coveredPaths = HashSet<string>(StringComparer.OrdinalIgnoreCase)
            let mutable maxGen = 0
            for projEntry in projectGraph.GetAllCheckedProjects() do
                let res = projEntry.CheckResult
                let tn = buildTypeNameMapAll res.Revision res.FileArenas
                let allDecls = ResizeArray<DeclInfo>()
                let fc = min res.FileArenas.Length res.Revision.FileCount
                for fi = 0 to fc - 1 do
                    coveredPaths.Add(projEntry.FilePaths.[fi]) |> ignore
                    let ds, _ = buildDeclsAndSymbolsForFile res.Revision res.FileArenas.[fi] fi projEntry.FileUris.[fi] res.Revision.FileNodeBases.[fi] tn
                    allDecls.AddRange(ds)
                collectObligationsFromCheckResult res projEntry.FileUris (allDecls.ToArray()) None items
            for kv in docs do
                match kv.Value.State.Current with
                | Some (gen, snap) ->
                    if gen > maxGen then maxGen <- gen
                    if not (coveredPaths.Contains(normalizePath snap.FilePath)) then
                        collectObligationsFromCheckResult snap.Result snap.FileUris snap.AllDecls (Some snap.FileIndex) items
                | None -> ()
            let arr = items.ToArray()
            QOk
                { Uri = None
                  Generation = maxGen
                  Summary = summarizeObligations arr
                  Items = arr }

    member this.Gutter(uri: string, reqGenOpt: int option) : QueryReply<GutterPayload> =
        match this.Query(uri, reqGenOpt, buildGutterForSnapshot) with
        | QNotReady ->
            match projectGraph.TryCheckFileInProject(uri) with
            | Some (projEntry, fi) ->
                let fp = projEntry.FilePaths.[fi]
                let bytes = if File.Exists(fp) then File.ReadAllBytes(fp) else Array.empty
                let text = Encoding.UTF8.GetString(bytes)
                let snap = buildSnapshotFromResult uri 0 0 fp text bytes projEntry.CheckResult fi projEntry.FileUris
                QOk (buildGutterForSnapshot snap)
            | None ->
                QOk { Uri = uri; Generation = 0; Markers = Array.empty }
        | other -> other

    member this.Hypergraph(uriOpt: string option, reqGenOpt: int option) : QueryReply<HypergraphPayload> =
        let emptyStats =
            { SyntaxNodes = 0; EnrichmentNodes = 0; TotalNodes = 0
              StructuralEdges = 0; ReferenceEdges = 0; SemanticEdges = 0
              TypedNodes = 0; ReachableNodes = 0; Obligations = 0
              Discharged = 0; Callables = 0; Regions = 0; Continuations = 0 }
        match uriOpt with
        | Some uri when uri.Length > 0 ->
            match this.Query(uri, reqGenOpt, fun snap ->
                buildHypergraphFromResult (Some snap.Uri) snap.Generation snap.Result snap.FileUris snap.AllDecls (Some snap.FileIndex)) with
            | QNotReady ->
                match projectGraph.TryCheckFileInProject(uri) with
                | Some (projEntry, fi) ->
                    let res = projEntry.CheckResult
                    let tn = buildTypeNameMapAll res.Revision res.FileArenas
                    let allDecls = ResizeArray<DeclInfo>()
                    let fc = min res.FileArenas.Length res.Revision.FileCount
                    for i = 0 to fc - 1 do
                        let ds, _ = buildDeclsAndSymbolsForFile res.Revision res.FileArenas.[i] i projEntry.FileUris.[i] res.Revision.FileNodeBases.[i] tn
                        allDecls.AddRange(ds)
                    QOk (buildHypergraphFromResult (Some uri) 0 res projEntry.FileUris (allDecls.ToArray()) (Some fi))
                | None ->
                    QOk { Uri = Some uri; Generation = 0; Stats = emptyStats; Nodes = Array.empty; Edges = Array.empty }
            | other -> other
        | _ ->
            // Workspace-wide / first checked project or first open document
            let checkedProjs = projectGraph.GetAllCheckedProjects()
            if checkedProjs.Length > 0 then
                let projEntry = checkedProjs.[0]
                let res = projEntry.CheckResult
                let tn = buildTypeNameMapAll res.Revision res.FileArenas
                let allDecls = ResizeArray<DeclInfo>()
                let fc = min res.FileArenas.Length res.Revision.FileCount
                for i = 0 to fc - 1 do
                    let ds, _ = buildDeclsAndSymbolsForFile res.Revision res.FileArenas.[i] i projEntry.FileUris.[i] res.Revision.FileNodeBases.[i] tn
                    allDecls.AddRange(ds)
                QOk (buildHypergraphFromResult None 0 res projEntry.FileUris (allDecls.ToArray()) None)
            else
                let mutable firstSnap : CheckedSnapshot option = None
                for kv in docs do
                    if firstSnap.IsNone then
                        match kv.Value.State.Current with
                        | Some (_, snap) -> firstSnap <- Some snap
                        | None -> ()
                match firstSnap with
                | Some snap ->
                    QOk (buildHypergraphFromResult None snap.Generation snap.Result snap.FileUris snap.AllDecls None)
                | None ->
                    QOk { Uri = None; Generation = 0; Stats = emptyStats; Nodes = Array.empty; Edges = Array.empty }
