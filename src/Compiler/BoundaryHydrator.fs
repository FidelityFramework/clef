module ClefCompilerService.BoundaryHydrator

open System
open System.Collections.Generic
open System.Text
open ClefArena.SyntaxKinds
open ClefArena.ArenaBuilder
open Fidelity.PHG.GeneratedBoundaryPlan
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgBoundaryStore
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker

let private spanEq (s: ReadOnlySpan<byte>) (lit: string) : bool =
    if s.Length <> lit.Length then false
    else
        let mutable i = 0
        let mutable ok = true
        while i < lit.Length && ok do
            if s.[i] <> byte lit.[i] then ok <- false
            i <- i + 1
        ok

let private unwrapExprParen (a: inref<ParseArena>) (nodeId: int) : int =
    let mutable cur = nodeId
    let mutable guard = 0
    while cur >= 0 && cur < a.NodeCount && guard < 16 &&
          byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprParen && a.Nodes.[cur].Left >= 0 do
        cur <- a.Nodes.[cur].Left
        guard <- guard + 1
    cur

let private tryReadString (a: inref<ParseArena>) (nodeId: int) : string option =
    let cur = unwrapExprParen &a nodeId
    if cur < 0 || cur >= a.NodeCount then None
    else
        let n = a.Nodes.[cur]
        if byte (n.Header &&& 0xFF) = NodeKind.ExprConst && n.Token >= 0 && n.Token < a.TokenCount then
            let s = Encoding.UTF8.GetString(a.TokenSpan(n.Token))
            if s.Length >= 2 && s.[0] = '"' && s.[s.Length - 1] = '"' then
                Some (s.Substring(1, s.Length - 2))
            else None
        else None

let rec private tryReadInt64 (a: inref<ParseArena>) (nodeId: int) : int64 option =
    let cur = unwrapExprParen &a nodeId
    if cur < 0 || cur >= a.NodeCount then None
    else
        let n = a.Nodes.[cur]
        let k = byte (n.Header &&& 0xFF)
        if k = NodeKind.ExprConst && n.Token >= 0 && n.Token < a.TokenCount then
            let mutable s = Encoding.UTF8.GetString(a.TokenSpan(n.Token)).Replace("_", "")
            while s.Length > 0 && (let c = s.[s.Length - 1] in c = 'L' || c = 'l' || c = 'u' || c = 'U' || c = 'y' || c = 's' || c = 'n') do
                s <- s.Substring(0, s.Length - 1)
            match Int64.TryParse(s) with
            | true, v -> Some v
            | _ -> None
        elif k = NodeKind.ExprPrefix && n.Left >= 0 && n.Token >= 0 && n.Token < a.TokenCount && spanEq (a.TokenSpan(n.Token)) "-" then
            match tryReadInt64 &a n.Left with
            | Some v -> Some (-v)
            | None -> None
        elif k = NodeKind.ExprApp && n.Left >= 0 && n.Right >= 0 then
            let fnN = a.Nodes.[n.Left]
            if byte (fnN.Header &&& 0xFF) = NodeKind.ExprIdent && fnN.Token >= 0 && fnN.Token < a.TokenCount &&
               (let sp = a.TokenSpan(fnN.Token) in spanEq sp "-" || spanEq sp "~-") then
                match tryReadInt64 &a n.Right with
                | Some v -> Some (-v)
                | None -> None
            else None
        else None

let private tryReadIdentTail (a: inref<ParseArena>) (nodeId: int) : string option =
    let cur = unwrapExprParen &a nodeId
    if cur < 0 || cur >= a.NodeCount then None
    else
        let n = a.Nodes.[cur]
        match byte (n.Header &&& 0xFF) with
        | NodeKind.ExprIdent when n.Token >= 0 && n.Token < a.TokenCount ->
            Some (Encoding.UTF8.GetString(a.TokenSpan(n.Token)))
        | NodeKind.ExprLongIdent when n.Right >= 1 ->
            let tok = a.Extra.[n.Left + n.Right - 1]
            if tok >= 0 && tok < a.TokenCount then Some (Encoding.UTF8.GetString(a.TokenSpan(tok)))
            else None
        | _ -> None

let private tryReadBool (a: inref<ParseArena>) (nodeId: int) : bool option =
    let cur = unwrapExprParen &a nodeId
    if cur < 0 || cur >= a.NodeCount then None
    else
        let n = a.Nodes.[cur]
        if byte (n.Header &&& 0xFF) = NodeKind.ExprConst && n.Token >= 0 && n.Token < a.TokenCount then
            let tk = a.Tokens.[n.Token].Kind
            if tk = TokKind.KwTrue then Some true
            elif tk = TokKind.KwFalse then Some false
            else None
        else None

/// Split an attribute argument expression into positional args and named `Name = Value` pairs.
let private addAttrArgItem (a: inref<ParseArena>) (nid: int) (posArgs: ResizeArray<int>) (namedArgs: Dictionary<string, int>) =
    let cur = unwrapExprParen &a nid
    if cur >= 0 && cur < a.NodeCount then
        let n = a.Nodes.[cur]
        if byte (n.Header &&& 0xFF) = NodeKind.ExprInfix &&
           n.Token >= 0 && n.Token < a.TokenCount && a.Tokens.[n.Token].Kind = TokKind.Equals then
            match tryReadIdentTail &a n.Left with
            | Some nm -> namedArgs.[nm] <- n.Right
            | None -> posArgs.Add(cur)
        else
            posArgs.Add(cur)

let private decomposeAttrArgs (a: inref<ParseArena>) (argNode: int) (posArgs: ResizeArray<int>) (namedArgs: Dictionary<string, int>) =
    posArgs.Clear()
    namedArgs.Clear()
    if argNode >= 0 && argNode < a.NodeCount then
        let cur = unwrapExprParen &a argNode
        if cur >= 0 && cur < a.NodeCount then
            let n = a.Nodes.[cur]
            if byte (n.Header &&& 0xFF) = NodeKind.ExprTuple && n.Right >= 1 then
                for i = 0 to n.Right - 1 do
                    addAttrArgItem &a a.Extra.[n.Left + i] posArgs namedArgs
            else
                addAttrArgItem &a cur posArgs namedArgs

/// Get short attribute name from a `NodeKind.Attribute` node.
let private getAttrName (a: inref<ParseArena>) (attrNodeId: int) : string option =
    if attrNodeId < 0 || attrNodeId >= a.NodeCount then None
    else
        let nd = a.Nodes.[attrNodeId]
        if nd.Left >= 0 && nd.Left < a.NodeCount then tryReadIdentTail &a nd.Left
        elif nd.Token >= 0 && nd.Token < a.TokenCount then Some (Encoding.UTF8.GetString(a.TokenSpan(nd.Token)))
        else None

/// Parse a carrier specification expression (`Sint32`, `Uint64`, `Float64`, `OpaqueHandle`, `Bool`, `Void`, `Sint(32)`, `Struct("timespec")`).
let private tryParseCarrierExpr
    (a: inref<ParseArena>)
    (nodeId: int)
    (structByName: Dictionary<string, int>) : Result<struct (byte * int), string> =
    let cur = unwrapExprParen &a nodeId
    if cur < 0 || cur >= a.NodeCount then Error "CCS8207: Missing Abi carrier expression"
    else
        match tryReadIdentTail &a cur with
        | Some "Sint8"  | Some "Int8"   | Some "I8"  -> Ok (struct (BoundaryCarrierTag.Sint, int BoundaryWidthTag.W8))
        | Some "Sint16" | Some "Int16"  | Some "I16" -> Ok (struct (BoundaryCarrierTag.Sint, int BoundaryWidthTag.W16))
        | Some "Sint32" | Some "Int32"  | Some "I32" -> Ok (struct (BoundaryCarrierTag.Sint, int BoundaryWidthTag.W32))
        | Some "Sint64" | Some "Int64"  | Some "I64" -> Ok (struct (BoundaryCarrierTag.Sint, int BoundaryWidthTag.W64))
        | Some "Uint8"  | Some "UInt8"  | Some "U8"  -> Ok (struct (BoundaryCarrierTag.Uint, int BoundaryWidthTag.W8))
        | Some "Uint16" | Some "UInt16" | Some "U16" -> Ok (struct (BoundaryCarrierTag.Uint, int BoundaryWidthTag.W16))
        | Some "Uint32" | Some "UInt32" | Some "U32" -> Ok (struct (BoundaryCarrierTag.Uint, int BoundaryWidthTag.W32))
        | Some "Uint64" | Some "UInt64" | Some "U64" -> Ok (struct (BoundaryCarrierTag.Uint, int BoundaryWidthTag.W64))
        | Some "Float32" | Some "F32"                -> Ok (struct (BoundaryCarrierTag.Float, int BoundaryWidthTag.W32))
        | Some "Float64" | Some "F64"                -> Ok (struct (BoundaryCarrierTag.Float, int BoundaryWidthTag.W64))
        | Some "OpaqueHandle" | Some "Handle"        -> Ok (struct (BoundaryCarrierTag.OpaqueHandle, 0))
        | Some "Bool"                                -> Ok (struct (BoundaryCarrierTag.Bool, 0))
        | Some "Void" | Some "Unit"                  -> Ok (struct (BoundaryCarrierTag.Void, 0))
        | Some other -> Error $"CCS8207: Unknown Abi carrier '{other}'"
        | None ->
            let n = a.Nodes.[cur]
            if byte (n.Header &&& 0xFF) = NodeKind.ExprApp && n.Left >= 0 && n.Right >= 0 then
                match tryReadIdentTail &a n.Left with
                | Some "Sint" | Some "Signed" ->
                    match tryReadInt64 &a n.Right with
                    | Some b ->
                        let wt = tryWidthTagOfBits (int b)
                        if wt >= 0 then Ok (struct (BoundaryCarrierTag.Sint, wt))
                        else Error $"CCS8207: Invalid Sint width {b} (must be 8, 16, 32, or 64)"
                    | None -> Error "CCS8207: Expected integer bit width for Sint(...)"
                | Some "Uint" | Some "Unsigned" ->
                    match tryReadInt64 &a n.Right with
                    | Some b ->
                        let wt = tryWidthTagOfBits (int b)
                        if wt >= 0 then Ok (struct (BoundaryCarrierTag.Uint, wt))
                        else Error $"CCS8207: Invalid Uint width {b} (must be 8, 16, 32, or 64)"
                    | None -> Error "CCS8207: Expected integer bit width for Uint(...)"
                | Some "Float" ->
                    match tryReadInt64 &a n.Right with
                    | Some 32L -> Ok (struct (BoundaryCarrierTag.Float, int BoundaryWidthTag.W32))
                    | Some 64L -> Ok (struct (BoundaryCarrierTag.Float, int BoundaryWidthTag.W64))
                    | Some b -> Error $"CCS8207: Invalid Float width {b} (must be 32 or 64)"
                    | None -> Error "CCS8207: Expected bit width for Float(...)"
                | Some "Struct" ->
                    match tryReadString &a n.Right with
                    | Some nm ->
                        match structByName.TryGetValue(nm) with
                        | true, sid -> Ok (struct (BoundaryCarrierTag.Struct, sid))
                        | false, _ -> Error $"CCS8208: Unknown AbiStruct '{nm}'"
                    | None -> Error "CCS8208: Expected struct name string for Struct(...)"
                | Some other -> Error $"CCS8207: Unsupported Abi carrier constructor '{other}'"
                | None -> Error "CCS8207: Unreadable Abi carrier expression"
            else
                Error "CCS8207: Unsupported Abi carrier syntax"

/// Infer default `(AbiCarrierTag, widthOrAux)` from a Clef `PhgTypeStore` type + `PlatformProfile`.
let private inferCarrierFromPhgType (ts: PhgTypeStore) (platform: PlatformProfile) (tyId: int) : struct (byte * int) =
    let regWTag = if platform.RegisterBits = 32 then int BoundaryWidthTag.W32 else int BoundaryWidthTag.W64
    let r = ts.Find(tyId)
    let k = ts.KindOf(r)
    match k with
    | PhgTypeKind.Int8  -> struct (BoundaryCarrierTag.Sint, int BoundaryWidthTag.W8)
    | PhgTypeKind.UInt8 -> struct (BoundaryCarrierTag.Uint, int BoundaryWidthTag.W8)
    | PhgTypeKind.Int16 -> struct (BoundaryCarrierTag.Sint, int BoundaryWidthTag.W16)
    | PhgTypeKind.UInt16 -> struct (BoundaryCarrierTag.Uint, int BoundaryWidthTag.W16)
    | PhgTypeKind.Int32 -> struct (BoundaryCarrierTag.Sint, int BoundaryWidthTag.W32)
    | PhgTypeKind.UInt32 -> struct (BoundaryCarrierTag.Uint, int BoundaryWidthTag.W32)
    | PhgTypeKind.Int64 -> struct (BoundaryCarrierTag.Sint, int BoundaryWidthTag.W64)
    | PhgTypeKind.UInt64 -> struct (BoundaryCarrierTag.Uint, int BoundaryWidthTag.W64)
    | PhgTypeKind.Int | PhgTypeKind.NativeInt -> struct (BoundaryCarrierTag.Sint, regWTag)
    | PhgTypeKind.UInt | PhgTypeKind.UNativeInt -> struct (BoundaryCarrierTag.Uint, regWTag)
    | PhgTypeKind.Float32 -> struct (BoundaryCarrierTag.Float, int BoundaryWidthTag.W32)
    | PhgTypeKind.Float64 -> struct (BoundaryCarrierTag.Float, int BoundaryWidthTag.W64)
    | PhgTypeKind.Bool -> struct (BoundaryCarrierTag.Bool, 0)
    | PhgTypeKind.Unit | PhgTypeKind.Void -> struct (BoundaryCarrierTag.Void, 0)
    | PhgTypeKind.Char -> struct (BoundaryCarrierTag.Uint, int BoundaryWidthTag.W16)
    | PhgTypeKind.FnPtr -> struct (BoundaryCarrierTag.FnEntry, -1)
    | PhgTypeKind.Option ->
        let inner = ts.Find(ts.Data0.[r])
        if ts.KindOf(inner) = PhgTypeKind.FnPtr then struct (BoundaryCarrierTag.FnEntry, -1)
        else struct (BoundaryCarrierTag.OpaqueHandle, 0)
    | _ -> struct (BoundaryCarrierTag.OpaqueHandle, 0)

/// Infer a `PhgBoundaryCallbackSig` from a `FnPtr<'F>` or `Option<FnPtr<'F>>` PHG type.
let private inferCallbackSigFromPhgType (ts: PhgTypeStore) (platform: PlatformProfile) (store: PhgBoundaryStore) (tyId: int) : int =
    let mutable cur = ts.Find(tyId)
    if ts.KindOf(cur) = PhgTypeKind.Option then cur <- ts.Find(ts.Data0.[cur])
    if ts.KindOf(cur) = PhgTypeKind.FnPtr then cur <- ts.Find(ts.Data0.[cur])
    let pC = ResizeArray<byte>(4)
    let pA = ResizeArray<int>(4)
    let mutable guard = 0
    while ts.KindOf(cur) = PhgTypeKind.Fun && guard < 16 do
        let dom = ts.Find(ts.Data0.[cur])
        if ts.KindOf(dom) = PhgTypeKind.Tuple then
            let s = ts.Data0.[dom]
            let n = ts.Data1.[dom]
            for j = 0 to n - 1 do
                let struct (c, w) = inferCarrierFromPhgType ts platform ts.Args.[s + j]
                pC.Add(c); pA.Add(w)
        elif ts.KindOf(dom) <> PhgTypeKind.Unit then
            let struct (c, w) = inferCarrierFromPhgType ts platform dom
            pC.Add(c); pA.Add(w)
        cur <- ts.Find(ts.Data1.[cur])
        guard <- guard + 1
    let struct (rC, rW) = inferCarrierFromPhgType ts platform cur
    store.AddCallbackSig(pC.ToArray(), pA.ToArray(), rC, rW)

/// Extract all `AttributeList` nodes wrapping a parameter pattern, plus its binding identifier name.
let private inspectParamPattern (a: inref<ParseArena>) (patId: int) : struct (string * int[]) =
    let attrLists = ResizeArray<int>(2)
    let mutable cur = patId
    let mutable name = ""
    let mutable guard = 0
    while cur >= 0 && cur < a.NodeCount && guard < 16 do
        guard <- guard + 1
        let p = a.Nodes.[cur]
        match byte (p.Header &&& 0xFF) with
        | NodeKind.PatAttrib ->
            if p.Left >= 0 then attrLists.Add(p.Left)
            cur <- p.Right
        | NodeKind.PatParen ->
            cur <- p.Left
        | NodeKind.PatTyped ->
            cur <- p.Left
        | NodeKind.PatNamed ->
            if p.Token >= 0 && p.Token < a.TokenCount then
                name <- Encoding.UTF8.GetString(a.TokenSpan(p.Token))
            cur <- -1
        | NodeKind.PatLongIdent ->
            let tok = if p.Right >= 1 then a.Extra.[p.Left + p.Right - 1] else p.Token
            if tok >= 0 && tok < a.TokenCount then
                name <- Encoding.UTF8.GetString(a.TokenSpan(tok))
            cur <- -1
        | _ -> cur <- -1
    struct (name, attrLists.ToArray())

/// Extract the binding short name and raw Clef parameter pattern node IDs from a `Binding`'s `headPat`.
let private extractBindingHead (a: inref<ParseArena>) (headPatId: int) : struct (string * int[] * bool) =
    let mutable cur = headPatId
    let mutable guard = 0
    while cur >= 0 && cur < a.NodeCount && guard < 8 && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.PatParen do
        cur <- a.Nodes.[cur].Left
        guard <- guard + 1
    if cur < 0 || cur >= a.NodeCount then struct ("", Array.empty, false)
    else
        let hp = a.Nodes.[cur]
        let hk = byte (hp.Header &&& 0xFF)
        let hfl = byte ((hp.Header >>> 8) &&& 0xFF)
        if hk = NodeKind.PatLongIdent && hfl = 2uy && hp.Right >= 1 then
            let fnPat = a.Extra.[hp.Left]
            let struct (fnName, _) = inspectParamPattern &a fnPat
            let rawCnt = hp.Right - 1
            if rawCnt = 1 then
                let p0 = a.Extra.[hp.Left + 1]
                if p0 >= 0 && p0 < a.NodeCount then
                    let p0n = a.Nodes.[p0]
                    let p0k = byte (p0n.Header &&& 0xFF)
                    if p0k = NodeKind.PatParen && p0n.Left < 0 then
                        // Unit parameter `let f () = ...`
                        struct (fnName, Array.empty, true)
                    elif p0k = NodeKind.PatParen && p0n.Left >= 0 && byte (a.Nodes.[p0n.Left].Header &&& 0xFF) = NodeKind.PatTuple then
                        let tup = a.Nodes.[p0n.Left]
                        let arr = Array.zeroCreate<int> tup.Right
                        for i = 0 to tup.Right - 1 do arr.[i] <- a.Extra.[tup.Left + i]
                        struct (fnName, arr, false)
                    else
                        struct (fnName, [| p0 |], false)
                else struct (fnName, Array.empty, false)
            else
                let arr = Array.zeroCreate<int> rawCnt
                for i = 0 to rawCnt - 1 do arr.[i] <- a.Extra.[hp.Left + 1 + i]
                struct (fnName, arr, false)
        else
            let struct (fnName, _) = inspectParamPattern &a cur
            struct (fnName, Array.empty, false)

/// Parse a comma/semicolon-separated string list (e.g. `"sqlite3_step;sqlite3_reset"` or `"stmt,col"`).
let private splitList (s: string) : string[] =
    if String.IsNullOrWhiteSpace s then Array.empty
    else
        s.Split([| ','; ';' |], StringSplitOptions.RemoveEmptyEntries)
        |> Array.map (fun x -> x.Trim())
        |> Array.filter (fun x -> x.Length > 0)

/// Parse an invalidator spec `"fnName"` or `"fnName:paramOrd"`.
let private parseInvalidatorSpec (spec: string) : struct (string * int) =
    let idx = spec.IndexOf(':')
    if idx > 0 && idx + 1 < spec.Length then
        match Int32.TryParse(spec.Substring(idx + 1).Trim()) with
        | true, ord -> struct (spec.Substring(0, idx).Trim(), ord)
        | _ -> struct (spec.Trim(), 0)
    else struct (spec.Trim(), 0)

type private FixedSlotSpec = {
    CSlot: int
    CarrierTag: byte
    WidthOrAux: int
    Value: int64
}

type private DeferredExternRefs = {
    ExtId: int
    FileIdx: int
    BindingLocalId: int
    BindingG: int
    ParamNameToCSlot: Dictionary<string, int>
    CSlotToNodeG: int[]
    CompanionFn: string option
    CompanionArgNames: string[]
    RetExtentTag: byte
    RetLifetimeTag: byte
    OwnedReleaseFn: string option
    OwnedReleaseParam: string option
    BorrowedOwnerParam: string option
    InvalidatorSpecs: ResizeArray<struct (string * int)>
}

/// Hydrate pure 5-primitive `.clef` boundary attributes directly into `rev.Boundaries` (`PhgBoundaryStore`)
/// and emit `PhgEdgeClass.Boundary` edges into `revWs.Edges`.
/// Returns updated `struct (edgeCount, semanticEdgeCount)`.
let hydrate
    (ws: CompilerWorkspace)
    (arenas: ParseArena[])
    (platform: PlatformProfile)
    (rev: PhgRevision)
    (edgeCount0: int)
    (semanticEdgeCount0: int) : struct (int * int) =
    let revWs = ws.RevWs
    let boundaries = revWs.Boundaries
    boundaries.Reset()
    let ts = rev.Types
    let mutable edgeCount = edgeCount0
    let mutable semanticEdgeCount = semanticEdgeCount0

    let addBoundaryEdge (role: byte) (srcNodeG: int) (dstNodeG: int) =
        if srcNodeG >= 0 && dstNodeG >= 0 && srcNodeG < rev.TotalNodeCount && dstNodeG < rev.TotalNodeCount then
            revWs.EnsureEdgeCapacity(edgeCount + 1, edgeCount)
            revWs.Edges.[edgeCount] <- PhgEdge(PhgEdgeClass.Boundary, role, 0, dstNodeG, srcNodeG, 1)
            edgeCount <- edgeCount + 1
            semanticEdgeCount <- semanticEdgeCount + 1

    let diagErr (code: int) (fileIdx: int) (localNodeId: int) =
        ws.AddDiag(code, CompilerSeverity.Error, fileIdx, localNodeId, 0)

    let posArgs = ResizeArray<int>(8)
    let namedArgs = Dictionary<string, int>(StringComparer.Ordinal)
    let structByName = Dictionary<string, int>(StringComparer.Ordinal)
    let hypById = Dictionary<string, int>(StringComparer.Ordinal)
    let externByName = Dictionary<string, int>(StringComparer.Ordinal)
    let externBindingG = ResizeArray<int>(32)
    let deferred = ResizeArray<DeferredExternRefs>(16)

    let getOrAddHypothesis (id: string) (ver: string) (src: string) : int =
        match hypById.TryGetValue(id) with
        | true, hid -> hid
        | false, _ ->
            let hid = boundaries.AddHypothesis(id, ver, src)
            hypById.[id] <- hid
            hid

    // Build fallback top-level attribute map for anonymous-module first declarations
    let firstDeclFallbackAttrs = Dictionary<int64, int>()
    for f = 0 to rev.FileCount - 1 do
        let a = &arenas.[f]
        for nid = 0 to a.NodeCount - 1 do
            let n = a.Nodes.[nid]
            if byte (n.Header &&& 0xFF) = NodeKind.Module && n.Right >= 3 then
                let nameId = a.Extra.[n.Left]
                let modAttrs = a.Extra.[n.Left + 1]
                if nameId < 0 && modAttrs >= 0 then
                    let firstDecl = a.Extra.[n.Left + 2]
                    if firstDecl >= 0 && firstDecl < a.NodeCount then
                        let fd = a.Nodes.[firstDecl]
                        let fk = byte (fd.Header &&& 0xFF)
                        if (fk = NodeKind.LetDecl || fk = NodeKind.TypesDecl) && fd.Right >= 1 then
                            let innerId = a.Extra.[fd.Left]
                            firstDeclFallbackAttrs.[(int64 f <<< 32) ||| int64 innerId] <- modAttrs
                        elif fk = NodeKind.ValDecl then
                            firstDeclFallbackAttrs.[(int64 f <<< 32) ||| int64 firstDecl] <- modAttrs

    let getFallbackAttrs (f: int) (nid: int) : int =
        match firstDeclFallbackAttrs.TryGetValue((int64 f <<< 32) ||| int64 nid) with
        | true, al -> al
        | false, _ -> -1

    // ------------------------------------------------------------------------
    // Pass 1a: Hydrate `[<AbiStruct(...)>]` / `[<AbiUnion(...)>]` type layouts
    // ------------------------------------------------------------------------
    for f = 0 to rev.FileCount - 1 do
        let a = &arenas.[f]
        for nid = 0 to a.NodeCount - 1 do
            let td = a.Nodes.[nid]
            if byte (td.Header &&& 0xFF) = NodeKind.TypeDefn && td.Right >= 2 then
                let rawAttrs = if td.Right >= 5 then a.Extra.[td.Left + 4] else -1
                let attrsId = if rawAttrs >= 0 then rawAttrs else getFallbackAttrs f nid
                if attrsId >= 0 && attrsId < a.NodeCount && byte (a.Nodes.[attrsId].Header &&& 0xFF) = NodeKind.AttributeList then
                    let al = a.Nodes.[attrsId]
                    let mutable isStructAttr = false
                    let mutable isUnion = false
                    let mutable mayAlias = false
                    let mutable sSize = 0
                    let mutable sAlign = 0
                    let mutable aliasName = ""
                    let mutable hasLayout = false
                    for i = 0 to al.Right - 1 do
                        let attrId = a.Extra.[al.Left + i]
                        match getAttrName &a attrId with
                        | Some "AbiStruct" | Some "AbiUnion" as nm ->
                            isStructAttr <- true
                            isUnion <- (nm = Some "AbiUnion")
                            hasLayout <- true
                            decomposeAttrArgs &a a.Nodes.[attrId].Right posArgs namedArgs
                            let mutable posIdx = 0
                            if posArgs.Count >= 1 then
                                match tryReadString &a posArgs.[0] with
                                | Some s -> aliasName <- s; posIdx <- 1
                                | None -> ()
                            match namedArgs.TryGetValue("Size") with
                            | true, v -> match tryReadInt64 &a v with Some x -> sSize <- int x | None -> ()
                            | _ -> if posArgs.Count > posIdx then match tryReadInt64 &a posArgs.[posIdx] with Some x -> sSize <- int x | None -> ()
                            match namedArgs.TryGetValue("Align") with
                            | true, v -> match tryReadInt64 &a v with Some x -> sAlign <- int x | None -> ()
                            | _ -> if posArgs.Count > posIdx + 1 then match tryReadInt64 &a posArgs.[posIdx + 1] with Some x -> sAlign <- int x | None -> ()
                            match namedArgs.TryGetValue("MayAlias") with
                            | true, v -> match tryReadBool &a v with Some b -> mayAlias <- b | None -> ()
                            | _ -> ()
                        | _ -> ()
                    if isStructAttr && hasLayout then
                        let nameId = a.Extra.[td.Left]
                        let reprId = a.Extra.[td.Left + 1]
                        let typeName = defaultArg (tryReadIdentTail &a nameId) ""
                        let fieldList = ResizeArray<PhgBoundaryField>(8)
                        let mutable autoOff = 0
                        let mutable autoMaxAl = 1
                        if reprId >= 0 && reprId < a.NodeCount && byte (a.Nodes.[reprId].Header &&& 0xFF) = NodeKind.ReprRecord then
                            let rn = a.Nodes.[reprId]
                            for j = 0 to rn.Right - 1 do
                                let rfId = a.Extra.[rn.Left + j]
                                if rfId >= 0 && rfId < a.NodeCount then
                                    let rf = a.Nodes.[rfId]
                                    let fTokIdx = rf.Header >>> 16
                                    let fName = if fTokIdx >= 0 && fTokIdx < a.TokenCount then Encoding.UTF8.GetString(a.TokenSpan(fTokIdx)) else ""
                                    let fAttrs = rf.Right
                                    let mutable fOff = 0
                                    let mutable fSz = 0
                                    let mutable fAl = 0
                                    let mutable fCTag = BoundaryCarrierTag.Sint
                                    let mutable fAux = int BoundaryWidthTag.W64
                                    let mutable fAcc = BoundaryAccessTag.ReadWrite
                                    let mutable hasFieldSpec = false
                                    if fAttrs >= 0 && fAttrs < a.NodeCount && byte (a.Nodes.[fAttrs].Header &&& 0xFF) = NodeKind.AttributeList then
                                        let fal = a.Nodes.[fAttrs]
                                        for k = 0 to fal.Right - 1 do
                                            let faId = a.Extra.[fal.Left + k]
                                            match getAttrName &a faId with
                                            | Some "AbiField" ->
                                                hasFieldSpec <- true
                                                decomposeAttrArgs &a a.Nodes.[faId].Right posArgs namedArgs
                                                match namedArgs.TryGetValue("Offset") with
                                                | true, v -> match tryReadInt64 &a v with Some x -> fOff <- int x | None -> ()
                                                | _ -> if posArgs.Count >= 1 then match tryReadInt64 &a posArgs.[0] with Some x -> fOff <- int x | None -> ()
                                                match namedArgs.TryGetValue("Size") with
                                                | true, v -> match tryReadInt64 &a v with Some x -> fSz <- int x | None -> ()
                                                | _ -> if posArgs.Count >= 2 then match tryReadInt64 &a posArgs.[1] with Some x -> fSz <- int x | None -> ()
                                                match namedArgs.TryGetValue("Align") with
                                                | true, v -> match tryReadInt64 &a v with Some x -> fAl <- int x | None -> ()
                                                | _ -> if posArgs.Count >= 3 then match tryReadInt64 &a posArgs.[2] with Some x -> fAl <- int x | None -> ()
                                                match namedArgs.TryGetValue("Carrier") with
                                                | true, v ->
                                                    match tryParseCarrierExpr &a v structByName with
                                                    | Ok (struct (ct, aux)) -> fCTag <- ct; fAux <- aux
                                                    | Error _ -> diagErr CompilerDiagCode.InvalidAbiWidth f rfId
                                                | _ -> ()
                                            | Some "Abi" ->
                                                hasFieldSpec <- true
                                                decomposeAttrArgs &a a.Nodes.[faId].Right posArgs namedArgs
                                                if posArgs.Count >= 1 then
                                                    match tryParseCarrierExpr &a posArgs.[0] structByName with
                                                    | Ok (struct (ct, aux)) ->
                                                        fCTag <- ct; fAux <- aux
                                                        let bits =
                                                            match ct with
                                                            | BoundaryCarrierTag.Sint | BoundaryCarrierTag.Uint | BoundaryCarrierTag.Float ->
                                                                match byte aux with
                                                                | BoundaryWidthTag.W8 -> 8 | BoundaryWidthTag.W16 -> 16 | BoundaryWidthTag.W32 -> 32 | _ -> 64
                                                            | BoundaryCarrierTag.Bool -> 8
                                                            | _ -> platform.PointerBits
                                                        let sz = max 1 (bits / 8)
                                                        fSz <- sz; fAl <- sz
                                                        let al = max 1 fAl
                                                        if not isUnion then
                                                            autoOff <- (autoOff + al - 1) &&& ~~~(al - 1)
                                                            fOff <- autoOff
                                                            autoOff <- autoOff + fSz
                                                        else
                                                            fOff <- 0
                                                            if fSz > autoOff then autoOff <- fSz
                                                        if al > autoMaxAl then autoMaxAl <- al
                                                    | Error _ -> diagErr CompilerDiagCode.InvalidAbiWidth f rfId
                                            | _ -> ()
                                    if hasFieldSpec then
                                        fieldList.Add(PhgBoundaryField(fName, fOff, fSz, fAl, fCTag, fAux, fAcc))
                        if sSize = 0 && autoOff > 0 then
                            sAlign <- max 1 autoMaxAl
                            sSize <- (autoOff + sAlign - 1) &&& ~~~(sAlign - 1)
                        let canonName = if not (String.IsNullOrEmpty aliasName) then aliasName else typeName
                        let sid = boundaries.AddStruct(canonName, sSize, sAlign, isUnion, mayAlias, fieldList.ToArray())
                        if not (String.IsNullOrEmpty typeName) then structByName.[typeName] <- sid
                        if not (String.IsNullOrEmpty aliasName) then structByName.[aliasName] <- sid

    // ------------------------------------------------------------------------
    // Pass 1b: Hydrate `[<FidelityExtern(...)>]` bodyless `val` declarations + 5-primitive attrs
    // ------------------------------------------------------------------------
    for f = 0 to rev.FileCount - 1 do
        let a = &arenas.[f]
        let fileBase = rev.FileNodeBases.[f]
        for nid = 0 to a.NodeCount - 1 do
            let bn = a.Nodes.[nid]
            let bnk = byte (bn.Header &&& 0xFF)
            let bfl = byte ((bn.Header >>> 8) &&& 0xFF)
            let isCallableVal = bnk = NodeKind.ValDecl && (bfl &&& 64uy) <> 0uy && bn.Right >= 4
            let isSimpleVal = bnk = NodeKind.ValDecl && (bfl &&& 192uy) = 0uy
            if isCallableVal || isSimpleVal then
                let rawAttrs = if isCallableVal then a.Extra.[bn.Left + 3] else bn.Right
                let attrsId = if rawAttrs >= 0 then rawAttrs else getFallbackAttrs f nid
                if attrsId >= 0 && attrsId < a.NodeCount && byte (a.Nodes.[attrsId].Header &&& 0xFF) = NodeKind.AttributeList then
                    let al = a.Nodes.[attrsId]
                    let mutable isExtern = false
                    let mutable library = ""
                    let mutable cName = ""
                    let mutable retCarrierOverride : struct (byte * int) option = None
                    let mutable retExtentTag = BoundaryExtentTag.Scalar
                    let mutable retLifetimeTag = BoundaryLifetimeTag.Undeclared
                    let mutable retNullOverride : bool option = None
                    let mutable retHypId = -1
                    let mutable companionFn : string option = None
                    let mutable companionArgs : string[] = Array.empty
                    let mutable ownedReleaseFn : string option = None
                    let mutable ownedReleaseParam : string option = None
                    let mutable borrowedOwnerParam : string option = None
                    let invSpecs = ResizeArray<struct (string * int)>(4)
                    let fixedSlots = ResizeArray<FixedSlotSpec>(2)

                    for i = 0 to al.Right - 1 do
                        let attrId = a.Extra.[al.Left + i]
                        let argNode = a.Nodes.[attrId].Right
                        match getAttrName &a attrId with
                        | Some "FidelityExtern" ->
                            isExtern <- true
                            decomposeAttrArgs &a argNode posArgs namedArgs
                            if posArgs.Count >= 2 then
                                library <- defaultArg (tryReadString &a posArgs.[0]) ""
                                cName <- defaultArg (tryReadString &a posArgs.[1]) ""
                            elif posArgs.Count = 1 then
                                cName <- defaultArg (tryReadString &a posArgs.[0]) ""
                            match namedArgs.TryGetValue("Ret") with
                            | true, v ->
                                match tryParseCarrierExpr &a v structByName with
                                | Ok c -> retCarrierOverride <- Some c
                                | Error _ -> diagErr CompilerDiagCode.InvalidAbiWidth f attrId
                            | _ -> ()
                        | Some "ReturnAbi" | Some "RetAbi" ->
                            decomposeAttrArgs &a argNode posArgs namedArgs
                            if posArgs.Count >= 1 then
                                match tryParseCarrierExpr &a posArgs.[0] structByName with
                                | Ok c -> retCarrierOverride <- Some c
                                | Error _ -> diagErr CompilerDiagCode.InvalidAbiWidth f attrId
                        | Some "Fixed" ->
                            decomposeAttrArgs &a argNode posArgs namedArgs
                            if posArgs.Count >= 3 then
                                match tryReadInt64 &a posArgs.[0], tryParseCarrierExpr &a posArgs.[1] structByName, tryReadInt64 &a posArgs.[2] with
                                | Some slot, Ok (struct (ct, aux)), Some v ->
                                    fixedSlots.Add({ CSlot = int slot; CarrierTag = ct; WidthOrAux = aux; Value = v })
                                | _ -> diagErr CompilerDiagCode.ExternDescriptorMismatch f attrId
                            elif posArgs.Count = 2 then
                                match tryReadInt64 &a posArgs.[0], tryReadInt64 &a posArgs.[1] with
                                | Some slot, Some v ->
                                    fixedSlots.Add({ CSlot = int slot; CarrierTag = BoundaryCarrierTag.OpaqueHandle; WidthOrAux = 0; Value = v })
                                | _ -> diagErr CompilerDiagCode.ExternDescriptorMismatch f attrId
                            else
                                diagErr CompilerDiagCode.ExternDescriptorMismatch f attrId
                        | Some "NullTerminated" | Some "NulTerminated" ->
                            retExtentTag <- BoundaryExtentTag.NulTerminated
                        | Some "Companion" ->
                            decomposeAttrArgs &a argNode posArgs namedArgs
                            if posArgs.Count >= 1 then
                                companionFn <- tryReadString &a posArgs.[0]
                                retExtentTag <- BoundaryExtentTag.CompanionFn
                                if posArgs.Count >= 2 then
                                    let ca = Array.zeroCreate<string> (posArgs.Count - 1)
                                    for j = 0 to ca.Length - 1 do
                                        ca.[j] <-
                                            match tryReadString &a posArgs.[j + 1] with
                                            | Some s -> s
                                            | None ->
                                                match tryReadInt64 &a posArgs.[j + 1] with
                                                | Some n -> $"{n}"
                                                | None -> ""
                                    companionArgs <- ca
                        | Some "OwnedReturn" ->
                            retLifetimeTag <- BoundaryLifetimeTag.OwnedReturn
                            decomposeAttrArgs &a argNode posArgs namedArgs
                            if posArgs.Count >= 1 then
                                ownedReleaseFn <- tryReadString &a posArgs.[0]
                            if posArgs.Count >= 2 then
                                ownedReleaseParam <-
                                    match tryReadString &a posArgs.[1] with
                                    | Some s -> Some s
                                    | None -> tryReadInt64 &a posArgs.[1] |> Option.map (fun n -> $"{n}")
                        | Some "BorrowedFrom" ->
                            retLifetimeTag <- BoundaryLifetimeTag.BorrowedFrom
                            decomposeAttrArgs &a argNode posArgs namedArgs
                            if posArgs.Count >= 1 then
                                borrowedOwnerParam <- tryReadString &a posArgs.[0]
                            match namedArgs.TryGetValue("Extent") with
                            | true, v ->
                                match tryReadIdentTail &a v with
                                | Some "NullTerminated" | Some "NulTerminated" -> retExtentTag <- BoundaryExtentTag.NulTerminated
                                | _ -> ()
                            | _ -> ()
                            match namedArgs.TryGetValue("Companion") with
                            | true, v ->
                                companionFn <- tryReadString &a v
                                retExtentTag <- BoundaryExtentTag.CompanionFn
                            | _ -> ()
                            match namedArgs.TryGetValue("CompanionArgs") with
                            | true, v ->
                                match tryReadString &a v with
                                | Some s -> companionArgs <- splitList s
                                | None -> ()
                            | _ -> ()
                            match namedArgs.TryGetValue("InvalidatedBy") with
                            | true, v ->
                                match tryReadString &a v with
                                | Some s ->
                                    for item in splitList s do
                                        invSpecs.Add(parseInvalidatorSpec item)
                                | None -> ()
                            | _ -> ()
                        | Some "InvalidatedBy" ->
                            decomposeAttrArgs &a argNode posArgs namedArgs
                            if posArgs.Count >= 1 then
                                match tryReadString &a posArgs.[0] with
                                | Some fn ->
                                    let ord =
                                        if posArgs.Count >= 2 then defaultArg (tryReadInt64 &a posArgs.[1] |> Option.map int) 0
                                        else 0
                                    invSpecs.Add(struct (fn, ord))
                                | None -> ()
                        | Some "DuringCall" ->
                            retLifetimeTag <- BoundaryLifetimeTag.DuringCall
                        | Some "ProcessExit" ->
                            retLifetimeTag <- BoundaryLifetimeTag.ProcessExit
                        | Some "RetainedUntil" ->
                            retLifetimeTag <- BoundaryLifetimeTag.RetainedUntil
                            decomposeAttrArgs &a argNode posArgs namedArgs
                            if posArgs.Count >= 1 then borrowedOwnerParam <- tryReadString &a posArgs.[0]
                            if posArgs.Count >= 2 then
                                match tryReadString &a posArgs.[1] with
                                | Some fn -> invSpecs.Add(parseInvalidatorSpec fn)
                                | None -> ()
                        | Some "Hypothesis" ->
                            decomposeAttrArgs &a argNode posArgs namedArgs
                            let hid = if posArgs.Count >= 1 then defaultArg (tryReadString &a posArgs.[0]) "" else ""
                            let ver = if posArgs.Count >= 2 then defaultArg (tryReadString &a posArgs.[1]) "" else ""
                            let src = if posArgs.Count >= 3 then defaultArg (tryReadString &a posArgs.[2]) "" else ""
                            if not (String.IsNullOrEmpty hid) then
                                retHypId <- getOrAddHypothesis hid ver src
                        | Some "Nullable" ->
                            retNullOverride <- Some true
                            decomposeAttrArgs &a argNode posArgs namedArgs
                            if posArgs.Count >= 1 then
                                match tryReadString &a posArgs.[0] with
                                | Some hid when not (String.IsNullOrEmpty hid) ->
                                    retHypId <- getOrAddHypothesis hid "" "attribute"
                                | _ -> ()
                        | _ -> ()

                    if isExtern && isSimpleVal then
                        // Fail closed on C FFI boundary: non-function `[<FidelityExtern>] val x : T` is rejected until C data-symbol ABI is specified.
                        diagErr CompilerDiagCode.BoundaryContractViolation f nid
                    elif isExtern then
                        let headPat = a.Extra.[bn.Left]
                        let struct (bindingName, paramNodes, isUnitParam) = extractBindingHead &a headPat
                        if String.IsNullOrEmpty cName then cName <- bindingName
                        let bindingG = fileBase + nid
                        let bindTy = rev.NodeType.[bindingG]
                        // Walk Fun arrows of binding type to obtain return type & parameter types
                        let mutable curTy = ts.Find(bindTy)
                        let fnParamTys = ResizeArray<int>(paramNodes.Length)
                        let mutable gWalk = 0
                        while ts.KindOf(curTy) = PhgTypeKind.Fun && gWalk < 32 do
                            fnParamTys.Add(ts.Find(ts.Data0.[curTy]))
                            curTy <- ts.Find(ts.Data1.[curTy])
                            gWalk <- gWalk + 1
                        let retTy = curTy

                        let struct (retCarrierTag, retWidthOrAux) =
                            match retCarrierOverride with
                            | Some c -> c
                            | None -> inferCarrierFromPhgType ts platform retTy

                        let retNullTag =
                            match retNullOverride with
                            | Some true -> BoundaryNullabilityTag.Nullable
                            | Some false -> BoundaryNullabilityTag.NonNull
                            | None ->
                                if ts.KindOf(retTy) = PhgTypeKind.Option then BoundaryNullabilityTag.Nullable
                                else BoundaryNullabilityTag.NonNull

                        // Parse each Clef parameter pattern & its attributes
                        let clefCount = if isUnitParam then 1 else paramNodes.Length
                        let clefParamNames = Array.zeroCreate<string> paramNodes.Length
                        let clefParamRows = Array.zeroCreate<PhgBoundaryParam> paramNodes.Length
                        let clefCountedByRef : string option[] = Array.create paramNodes.Length None

                        for pi = 0 to paramNodes.Length - 1 do
                            let pLocal = paramNodes.[pi]
                            let pG = fileBase + pLocal
                            let pTy =
                                let t0 = if pG >= 0 && pG < rev.TotalNodeCount then ts.Find(rev.NodeType.[pG]) else PrimType.Unknown
                                if ts.KindOf(t0) <> PhgTypeKind.Unknown then t0
                                elif pi < fnParamTys.Count then fnParamTys.[pi]
                                else PrimType.Unknown
                            let struct (pName, pAttrLists) = inspectParamPattern &a pLocal
                            clefParamNames.[pi] <- pName

                            let struct (infC, infW) = inferCarrierFromPhgType ts platform pTy
                            let mutable pCarrier = infC
                            let mutable pAux = infW
                            let mutable pRole = BoundaryRoleTag.ByValue
                            let mutable pAccess = BoundaryAccessTag.ReadWrite
                            let mutable pExtent =
                                if ts.KindOf(pTy) = PhgTypeKind.String then BoundaryExtentTag.NulTerminated
                                else BoundaryExtentTag.Scalar
                            let mutable pNull =
                                if ts.KindOf(pTy) = PhgTypeKind.Option then BoundaryNullabilityTag.Nullable
                                else BoundaryNullabilityTag.NonNull
                            let mutable pHypId = -1
                            let mutable explicitCbSig = -1

                            for ali = 0 to pAttrLists.Length - 1 do
                                let palId = pAttrLists.[ali]
                                if palId >= 0 && palId < a.NodeCount && byte (a.Nodes.[palId].Header &&& 0xFF) = NodeKind.AttributeList then
                                    let pal = a.Nodes.[palId]
                                    for ai = 0 to pal.Right - 1 do
                                        let paId = a.Extra.[pal.Left + ai]
                                        let paArg = a.Nodes.[paId].Right
                                        match getAttrName &a paId with
                                        | Some "Abi" ->
                                            decomposeAttrArgs &a paArg posArgs namedArgs
                                            if posArgs.Count = 1 then
                                                match tryParseCarrierExpr &a posArgs.[0] structByName with
                                                | Ok (struct (ct, aux)) -> pCarrier <- ct; pAux <- aux
                                                | Error _ -> diagErr CompilerDiagCode.InvalidAbiWidth f paId
                                            elif posArgs.Count >= 2 then
                                                // Support `[<Abi(Sint, 32)>]` and fail-closed `[<Abi(Sint, 0)>]`
                                                match tryReadIdentTail &a posArgs.[0], tryReadInt64 &a posArgs.[1] with
                                                | Some ("Sint" | "Signed"), Some b ->
                                                    let wt = tryWidthTagOfBits (int b)
                                                    if wt >= 0 then pCarrier <- BoundaryCarrierTag.Sint; pAux <- wt
                                                    else diagErr CompilerDiagCode.InvalidAbiWidth f paId
                                                | Some ("Uint" | "Unsigned"), Some b ->
                                                    let wt = tryWidthTagOfBits (int b)
                                                    if wt >= 0 then pCarrier <- BoundaryCarrierTag.Uint; pAux <- wt
                                                    else diagErr CompilerDiagCode.InvalidAbiWidth f paId
                                                | Some "Float", Some 32L -> pCarrier <- BoundaryCarrierTag.Float; pAux <- int BoundaryWidthTag.W32
                                                | Some "Float", Some 64L -> pCarrier <- BoundaryCarrierTag.Float; pAux <- int BoundaryWidthTag.W64
                                                | _ -> diagErr CompilerDiagCode.InvalidAbiWidth f paId
                                            else
                                                diagErr CompilerDiagCode.InvalidAbiWidth f paId
                                        | Some "ByValue" ->
                                            pRole <- BoundaryRoleTag.ByValue
                                        | Some "AbiStruct" ->
                                            decomposeAttrArgs &a paArg posArgs namedArgs
                                            if posArgs.Count >= 1 then
                                                match tryReadString &a posArgs.[0] with
                                                | Some nm ->
                                                    match structByName.TryGetValue(nm) with
                                                    | true, sid -> pCarrier <- BoundaryCarrierTag.Struct; pAux <- sid
                                                    | false, _ -> diagErr CompilerDiagCode.ExternDescriptorMismatch f paId
                                                | None -> diagErr CompilerDiagCode.ExternDescriptorMismatch f paId
                                            else diagErr CompilerDiagCode.ExternDescriptorMismatch f paId
                                        | Some "ByRef" ->
                                            pRole <- BoundaryRoleTag.ByRef
                                            decomposeAttrArgs &a paArg posArgs namedArgs
                                            if posArgs.Count >= 1 then
                                                match tryReadIdentTail &a posArgs.[0] with
                                                | Some "ReadOnly" -> pAccess <- BoundaryAccessTag.ReadOnly
                                                | Some "WriteOnly" -> pAccess <- BoundaryAccessTag.WriteOnly
                                                | Some "ReadWrite" -> pAccess <- BoundaryAccessTag.ReadWrite
                                                | _ -> diagErr CompilerDiagCode.ExternDescriptorMismatch f paId
                                            else
                                                pAccess <- BoundaryAccessTag.ReadWrite
                                        | Some "NullTerminated" | Some "NulTerminated" ->
                                            pExtent <- BoundaryExtentTag.NulTerminated
                                        | Some "CountedBy" ->
                                            decomposeAttrArgs &a paArg posArgs namedArgs
                                            if posArgs.Count >= 1 then
                                                match tryReadString &a posArgs.[0] with
                                                | Some nm -> clefCountedByRef.[pi] <- Some nm
                                                | None ->
                                                    match tryReadInt64 &a posArgs.[0] with
                                                    | Some ord -> clefCountedByRef.[pi] <- Some $"{ord}"
                                                    | None -> diagErr CompilerDiagCode.ExternDescriptorMismatch f paId
                                            else diagErr CompilerDiagCode.ExternDescriptorMismatch f paId
                                        | Some "Callback" ->
                                            decomposeAttrArgs &a paArg posArgs namedArgs
                                            let cbC = ResizeArray<byte>(posArgs.Count)
                                            let cbA = ResizeArray<int>(posArgs.Count)
                                            let mutable cbOk = true
                                            for ci = 0 to posArgs.Count - 1 do
                                                match tryParseCarrierExpr &a posArgs.[ci] structByName with
                                                | Ok (struct (ct, aux)) -> cbC.Add(ct); cbA.Add(aux)
                                                | Error _ -> cbOk <- false; diagErr CompilerDiagCode.InvalidAbiWidth f paId
                                            let mutable cbRetC = BoundaryCarrierTag.Void
                                            let mutable cbRetA = 0
                                            match namedArgs.TryGetValue("Ret") with
                                            | true, rv ->
                                                match tryParseCarrierExpr &a rv structByName with
                                                | Ok (struct (ct, aux)) -> cbRetC <- ct; cbRetA <- aux
                                                | Error _ -> cbOk <- false; diagErr CompilerDiagCode.InvalidAbiWidth f paId
                                            | _ -> ()
                                            if cbOk then
                                                explicitCbSig <- boundaries.AddCallbackSig(cbC.ToArray(), cbA.ToArray(), cbRetC, cbRetA)
                                                pCarrier <- BoundaryCarrierTag.FnEntry
                                                pAux <- explicitCbSig
                                        | Some "Nullable" ->
                                            pNull <- BoundaryNullabilityTag.Nullable
                                            decomposeAttrArgs &a paArg posArgs namedArgs
                                            if posArgs.Count >= 1 then
                                                match tryReadString &a posArgs.[0] with
                                                | Some hid when not (String.IsNullOrEmpty hid) ->
                                                    pHypId <- getOrAddHypothesis hid "" "attribute"
                                                | _ -> ()
                                        | _ -> ()

                            if pCarrier = BoundaryCarrierTag.FnEntry && pAux < 0 then
                                pAux <- inferCallbackSigFromPhgType ts platform boundaries pTy

                            clefParamRows.[pi] <-
                                PhgBoundaryParam(pCarrier, pAux, pRole, pAccess, pExtent, -1, pNull, pHypId, 0L, pi)

                        // Merge `[<Fixed(cSlot, Carrier, value)>]` into C ABI parameter slots
                        let totalCParams = paramNodes.Length + fixedSlots.Count
                        let cRows = Array.zeroCreate<PhgBoundaryParam> totalCParams
                        let occupied = Array.zeroCreate<bool> totalCParams
                        let cSlotToNodeG = Array.create totalCParams -1
                        let clefToCSlot = Array.create paramNodes.Length -1
                        let paramNameToCSlot = Dictionary<string, int>(StringComparer.Ordinal)

                        for fi = 0 to fixedSlots.Count - 1 do
                            let fs = fixedSlots.[fi]
                            if fs.CSlot < 0 || fs.CSlot >= totalCParams || occupied.[fs.CSlot] then
                                diagErr CompilerDiagCode.ExternDescriptorMismatch f nid
                            else
                                occupied.[fs.CSlot] <- true
                                cRows.[fs.CSlot] <-
                                    PhgBoundaryParam(
                                        fs.CarrierTag, fs.WidthOrAux,
                                        BoundaryRoleTag.FixedConst, BoundaryAccessTag.ReadOnly,
                                        BoundaryExtentTag.Scalar, -1,
                                        BoundaryNullabilityTag.NonNull, -1, fs.Value, -1)

                        let mutable nextSlot = 0
                        for pi = 0 to paramNodes.Length - 1 do
                            while nextSlot < totalCParams && occupied.[nextSlot] do
                                nextSlot <- nextSlot + 1
                            if nextSlot < totalCParams then
                                occupied.[nextSlot] <- true
                                cRows.[nextSlot] <- clefParamRows.[pi]
                                clefToCSlot.[pi] <- nextSlot
                                cSlotToNodeG.[nextSlot] <- fileBase + paramNodes.[pi]
                                if not (String.IsNullOrEmpty clefParamNames.[pi]) then
                                    paramNameToCSlot.[clefParamNames.[pi]] <- nextSlot

                        // Resolve `[<CountedBy("paramName")>]` against C slots & emit `BoundaryCount` edges!
                        for pi = 0 to paramNodes.Length - 1 do
                            match clefCountedByRef.[pi] with
                            | None -> ()
                            | Some targetRef ->
                                let mySlot = clefToCSlot.[pi]
                                let targetSlot =
                                    match paramNameToCSlot.TryGetValue(targetRef) with
                                    | true, s -> s
                                    | false, _ ->
                                        match Int32.TryParse(targetRef) with
                                        | true, ord -> ord
                                        | _ -> -1
                                if targetSlot < 0 || targetSlot >= totalCParams || targetSlot = mySlot ||
                                   not (isIntegerCarrierTag cRows.[targetSlot].CarrierTag) then
                                    diagErr CompilerDiagCode.ExternDescriptorMismatch f paramNodes.[pi]
                                else
                                    let p = cRows.[mySlot]
                                    cRows.[mySlot] <-
                                        PhgBoundaryParam(
                                            p.CarrierTag, p.WidthOrAux, p.RoleTag, p.AccessTag,
                                            BoundaryExtentTag.CountedByParam, targetSlot,
                                            p.NullabilityTag, p.HypothesisId, p.FixedValue, p.ClefParamOrd)
                                    addBoundaryEdge PhgEdgeRole.BoundaryCount cSlotToNodeG.[mySlot] cSlotToNodeG.[targetSlot]

                        let hasDeferred =
                            companionFn.IsSome || ownedReleaseFn.IsSome || borrowedOwnerParam.IsSome || invSpecs.Count > 0

                        let extId =
                            boundaries.AddExtern(
                                bindingG, library, cName, cRows, clefCount,
                                retCarrierTag, retWidthOrAux,
                                (if companionFn.IsSome then BoundaryExtentTag.Scalar else retExtentTag), -1, Array.empty,
                                (if ownedReleaseFn.IsSome || borrowedOwnerParam.IsSome then BoundaryLifetimeTag.Undeclared else retLifetimeTag),
                                -1, -1, retNullTag, retHypId, Array.empty)

                        externBindingG.Add(bindingG)
                        if not (String.IsNullOrEmpty bindingName) && not (externByName.ContainsKey bindingName) then
                            externByName.[bindingName] <- extId
                        if not (String.IsNullOrEmpty cName) && not (externByName.ContainsKey cName) then
                            externByName.[cName] <- extId

                        if hasDeferred then
                            deferred.Add({
                                ExtId = extId
                                FileIdx = f
                                BindingLocalId = nid
                                BindingG = bindingG
                                ParamNameToCSlot = paramNameToCSlot
                                CSlotToNodeG = cSlotToNodeG
                                CompanionFn = companionFn
                                CompanionArgNames = companionArgs
                                RetExtentTag = retExtentTag
                                RetLifetimeTag = retLifetimeTag
                                OwnedReleaseFn = ownedReleaseFn
                                OwnedReleaseParam = ownedReleaseParam
                                BorrowedOwnerParam = borrowedOwnerParam
                                InvalidatorSpecs = invSpecs
                            })

    // ------------------------------------------------------------------------
    // Pass 2: Cross-extern resolution (Companion, OwnedReturn, BorrowedFrom, InvalidatedBy)
    // ------------------------------------------------------------------------
    for d in deferred do
        let mutable retExtTag = d.RetExtentTag
        let mutable retExtAux = -1
        let compOrds = ResizeArray<int>(d.CompanionArgNames.Length)
        match d.CompanionFn with
        | Some compName ->
            match externByName.TryGetValue(compName) with
            | true, compExtId ->
                retExtTag <- BoundaryExtentTag.CompanionFn
                retExtAux <- compExtId
                for argNm in d.CompanionArgNames do
                    let slot =
                        match d.ParamNameToCSlot.TryGetValue(argNm) with
                        | true, s -> s
                        | false, _ ->
                            match Int32.TryParse(argNm) with
                            | true, ord -> ord
                            | _ -> -1
                    if slot < 0 || slot >= d.CSlotToNodeG.Length then
                        diagErr CompilerDiagCode.ExternDescriptorMismatch d.FileIdx d.BindingLocalId
                    else
                        compOrds.Add(slot)
                addBoundaryEdge PhgEdgeRole.BoundaryCompanion d.BindingG externBindingG.[compExtId]
            | false, _ ->
                diagErr CompilerDiagCode.ExternDescriptorMismatch d.FileIdx d.BindingLocalId
        | None -> ()

        let mutable retLifeTag = d.RetLifetimeTag
        let mutable retOwnerOrRel = -1
        let mutable retRelOrd = -1
        let resolvedInvs = ResizeArray<PhgBoundaryEdgeTarget>(d.InvalidatorSpecs.Count)

        match d.RetLifetimeTag with
        | BoundaryLifetimeTag.OwnedReturn ->
            match d.OwnedReleaseFn with
            | Some relName ->
                match externByName.TryGetValue(relName) with
                | true, relExtId ->
                    let relOrd =
                        match d.OwnedReleaseParam with
                        | Some s ->
                            match Int32.TryParse(s) with
                            | true, ord -> ord
                            | _ -> 0
                        | None -> 0
                    retOwnerOrRel <- relExtId
                    retRelOrd <- relOrd
                    addBoundaryEdge PhgEdgeRole.BoundaryRelease d.BindingG externBindingG.[relExtId]
                | false, _ ->
                    diagErr CompilerDiagCode.ExternDescriptorMismatch d.FileIdx d.BindingLocalId
            | None ->
                diagErr CompilerDiagCode.ExternDescriptorMismatch d.FileIdx d.BindingLocalId
        | BoundaryLifetimeTag.BorrowedFrom | BoundaryLifetimeTag.RetainedUntil ->
            match d.BorrowedOwnerParam with
            | Some ownerName ->
                let ownerSlot =
                    match d.ParamNameToCSlot.TryGetValue(ownerName) with
                    | true, s -> s
                    | false, _ ->
                        match Int32.TryParse(ownerName) with
                        | true, ord -> ord
                        | _ -> -1
                if ownerSlot < 0 || ownerSlot >= d.CSlotToNodeG.Length then
                    diagErr CompilerDiagCode.ExternDescriptorMismatch d.FileIdx d.BindingLocalId
                else
                    retOwnerOrRel <- ownerSlot
                    addBoundaryEdge PhgEdgeRole.BoundaryOwner d.BindingG d.CSlotToNodeG.[ownerSlot]
                    for struct (invName, invOrd) in d.InvalidatorSpecs do
                        match externByName.TryGetValue(invName) with
                        | true, invExtId ->
                            resolvedInvs.Add(PhgBoundaryEdgeTarget(invExtId, invOrd))
                            addBoundaryEdge PhgEdgeRole.BoundaryInvalidator d.BindingG externBindingG.[invExtId]
                        | false, _ ->
                            diagErr CompilerDiagCode.ExternDescriptorMismatch d.FileIdx d.BindingLocalId
            | None ->
                diagErr CompilerDiagCode.ExternDescriptorMismatch d.FileIdx d.BindingLocalId
        | _ -> ()

        boundaries.SetExternLifetimeAndCompanion(
            d.ExtId, retExtTag, retExtAux, compOrds.ToArray(),
            retLifeTag, retOwnerOrRel, retRelOrd, resolvedInvs.ToArray())

    // ------------------------------------------------------------------------
    // Pass 3: Fail-closed Rocq `boundary_store_well_formed` + `struct_layout_wf` gate
    // ------------------------------------------------------------------------
    if boundaries.ExternCount > 0 || boundaries.StructCount > 0 then
        match boundaries.Validate() with
        | Ok () -> ()
        | Error msg ->
            let code =
                if msg.StartsWith("CCS8207", StringComparison.Ordinal) then CompilerDiagCode.InvalidAbiWidth
                else CompilerDiagCode.ExternDescriptorMismatch
            ws.AddDiag(code, CompilerSeverity.Error, 0, -1, 0)

    struct (edgeCount, semanticEdgeCount)
