module ClefCompilerService.NumericInference

open System
open System.Collections.Generic
open System.Runtime.CompilerServices
open ClefArena.SyntaxKinds
open ClefArena.ArenaBuilder
open Fidelity.PHG.GeneratedBoundaryPlan
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgCsrGraph
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgBehavioralStores
open Fidelity.PHG.PhgBoundaryStore
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker

// ============================================================================
// Pure-NTU Full Numeric Width Inference & Real Representation Selection
// Mechanized by `clef-lang-spec/theories/Semantics/NumericWidthInference.v`
// Governs: `spec/width-inference.md`, `spec/numeric-selection.md`, `spec/rounding.md`, `spec/ntu-types.md`
// ============================================================================

/// Minimal native CPU integer carrier width (`8 / 16 / 32 / 64`) + signedness (`isUnsigned = lo >= 0`).
/// Exact 1-to-1 match with Rocq `NumericWidthInference.select_native_carrier`.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let selectNativeCarrier (lo: int64) (hi: int64) : struct (byte * bool) =
    if lo >= 0L then
        if hi <= 255L then struct (8uy, true)
        elif hi <= 65535L then struct (16uy, true)
        elif hi <= 4294967295L then struct (32uy, true)
        else struct (64uy, true)
    else
        if lo >= -128L && hi <= 127L then struct (8uy, false)
        elif lo >= -32768L && hi <= 32767L then struct (16uy, false)
        elif lo >= -2147483648L && hi <= 2147483647L then struct (32uy, false)
        else struct (64uy, false)

/// Widening-with-thresholds upper snap matching Rocq `NumericWidthInference.snap_hi_threshold`.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private snapHiThreshold (hi: int64) : int64 =
    if hi <= 0L then 0L
    elif hi <= 127L then 127L
    elif hi <= 255L then 255L
    elif hi <= 32767L then 32767L
    elif hi <= 65535L then 65535L
    elif hi <= 2147483647L then 2147483647L
    elif hi <= 4294967295L then 4294967295L
    else Int64.MaxValue

/// Widening-with-thresholds lower snap matching Rocq `NumericWidthInference.snap_lo_threshold`.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private snapLoThreshold (lo: int64) : int64 =
    if lo >= 0L then 0L
    elif lo >= -128L then -128L
    elif lo >= -32768L then -32768L
    elif lo >= -2147483648L then -2147483648L
    else Int64.MinValue

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private checkedAdd (a: int64) (b: int64) (res: outref<int64>) : bool =
    if (b > 0L && a > Int64.MaxValue - b) || (b < 0L && a < Int64.MinValue - b) then
        res <- 0L; false
    else
        res <- a + b; true

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private checkedSub (a: int64) (b: int64) (res: outref<int64>) : bool =
    if (b < 0L && a > Int64.MaxValue + b) || (b > 0L && a < Int64.MinValue + b) then
        res <- 0L; false
    else
        res <- a - b; true

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private checkedMul (a: int64) (b: int64) (res: outref<int64>) : bool =
    if a = 0L || b = 0L then res <- 0L; true
    elif (a = Int64.MinValue && b = -1L) || (b = Int64.MinValue && a = -1L) then res <- 0L; false
    else
        let p = a * b
        if p / a <> b then res <- 0L; false
        else res <- p; true

let private tryParseFloat64Utf8 (src: byte[]) (start: int) (len: int) (outVal: outref<float>) : bool =
    if len <= 0 || start < 0 || start + len > src.Length then outVal <- 0.0; false
    else
        let mutable endIdx = start + len
        while endIdx > start && (let c = src.[endIdx - 1] in c = 'f'B || c = 'F'B || c = 'm'B || c = 'M'B) do
            endIdx <- endIdx - 1
        let mutable consumed = 0
        if System.Buffers.Text.Utf8Parser.TryParse(ReadOnlySpan<byte>(src, start, endIdx - start), &outVal, &consumed) && consumed > 0 then
            true
        else
            outVal <- 0.0; false

let private tryCarrierBounds (cTag: byte) (wAux: int) : struct (bool * int64 * int64) =
    match cTag, wAux with
    | BoundaryCarrierTag.Sint, 0 -> struct (true, -128L, 127L)
    | BoundaryCarrierTag.Sint, 1 -> struct (true, -32768L, 32767L)
    | BoundaryCarrierTag.Sint, 2 -> struct (true, int64 Int32.MinValue, int64 Int32.MaxValue)
    | BoundaryCarrierTag.Sint, 3 -> struct (true, Int64.MinValue, Int64.MaxValue)
    | BoundaryCarrierTag.Uint, 0 -> struct (true, 0L, 255L)
    | BoundaryCarrierTag.Uint, 1 -> struct (true, 0L, 65535L)
    | BoundaryCarrierTag.Uint, 2 -> struct (true, 0L, int64 UInt32.MaxValue)
    | BoundaryCarrierTag.Uint, 3 -> struct (true, 0L, Int64.MaxValue)
    | _ -> struct (false, 0L, 0L)

let private spanEq (s: ReadOnlySpan<byte>) (lit: string) : bool =
    if s.Length <> lit.Length then false
    else
        let mutable i = 0
        let mutable ok = true
        while i < lit.Length && ok do
            if s.[i] <> byte lit.[i] then ok <- false
            i <- i + 1
        ok

let private unwrapPatNamedLocal (a: inref<ParseArena>) (patId: int) : int =
    let mutable cur = patId
    let mutable g = 0
    while cur >= 0 && cur < a.NodeCount && g < 16 do
        g <- g + 1
        let p = a.Nodes.[cur]
        match byte (p.Header &&& 0xFF) with
        | NodeKind.PatParen | NodeKind.PatTyped -> cur <- p.Left
        | NodeKind.PatAttrib -> cur <- p.Right
        | NodeKind.PatNamed -> g <- 100
        | _ -> cur <- -1; g <- 100
    cur

let private isIntPhgType (ts: PhgTypeStore) (tyId: int) : bool =
    let rec go (id: int) (d: int) =
        if id < 0 || id >= ts.Count || d > 8 then false
        else
            let r = ts.Find(id)
            match ts.Kinds.[r] with
            | PhgTypeKind.Int | PhgTypeKind.Int32 | PhgTypeKind.Int64 -> true
            | PhgTypeKind.Measure -> go ts.Data0.[r] (d + 1)
            | _ -> false
    go tyId 0

let private isFloatPhgType (ts: PhgTypeStore) (tyId: int) : bool =
    let rec go (id: int) (d: int) =
        if id < 0 || id >= ts.Count || d > 8 then false
        else
            let r = ts.Find(id)
            match ts.Kinds.[r] with
            | PhgTypeKind.Float64 | PhgTypeKind.Float32 -> true
            | PhgTypeKind.Measure -> go ts.Data0.[r] (d + 1)
            | _ -> false
    go tyId 0

let private isIntArrayPhgType (ts: PhgTypeStore) (tyId: int) : bool =
    if tyId < 0 || tyId >= ts.Count then false
    else
        let rec check (id: int) (d: int) =
            if id < 0 || id >= ts.Count || d > 4 then false
            else
                let r = ts.Find(id)
                match ts.Kinds.[r] with
                | PhgTypeKind.Array | PhgTypeKind.ReadOnlyView | PhgTypeKind.View | PhgTypeKind.Arena ->
                    isIntPhgType ts ts.Data0.[r]
                | PhgTypeKind.ByRef -> check ts.Data0.[r] (d + 1)
                | _ -> false
        check tyId 0

let inline private safeFindTy (ts: PhgTypeStore) (tyId: int) : int =
    if tyId >= 0 && tyId < ts.Count then ts.Find(tyId) else -1

let inline private safeKindOfTy (ts: PhgTypeStore) (tyId: int) : byte =
    if tyId >= 0 && tyId < ts.Count then ts.KindOf(tyId) else PhgTypeKind.Error

/// Full fixed-point numeric width inference, octet `i8` array cell-range inference,
/// real outward-rounded interval analysis, and PHG coeffect settlement!
let settle
    (ws: CompilerWorkspace)
    (arenas: ParseArena[])
    (platform: PlatformProfile)
    (rev: PhgRevision)
    (refineFromEnclosingGuards: int -> int -> int64 -> int64 -> bool -> struct (int64 * int64 * bool * bool)) : unit =
    let sn = rev.SyntaxNodeCount
    if sn <= 0 then ()
    else
        let revWs = ws.RevWs
        let nk = revWs.NodeKind
        let nf = revWs.NodeFile
        let so = revWs.SyntaxOrigin
        let par = revWs.Parent
        let refT = revWs.RefTarget
        let nodeTy = revWs.NodeType
        let rMin = revWs.RangeMin
        let rMax = revWs.RangeMax
        let rVal = revWs.RangeValid
        let selW = revWs.SelectedWidth
        let selF = revWs.SelectedFlags
        let elemW = revWs.ElemSelectedWidth
        let fMin = revWs.RealRangeMin
        let fMax = revWs.RealRangeMax
        let fVal = revWs.RealRangeValid
        let ts = rev.Types
        let bnd = rev.Boundaries
        let regBits = if platform.IsValid then byte platform.RegisterBits else 64uy

        // --------------------------------------------------------------------
        // 1. Pre-scan function bindings, mutable defs, escaping functions, extern returns & call sites (AVX2 SimdScan + Pooled!)
        // --------------------------------------------------------------------
        let ufInitCap = sn + 256
        ws.EnsurePassScratch(ufInitCap)
        let simdIdx = ws.SimdScratch
        let fnParamStart = ws.PassInt0
        Array.Clear(fnParamStart, 0, sn)
        let fnParamCount = ws.PassInt1
        Array.Clear(fnParamCount, 0, sn)
        let fnBodyNode = ws.PassInt2
        Array.Fill(fnBodyNode, -1, 0, sn)
        let fnParams = ws.PassList0
        fnParams.Clear()
        let isMutableDef = ws.PassBool0
        Array.Clear(isMutableDef, 0, sn)
        let isUnboundedDef = ws.PassBool1
        Array.Clear(isUnboundedDef, 0, sn)
        let isEscapingFn = ws.PassBool2
        Array.Clear(isEscapingFn, 0, sn)
        let fnCallCount = ws.PassInt3
        Array.Clear(fnCallCount, 0, sn)
        let fnIsExtern = ws.PassBool3
        Array.Clear(fnIsExtern, 0, sn)
        let mutAssignCount = ws.PassInt4
        Array.Clear(mutAssignCount, 0, sn)

        // Extern binding lookup: BindingNodeG -> ExternId
        let externByBind = ws.PassDictIntInt0
        externByBind.Clear()
        for ei = 0 to bnd.ExternCount - 1 do
            let bg = bnd.Externs.[ei].BindingNodeG
            if bg >= 0 && bg < sn then
                externByBind.[bg] <- ei
                fnIsExtern.[bg] <- true

        // Pass 1a (AVX2 SimdScan): Collect function definitions (`Binding` and callable `ValDecl` externs) & mutable bindings
        let bindValCnt = SimdScan.collectKind2 nk sn NodeKind.Binding NodeKind.ValDecl simdIdx
        for bvi = 0 to bindValCnt - 1 do
            let g = simdIdx.[bvi]
            let f = int nf.[g]
            let a = &arenas.[f]
            let bn = a.Nodes.[so.[g]]
            let isCallableVal =
                nk.[g] = NodeKind.ValDecl &&
                (byte ((bn.Header >>> 8) &&& 0xFF) &&& 64uy) <> 0uy && bn.Right >= 4
            if nk.[g] = NodeKind.Binding || isCallableVal then
                let isMut = (not isCallableVal) && (byte ((bn.Header >>> 8) &&& 0xFF) &&& 2uy) <> 0uy
                if isMut then isMutableDef.[g] <- true
                if bn.Right >= 2 then
                    let baseId = rev.FileNodeBases.[f]
                    let headPat = a.Extra.[bn.Left]
                    let rhsLoc = a.Extra.[bn.Left + 1]
                    let attrsId = if bn.Right >= 4 then a.Extra.[bn.Left + 3] else -1
                    if hasAttributeName &arenas.[f] attrsId "EntryPoint"B then
                        isEscapingFn.[g] <- true
                    if headPat >= 0 && headPat < a.NodeCount then
                        let pn = a.Nodes.[headPat]
                        let pk = byte (pn.Header &&& 0xFF)
                        let pfl = byte ((pn.Header >>> 8) &&& 0xFF)
                        if pk = NodeKind.PatLongIdent && (pfl = 1uy || pfl = 2uy) && pn.Right >= 2 then
                            let pCnt = pn.Right - 1
                            let pSt = fnParams.Count
                            for j = 0 to pCnt - 1 do
                                let pLoc = unwrapPatNamedLocal &arenas.[f] a.Extra.[pn.Left + 1 + j]
                                fnParams.Add(if pLoc >= 0 then baseId + pLoc else -1)
                            fnParamStart.[g] <- pSt
                            fnParamCount.[g] <- pCnt
                            fnBodyNode.[g] <- if rhsLoc >= 0 && rhsLoc < a.NodeCount then baseId + rhsLoc else -1
                            // Check if named `main` (mark escaping so main params never narrow)
                            let hLoc = a.Extra.[pn.Left]
                            if hLoc >= 0 && hLoc < a.NodeCount then
                                let hTok = a.Nodes.[hLoc].Token
                                if hTok >= 0 && hTok < a.TokenCount && spanEq (a.TokenSpan(hTok)) "main" then
                                    isEscapingFn.[g] <- true

        // Pass 1b (AVX2 SimdScan): Mutable assignments & address-of
        let mutOpCnt = SimdScan.collectKind3 nk sn NodeKind.ExprSet NodeKind.ExprLongIdentSet NodeKind.ExprAddressOf simdIdx
        for moi = 0 to mutOpCnt - 1 do
            let g = simdIdx.[moi]
            let f = int nf.[g]
            let a = &arenas.[f]
            let n = a.Nodes.[so.[g]]
            if nk.[g] = NodeKind.ExprSet || nk.[g] = NodeKind.ExprLongIdentSet then
                if n.Left >= 0 && n.Left < a.NodeCount then
                    let lhsG = rev.FileNodeBases.[f] + n.Left
                    let defG = if lhsG >= 0 && lhsG < sn then refT.[lhsG] else -1
                    if defG >= 0 && defG < sn then
                        isMutableDef.[defG] <- true
                        mutAssignCount.[defG] <- mutAssignCount.[defG] + 1
            else
                if n.Left >= 0 && n.Left < a.NodeCount then
                    let innerG = rev.FileNodeBases.[f] + n.Left
                    let defG = if innerG >= 0 && innerG < sn then refT.[innerG] else -1
                    if defG >= 0 && defG < sn then
                        isMutableDef.[defG] <- true
                        isUnboundedDef.[defG] <- true
                        let pDef = par.[defG]
                        if pDef >= 0 && pDef < sn && nk.[pDef] = NodeKind.Binding then
                            isMutableDef.[pDef] <- true
                            isUnboundedDef.[pDef] <- true

        // Pass 1c (AVX2 SimdScan): Direct calls vs escaping function references
        let idCnt = SimdScan.collectKind2 nk sn NodeKind.ExprLongIdent NodeKind.ExprIdent simdIdx
        for idi = 0 to idCnt - 1 do
            let g = simdIdx.[idi]
            let defG = refT.[g]
            if defG >= 0 && defG < sn && fnParamCount.[defG] > 0 then
                let mutable cur = g
                let mutable applied = 0
                let mutable p = par.[cur]
                while p >= 0 && p < sn && nk.[p] = NodeKind.ExprApp do
                    let pf = int nf.[p]
                    let pa = &arenas.[pf]
                    let pn = pa.Nodes.[so.[p]]
                    if rev.FileNodeBases.[pf] + pn.Left = cur then
                        applied <- applied + 1
                        cur <- p
                        p <- par.[cur]
                    else p <- -1
                if applied = fnParamCount.[defG] then
                    fnCallCount.[defG] <- fnCallCount.[defG] + 1
                else
                    isEscapingFn.[defG] <- true

        // --------------------------------------------------------------------
        // 2. Helper: decompose direct curried call `f a0 a1 ... a_{k-1}`
        // --------------------------------------------------------------------
        let callArgBuf = ws.PassCallArgBuf
        let tryDecomposeApp (appG: int) : struct (bool * int * int) =
            // Only process outermost ExprApp of a curried chain
            let pG = par.[appG]
            let isOuter =
                if pG >= 0 && pG < sn && nk.[pG] = NodeKind.ExprApp then
                    let pf = int nf.[pG]
                    let pa = arenas.[pf]
                    let pn = pa.Nodes.[so.[pG]]
                    rev.FileNodeBases.[pf] + pn.Left <> appG
                else true
            if not isOuter then struct (false, -1, 0)
            else
                let mutable cur = appG
                let mutable cnt = 0
                while cur >= 0 && cur < sn && nk.[cur] = NodeKind.ExprApp && cnt < callArgBuf.Length do
                    let f = int nf.[cur]
                    let a = arenas.[f]
                    let n = a.Nodes.[so.[cur]]
                    let baseId = rev.FileNodeBases.[f]
                    callArgBuf.[cnt] <- if n.Right >= 0 && n.Right < a.NodeCount then baseId + n.Right else -1
                    cnt <- cnt + 1
                    cur <- if n.Left >= 0 && n.Left < a.NodeCount then baseId + n.Left else -1
                // Reverse args so callArgBuf.[0] is first arg
                let mutable l = 0
                let mutable r = cnt - 1
                while l < r do
                    let tmp = callArgBuf.[l]
                    callArgBuf.[l] <- callArgBuf.[r]
                    callArgBuf.[r] <- tmp
                    l <- l + 1; r <- r - 1
                struct (cnt > 0 && cur >= 0 && cur < sn, cur, cnt)

        // Helper: resolve qualified module + op name of a call head
        let tryGetQualOp (headG: int) : struct (bool * int * int * int) =
            if headG < 0 || headG >= sn then struct (false, -1, -1, -1)
            else
                let f = int nf.[headG]
                let a = arenas.[f]
                let hn = a.Nodes.[so.[headG]]
                match nk.[headG] with
                | NodeKind.ExprLongIdent when hn.Right >= 2 ->
                    let mTok = a.Extra.[hn.Left + hn.Right - 2]
                    let oTok = a.Extra.[hn.Left + hn.Right - 1]
                    if mTok >= 0 && mTok < a.TokenCount && oTok >= 0 && oTok < a.TokenCount then
                        struct (true, f, mTok, oTok)
                    else struct (false, -1, -1, -1)
                | NodeKind.ExprDotGet when hn.Left >= 0 && hn.Left < a.NodeCount && hn.Right >= 0 && hn.Right < a.TokenCount ->
                    let ln = a.Nodes.[hn.Left]
                    if byte (ln.Header &&& 0xFF) = NodeKind.ExprIdent && ln.Token >= 0 && ln.Token < a.TokenCount then
                        struct (true, f, ln.Token, hn.Right)
                    elif byte (ln.Header &&& 0xFF) = NodeKind.ExprLongIdent && ln.Right >= 1 then
                        let mTok = a.Extra.[ln.Left + ln.Right - 1]
                        if mTok >= 0 && mTok < a.TokenCount then struct (true, f, mTok, hn.Right)
                        else struct (false, -1, -1, -1)
                    else struct (false, -1, -1, -1)
                | _ -> struct (false, -1, -1, -1)

        // --------------------------------------------------------------------
        // 3. Array Element Cell-Range Union-Find (guarantees 100% MLIR MemRef width parity!)
        // --------------------------------------------------------------------
        // Node IDs 0..sn-1 plus synthetic slots for Record fields of type `int array`!
        let recFieldSlot = ws.PassDictStrInt0
        recFieldSlot.Clear()
        let mutable ufCap = ufInitCap
        let mutable ufPar = ws.PassInt5
        for k = 0 to ufCap - 1 do ufPar.[k] <- k
        let mutable ufMin = ws.PassLong0
        Array.Clear(ufMin, 0, ufCap)
        let mutable ufMax = ws.PassLong1
        Array.Clear(ufMax, 0, ufCap)
        let mutable ufValid = ws.PassBool4
        Array.Clear(ufValid, 0, ufCap)
        let mutable ufUnknown = ws.PassBool5
        Array.Clear(ufUnknown, 0, ufCap)
        let mutable nextFieldSlot = sn

        let ensureUf (needed: int) =
            if needed >= ufCap then
                let mutable cap = ufCap * 2
                while cap <= needed do cap <- cap * 2
                let growArr (old: 'T[]) (defVal: 'T) =
                    let nxt = Array.create cap defVal
                    Array.Copy(old, 0, nxt, 0, ufCap)
                    nxt
                let oldCap = ufCap
                ufPar <- growArr ufPar 0
                for k = oldCap to cap - 1 do ufPar.[k] <- k
                ufMin <- growArr ufMin 0L
                ufMax <- growArr ufMax 0L
                ufValid <- growArr ufValid false
                ufUnknown <- growArr ufUnknown false
                ufCap <- cap

        let getFieldSlot (recTyId: int) (fieldName: string) : int =
            let key = $"{ts.Find(recTyId)}:{fieldName}"
            match recFieldSlot.TryGetValue(key) with
            | true, slot -> slot
            | false, _ ->
                let slot = nextFieldSlot
                nextFieldSlot <- nextFieldSlot + 1
                ensureUf nextFieldSlot
                recFieldSlot.[key] <- slot
                slot

        let rec ufFind (x: int) : int =
            if x < 0 || x >= ufCap then -1
            else
                let mutable r = x
                while ufPar.[r] <> r do r <- ufPar.[r]
                let mutable c = x
                while ufPar.[c] <> r do
                    let nx = ufPar.[c]
                    ufPar.[c] <- r
                    c <- nx
                r

        let ufUnion (a: int) (b: int) =
            let ra = ufFind a
            let rb = ufFind b
            if ra >= 0 && rb >= 0 && ra <> rb then
                ufPar.[rb] <- ra
                if ufUnknown.[rb] then ufUnknown.[ra] <- true
                if ufValid.[rb] then
                    if not ufValid.[ra] then
                        ufMin.[ra] <- ufMin.[rb]
                        ufMax.[ra] <- ufMax.[rb]
                        ufValid.[ra] <- true
                    else
                        if ufMin.[rb] < ufMin.[ra] then ufMin.[ra] <- ufMin.[rb]
                        if ufMax.[rb] > ufMax.[ra] then ufMax.[ra] <- ufMax.[rb]

        let ufSeedCell (x: int) (lo: int64) (hi: int64) : bool =
            let r = ufFind x
            if r < 0 then false
            elif not ufValid.[r] then
                ufMin.[r] <- lo; ufMax.[r] <- hi; ufValid.[r] <- true; true
            else
                let mutable c = false
                if lo < ufMin.[r] then ufMin.[r] <- lo; c <- true
                if hi > ufMax.[r] then ufMax.[r] <- hi; c <- true
                c

        let ufMarkUnknown (x: int) : bool =
            let r = ufFind x
            if r >= 0 && not ufUnknown.[r] then
                ufUnknown.[r] <- true
                true
            else false

        // Build structural array equivalence classes ONCE before fixed-point loop (AVX2 fast-skip if unit has no Array/View types)!
        let hasAnyArrayType =
            SimdScan.anyKind4 ts.Kinds ts.Count PhgTypeKind.Array PhgTypeKind.ByteArray PhgTypeKind.View PhgTypeKind.Array
        if hasAnyArrayType then
            for g = 0 to sn - 1 do
                let k = nk.[g]
                let f = int nf.[g]
                let a = &arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let n = a.Nodes.[so.[g]]
                if isIntArrayPhgType ts nodeTy.[g] then
                    match k with
                    | NodeKind.RecordField ->
                        let pG = par.[g]
                        if pG >= 0 && pG < sn then
                            let pTy = safeFindTy ts nodeTy.[pG]
                            if pTy >= 0 && ts.Kinds.[pTy] = PhgTypeKind.Record then
                                let fNameTok = n.Header >>> 16
                                let tok = if fNameTok > 0 && fNameTok < a.TokenCount then fNameTok else n.Token
                                if tok >= 0 && tok < a.TokenCount then
                                    let fName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(tok))
                                    ufUnion g (getFieldSlot pTy fName)
                    | NodeKind.Binding when n.Right >= 2 ->
                        let rhsG = baseId + a.Extra.[n.Left + 1]
                        if rhsG >= 0 && rhsG < sn && isIntArrayPhgType ts nodeTy.[rhsG] then
                            ufUnion g rhsG
                    | NodeKind.ExprIdent ->
                        let d = refT.[g]
                        if d >= 0 && d < sn && isIntArrayPhgType ts nodeTy.[d] then ufUnion g d
                    | NodeKind.ExprLongIdent when n.Right >= 2 ->
                        // Record field access `r.Field` or module value
                        let d = refT.[g]
                        if d >= 0 && d < sn then
                            let dTy = safeFindTy ts nodeTy.[d]
                            if dTy >= 0 && ts.Kinds.[dTy] = PhgTypeKind.Record then
                                let fldTok = a.Extra.[n.Left + n.Right - 1]
                                if fldTok >= 0 && fldTok < a.TokenCount then
                                    let fName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(fldTok))
                                    ufUnion g (getFieldSlot dTy fName)
                            elif isIntArrayPhgType ts nodeTy.[d] then
                                ufUnion g d
                    | NodeKind.ExprDotGet when n.Left >= 0 && n.Left < a.NodeCount && n.Right >= 0 && n.Right < a.TokenCount ->
                        let recG = baseId + n.Left
                        let recTy = safeFindTy ts nodeTy.[recG]
                        if recTy >= 0 && ts.Kinds.[recTy] = PhgTypeKind.Record then
                            let fName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(n.Right))
                            ufUnion g (getFieldSlot recTy fName)
                    | NodeKind.ExprParen | NodeKind.ExprTyped | NodeKind.ExprEager ->
                        if n.Left >= 0 && n.Left < a.NodeCount then ufUnion g (baseId + n.Left)
                    | NodeKind.ExprSeq ->
                        if n.Right >= 0 && n.Right < a.NodeCount then ufUnion g (baseId + n.Right)
                    | NodeKind.ExprLetOrUse when n.Right >= 1 ->
                        let bodyG = baseId + a.Extra.[n.Left + n.Right - 1]
                        if bodyG >= 0 && bodyG < sn then ufUnion g bodyG
                    | NodeKind.ExprIf when n.Right >= 2 ->
                        let tg = baseId + a.Extra.[n.Left + 1]
                        if tg >= 0 && tg < sn then ufUnion g tg
                        if n.Right >= 3 then
                            let eg = baseId + a.Extra.[n.Left + 2]
                            if eg >= 0 && eg < sn then ufUnion g eg
                    | NodeKind.ExprMatch when n.Right >= 0 && n.Right < a.NodeCount ->
                        let cn = a.Nodes.[n.Right]
                        if byte (cn.Header &&& 0xFF) = NodeKind.ExprMatchClause && byte ((cn.Header >>> 8) &&& 0xFF) = 1uy && cn.Right > 0 then
                            for ci = 0 to cn.Right - 1 do
                                let clLoc = a.Extra.[cn.Left + ci]
                                if clLoc >= 0 && clLoc < a.NodeCount then
                                    let cl = a.Nodes.[clLoc]
                                    if cl.Right >= 3 then
                                        let bodyLoc = a.Extra.[cl.Left + 2]
                                        if bodyLoc >= 0 && bodyLoc < a.NodeCount then ufUnion g (baseId + bodyLoc)
                    | NodeKind.ExprApp ->
                        let struct (okApp, hG, cnt) = tryDecomposeApp g
                        if okApp then
                            let mutable handledBuiltin = false
                            let struct (isQ, qf, mTok, oTok) = tryGetQualOp hG
                            if isQ then
                                let qa = arenas.[qf]
                                let ms = qa.TokenSpan(mTok)
                                let os = qa.TokenSpan(oTok)
                                if spanEq ms "String" && spanEq os "toBytes" && cnt = 1 then
                                    ignore (ufSeedCell g 0L 255L); handledBuiltin <- true
                                elif spanEq ms "Array" && spanEq os "zeroCreate" && cnt = 1 then
                                    ignore (ufSeedCell g 0L 0L); handledBuiltin <- true
                                elif spanEq ms "Array" && (spanEq os "sub" || spanEq os "copy" || spanEq os "rev" || spanEq os "tail" || spanEq os "filter") && cnt >= 1 then
                                    let srcG = if spanEq os "filter" && cnt = 2 then callArgBuf.[1] else callArgBuf.[0]
                                    if srcG >= 0 && srcG < sn && isIntArrayPhgType ts nodeTy.[srcG] then ufUnion g srcG
                                    handledBuiltin <- true
                                elif spanEq ms "Array" && spanEq os "append" && cnt = 2 then
                                    if callArgBuf.[0] >= 0 && isIntArrayPhgType ts nodeTy.[callArgBuf.[0]] then ufUnion g callArgBuf.[0]
                                    if callArgBuf.[1] >= 0 && isIntArrayPhgType ts nodeTy.[callArgBuf.[1]] then ufUnion g callArgBuf.[1]
                                    handledBuiltin <- true
                                elif spanEq ms "Array" then
                                    ignore (ufMarkUnknown g); handledBuiltin <- true
                                elif (spanEq ms "Arena" && (spanEq os "fromArray" || spanEq os "alloc" || spanEq os "allocAligned"))
                                     || (spanEq ms "View" && (spanEq os "ofArray" || spanEq os "asReadOnly" || spanEq os "asWriteOnly" || spanEq os "asReadWrite" || spanEq os "slice"))
                                     || (spanEq ms "ReadOnlyView" && spanEq os "slice") then
                                    if cnt >= 1 && callArgBuf.[0] >= 0 && callArgBuf.[0] < sn then
                                        let mutable srcG = callArgBuf.[0]
                                        if nk.[srcG] = NodeKind.ExprAddressOf then
                                            let sf = int nf.[srcG]
                                            let sa = arenas.[sf]
                                            let snNode = sa.Nodes.[so.[srcG]]
                                            if snNode.Left >= 0 && snNode.Left < sa.NodeCount then
                                                srcG <- rev.FileNodeBases.[sf] + snNode.Left
                                        if srcG >= 0 && srcG < sn && isIntArrayPhgType ts nodeTy.[srcG] then
                                            ufUnion g srcG
                                            let d = refT.[srcG]
                                            if d >= 0 && d < sn && isIntArrayPhgType ts nodeTy.[d] then ufUnion g d
                                    handledBuiltin <- true
                            if not handledBuiltin then
                                let defG = refT.[hG]
                                if defG >= 0 && defG < sn && fnParamCount.[defG] = cnt && fnBodyNode.[defG] >= 0 then
                                    ufUnion g defG
                                    ufUnion g fnBodyNode.[defG]
                                else
                                    ignore (ufMarkUnknown g)
                    | _ -> ()

                // Also connect mutations, record initializers, Array.blit, function calls, and boxing sites!
                match k with
                | NodeKind.ExprSet when n.Left >= 0 && n.Right >= 0 ->
                    let lhsG = baseId + n.Left
                    let rhsG = baseId + n.Right
                    if lhsG >= 0 && lhsG < sn && rhsG >= 0 && rhsG < sn && isIntArrayPhgType ts nodeTy.[lhsG] then
                        let defG = refT.[lhsG]
                        if defG >= 0 && defG < sn then ufUnion defG rhsG
                        ufUnion lhsG rhsG
                | NodeKind.ExprLongIdentSet when n.Left >= 0 && n.Right >= 0 ->
                    let lhsLoc = n.Left
                    let rhsG = baseId + n.Right
                    if rhsG >= 0 && rhsG < sn && isIntArrayPhgType ts nodeTy.[rhsG] && lhsLoc < a.NodeCount then
                        let ln = a.Nodes.[lhsLoc]
                        if byte (ln.Header &&& 0xFF) = NodeKind.ExprLongIdent && ln.Right >= 2 then
                            let d = refT.[baseId + lhsLoc]
                            if d >= 0 && d < sn then
                                if isIntArrayPhgType ts nodeTy.[d] then
                                    ufUnion rhsG d
                                else
                                    let dTy = safeFindTy ts nodeTy.[d]
                                    if dTy >= 0 && ts.Kinds.[dTy] = PhgTypeKind.Record then
                                        let fldTok = a.Extra.[ln.Left + ln.Right - 1]
                                        if fldTok >= 0 && fldTok < a.TokenCount then
                                            let fName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(fldTok))
                                            ufUnion rhsG (getFieldSlot dTy fName)
                        elif byte (ln.Header &&& 0xFF) = NodeKind.ExprIdent then
                            let d = refT.[baseId + lhsLoc]
                            if d >= 0 && d < sn && isIntArrayPhgType ts nodeTy.[d] then
                                ufUnion rhsG d
                | NodeKind.ExprDotSet when n.Left >= 0 && n.Right >= 2 ->
                    let recG = baseId + a.Extra.[n.Left]
                    let rhsG = baseId + a.Extra.[n.Left + 1]
                    let fldTok = n.Token
                    if recG >= 0 && recG < sn && rhsG >= 0 && rhsG < sn && isIntArrayPhgType ts nodeTy.[rhsG] && fldTok >= 0 && fldTok < a.TokenCount then
                        let recTy = safeFindTy ts nodeTy.[recG]
                        if recTy >= 0 && ts.Kinds.[recTy] = PhgTypeKind.Record then
                            let fName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(fldTok))
                            ufUnion rhsG (getFieldSlot recTy fName)
                | NodeKind.ExprRecord when n.Right >= 1 ->
                    let recTy = safeFindTy ts nodeTy.[g]
                    if recTy >= 0 && ts.Kinds.[recTy] = PhgTypeKind.Record then
                        let startI = if byte ((n.Header >>> 8) &&& 0xFF) <> 0uy then 1 else 0
                        for fi = startI to n.Right - 1 do
                            let fldLoc = a.Extra.[n.Left + fi]
                            if fldLoc >= 0 && fldLoc < a.NodeCount then
                                let fn2 = a.Nodes.[fldLoc]
                                if byte (fn2.Header &&& 0xFF) = NodeKind.ExprRecordField && fn2.Right >= 0 && fn2.Right < a.NodeCount then
                                    let valG = baseId + fn2.Right
                                    if isIntArrayPhgType ts nodeTy.[valG] && fn2.Token >= 0 && fn2.Token < a.TokenCount then
                                        let fName = System.Text.Encoding.UTF8.GetString(a.TokenSpan(fn2.Token))
                                        ufUnion valG (getFieldSlot recTy fName)
                | NodeKind.Binding when n.Right >= 2 && fnParamCount.[g] > 0 ->
                    let bodyG = fnBodyNode.[g]
                    if bodyG >= 0 && bodyG < sn && isIntArrayPhgType ts nodeTy.[bodyG] then
                        ufUnion g bodyG
                | NodeKind.ExprApp ->
                    let struct (okApp, hG, cnt) = tryDecomposeApp g
                    if okApp then
                        let mutable isBlit = false
                        let struct (isQ, qf, mTok, oTok) = tryGetQualOp hG
                        if isQ then
                            let qa = arenas.[qf]
                            let ms = qa.TokenSpan(mTok)
                            let os = qa.TokenSpan(oTok)
                            if spanEq ms "Array" && spanEq os "blit" && cnt = 5 then
                                isBlit <- true
                                let srcG = callArgBuf.[0]
                                let dstG = callArgBuf.[2]
                                if srcG >= 0 && dstG >= 0 && isIntArrayPhgType ts nodeTy.[srcG] && isIntArrayPhgType ts nodeTy.[dstG] then
                                    ufUnion srcG dstG
                        if not isBlit then
                            let defG = refT.[hG]
                            if defG >= 0 && defG < sn then
                                // Direct call (unqualified OR module-qualified!) to Clef or extern function: unify actual & formal `int array` params!
                                if fnParamCount.[defG] = cnt then
                                    let pSt = fnParamStart.[defG]
                                    for pi = 0 to cnt - 1 do
                                        let pG = fnParams.[pSt + pi]
                                        let argG = callArgBuf.[pi]
                                        if pG >= 0 && argG >= 0 && isIntArrayPhgType ts nodeTy.[pG] && isIntArrayPhgType ts nodeTy.[argG] then
                                            ufUnion argG pG
                                // Direct call to `[<FidelityExtern>]` with `[<ByRef(...); Abi(...)>]`: seed C ABI element bounds!
                                match externByBind.TryGetValue(defG) with
                                | true, extId ->
                                    let ex = bnd.Externs.[extId]
                                    for pi = 0 to ex.ParamCount - 1 do
                                        let bp = bnd.Params.[ex.ParamStart + pi]
                                        if bp.RoleTag = BoundaryRoleTag.ByRef && bp.ClefParamOrd >= 0 && bp.ClefParamOrd < cnt then
                                            let argG = callArgBuf.[bp.ClefParamOrd]
                                            if argG >= 0 && isIntArrayPhgType ts nodeTy.[argG] then
                                                let struct (isIntC, cLo, cHi) = tryCarrierBounds bp.CarrierTag bp.WidthOrAux
                                                if isIntC then
                                                    if bp.AccessTag <> BoundaryAccessTag.ReadOnly then
                                                        // C writes into this array at declared carrier width
                                                        ignore (ufSeedCell argG cLo cHi)
                                                else
                                                    ignore (ufMarkUnknown argG)
                                | false, _ -> ()
                | NodeKind.ExprTuple ->
                    // Arrays boxed into tuples/options/results stay conservative if they escape through generic containers
                    for ti = 0 to n.Right - 1 do
                        let cg = baseId + a.Extra.[n.Left + ti]
                        if cg >= 0 && cg < sn && isIntArrayPhgType ts nodeTy.[cg] then
                            ignore (ufMarkUnknown cg)
                | _ -> ()

            // Mark uncalled / escaping function `int array` parameters conservative (64-bit) unless extern
            for g = 0 to sn - 1 do
                if nk.[g] = NodeKind.Binding && fnParamCount.[g] > 0 && not fnIsExtern.[g] &&
                   (isEscapingFn.[g] || fnCallCount.[g] = 0) then
                    let pSt = fnParamStart.[g]
                    for pi = 0 to fnParamCount.[g] - 1 do
                        let pG = fnParams.[pSt + pi]
                        if pG >= 0 && pG < sn && isIntArrayPhgType ts nodeTy.[pG] then
                            ignore (ufMarkUnknown pG)

            // Also mark `int array` passed into `Some x` / `Ok x` / `Error x` / DU constructors or returned from escaping functions
            // Wait: `option<int array>` (e.g. `readAllBytes : string -> option<int array>`) uses `@__phg_box_ref` ONLY for `MemRefI8`!
            // Look! In `PhgMlirEmitter.fs`, `Option` payload for `MemRefI8` uses `MemRefI8`, whereas `MemRefI64` uses `MemRefI64` -> `Option` payload matches `classifyNodeMlirKind`!
            // To ensure `Some arr` and `| Some buf -> ...` ALWAYS agree on element width, unify `arr` with any `match` pattern binding of `option<int array>`!
            for g = 0 to sn - 1 do
                if nk.[g] = NodeKind.ExprApp then
                    let f = int nf.[g]
                    let a = arenas.[f]
                    let n = a.Nodes.[so.[g]]
                    let baseId = rev.FileNodeBases.[f]
                    if n.Left >= 0 && n.Left < a.NodeCount && n.Right >= 0 && n.Right < a.NodeCount then
                        let argG = baseId + n.Right
                        if isIntArrayPhgType ts nodeTy.[argG] then
                            let fnN = a.Nodes.[n.Left]
                            if byte (fnN.Header &&& 0xFF) = NodeKind.ExprIdent && fnN.Token >= 0 && fnN.Token < a.TokenCount then
                                let sp = a.TokenSpan(fnN.Token)
                                if spanEq sp "Some" || spanEq sp "Ok" || spanEq sp "Error" then
                                    ignore (ufMarkUnknown argG)
                elif nk.[g] = NodeKind.PatLongIdent && (par.[g] < 0 || (nk.[par.[g]] <> NodeKind.Binding && nk.[par.[g]] <> NodeKind.ValDecl)) then
                    let f = int nf.[g]
                    let a = arenas.[f]
                    let n = a.Nodes.[so.[g]]
                    let fl = byte ((n.Header >>> 8) &&& 0xFF)
                    let baseId = rev.FileNodeBases.[f]
                    if (fl = 1uy || fl = 2uy) && n.Right >= 2 then
                        let pLoc = unwrapPatNamedLocal &arenas.[f] a.Extra.[n.Left + 1]
                        if pLoc >= 0 then
                            let pG = baseId + pLoc
                            if isIntArrayPhgType ts nodeTy.[pG] then
                                ignore (ufMarkUnknown pG)

        // --------------------------------------------------------------------
        // 4. Fixed-Point Integer & Real Interval Analysis (max 6 iterations)
        // --------------------------------------------------------------------
        let inline joinInt (g: int) (lo: int64) (hi: int64) (widen: bool) : bool =
            if lo > hi then false
            elif not (Bitset.test rVal g) then
                rMin.[g] <- lo; rMax.[g] <- hi; Bitset.set rVal g; true
            else
                let curLo = rMin.[g]
                let curHi = rMax.[g]
                let nLo = if lo < curLo then (if widen then snapLoThreshold lo else lo) else curLo
                let nHi = if hi > curHi then (if widen then snapHiThreshold hi else hi) else curHi
                if nLo <> curLo || nHi <> curHi then
                    rMin.[g] <- nLo; rMax.[g] <- nHi; true
                else false

        let inline setExactInt (g: int) (lo: int64) (hi: int64) : bool =
            if lo > hi then false
            elif not (Bitset.test rVal g) || rMin.[g] <> lo || rMax.[g] <> hi then
                rMin.[g] <- lo; rMax.[g] <- hi; Bitset.set rVal g; true
            else false

        let inline clearInt (g: int) : bool =
            if Bitset.test rVal g then
                let w = g >>> 6
                rVal.[w] <- rVal.[w] &&& (~~~(1UL <<< (g &&& 63)))
                true
            else false

        let inline setExactReal (g: int) (lo: float) (hi: float) : bool =
            if not (Bitset.test fVal g) || fMin.[g] <> lo || fMax.[g] <> hi then
                fMin.[g] <- lo; fMax.[g] <- hi; Bitset.set fVal g; true
            else false

        // Seed extern return bounds on `Binding` nodes
        for kv in externByBind do
            let bG = kv.Key
            let ex = bnd.Externs.[kv.Value]
            let struct (isIntR, rLo, rHi) = tryCarrierBounds ex.RetCarrierTag ex.RetWidthOrAux
            if isIntR then
                rMin.[bG] <- rLo; rMax.[bG] <- rHi; Bitset.set rVal bG

        // Seed `for i = lo to hi` loop variable PatNamed ranges
        for g = 0 to sn - 1 do
            if nk.[g] = NodeKind.ExprFor then
                let f = int nf.[g]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let n = a.Nodes.[so.[g]]
                if n.Right >= 3 then
                    let patLoc = unwrapPatNamedLocal &arenas.[f] a.Extra.[n.Left]
                    let sg = baseId + a.Extra.[n.Left + 1]
                    let eg = baseId + a.Extra.[n.Left + 2]
                    if patLoc >= 0 && sg >= 0 && sg < sn && eg >= 0 && eg < sn && Bitset.test rVal sg && Bitset.test rVal eg then
                        let pG = baseId + patLoc
                        rMin.[pG] <- min rMin.[sg] rMin.[eg]
                        rMax.[pG] <- max rMax.[sg] rMax.[eg]
                        Bitset.set rVal pG
            elif nk.[g] = NodeKind.ExprForEach then
                let f = int nf.[g]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let n = a.Nodes.[so.[g]]
                if n.Right >= 3 then
                    let patLoc = unwrapPatNamedLocal &arenas.[f] a.Extra.[n.Left]
                    let mutable srcL = a.Extra.[n.Left + 1]
                    while srcL >= 0 && srcL < a.NodeCount && byte (a.Nodes.[srcL].Header &&& 0xFF) = NodeKind.ExprParen do
                        srcL <- a.Nodes.[srcL].Left
                    if patLoc >= 0 && srcL >= 0 && srcL < a.NodeCount && byte (a.Nodes.[srcL].Header &&& 0xFF) = NodeKind.ExprIndexRange then
                        let rn = a.Nodes.[srcL]
                        let isThree = byte ((rn.Header >>> 8) &&& 0xFF) = 1uy
                        let loLoc, hiLoc =
                            if isThree && rn.Right >= 3 then a.Extra.[rn.Left], a.Extra.[rn.Left + 2]
                            else rn.Left, rn.Right
                        let sg = baseId + loLoc
                        let eg = baseId + hiLoc
                        if loLoc >= 0 && hiLoc >= 0 && sg >= 0 && sg < sn && eg >= 0 && eg < sn && Bitset.test rVal sg && Bitset.test rVal eg then
                            let pG = baseId + patLoc
                            rMin.[pG] <- min rMin.[sg] rMin.[eg]
                            rMax.[pG] <- max rMax.[sg] rMax.[eg]
                            Bitset.set rVal pG

        // Refine a mutable/immutable ident read using enclosing `if`/`while`/`when` guards!
        let refineIdentWithWhileAndIf (siteG: int) (defG: int) (initLo: int64) (initHi: int64) (initHas: bool) : struct (int64 * int64 * bool) =
            let struct (lo0, hi0, has0, _) = refineFromEnclosingGuards siteG siteG initLo initHi initHas
            let mutable lo = lo0
            let mutable hi = hi0
            let mutable hasB = has0
            // Also check enclosing `while cond do body` when `defG` is a single-mutation loop counter (sound!)
            if not isMutableDef.[defG] || mutAssignCount.[defG] <= 1 then
                let mutable child = siteG
                let mutable cur = par.[siteG]
                let mutable hops = 0
                while cur >= 0 && cur < sn && hops < 16 do
                    if nk.[cur] = NodeKind.ExprWhile then
                        let pf = int nf.[cur]
                        let pa = arenas.[pf]
                        let pBase = rev.FileNodeBases.[pf]
                        let pn = pa.Nodes.[so.[cur]]
                        let condG = if pn.Left >= 0 && pn.Left < pa.NodeCount then pBase + pn.Left else -1
                        let bodyG = if pn.Right >= 0 && pn.Right < pa.NodeCount then pBase + pn.Right else -1
                        if child = bodyG && condG >= 0 && condG < sn then
                            // Extract simple `x < c`, `x <= c`, `x > c`, `x >= c` on `defG` from `condG`
                            let rec applyWhileCond (cg: int) (d: int) =
                                if d < 4 && cg >= 0 && cg < sn then
                                    let cf = int nf.[cg]
                                    let ca = arenas.[cf]
                                    let cBase = rev.FileNodeBases.[cf]
                                    let cn = ca.Nodes.[so.[cg]]
                                    match nk.[cg] with
                                    | NodeKind.ExprParen when cn.Left >= 0 -> applyWhileCond (cBase + cn.Left) (d + 1)
                                    | NodeKind.ExprInfix when cn.Left >= 0 && cn.Right >= 0 ->
                                        let tok = ca.Tokens.[cn.Token]
                                        let sp = ReadOnlySpan<byte>(ca.Source, tok.Start, tok.Length)
                                        let lG = cBase + cn.Left
                                        let rG = cBase + cn.Right
                                        if sp.Length = 2 && sp.[0] = '&'B && sp.[1] = '&'B then
                                            applyWhileCond lG (d + 1); applyWhileCond rG (d + 1)
                                        elif lG >= 0 && lG < sn && refT.[lG] = defG && rG >= 0 && rG < sn && Bitset.test rVal rG then
                                            if sp.Length = 1 && sp.[0] = '<'B && rMax.[rG] > Int64.MinValue then
                                                let nh = rMax.[rG] - 1L
                                                if not hasB then lo <- Int64.MinValue; hi <- nh; hasB <- true
                                                elif nh < hi then hi <- nh
                                            elif sp.Length = 2 && sp.[0] = '<'B && sp.[1] = '='B then
                                                let nh = rMax.[rG]
                                                if not hasB then lo <- Int64.MinValue; hi <- nh; hasB <- true
                                                elif nh < hi then hi <- nh
                                            elif sp.Length = 1 && sp.[0] = '>'B && rMin.[rG] < Int64.MaxValue then
                                                let nl = rMin.[rG] + 1L
                                                if not hasB then lo <- nl; hi <- Int64.MaxValue; hasB <- true
                                                elif nl > lo then lo <- nl
                                            elif sp.Length = 2 && sp.[0] = '>'B && sp.[1] = '='B then
                                                let nl = rMin.[rG]
                                                if not hasB then lo <- nl; hi <- Int64.MaxValue; hasB <- true
                                                elif nl > lo then lo <- nl
                                    | _ -> ()
                            applyWhileCond condG 0
                    child <- cur
                    cur <- par.[cur]
                    hops <- hops + 1
            struct (lo, hi, hasB)

        // Track call-site parameter bounds cleanly per iteration (pooled!)
        let paramHasCallArg = ws.PassBool6
        Array.Clear(paramHasCallArg, 0, sn)
        let paramArgUnbounded = ws.PassBool7
        Array.Clear(paramArgUnbounded, 0, sn)

        // Pre-collect only active numeric fixpoint nodes (`Binding` + `Expr*` in [40..105]) once into `ws.SimdScratch2`!
        let activeNodes = ws.SimdScratch2
        let mutable activeCnt = 0
        for idx = 0 to sn - 1 do
            let k = nk.[idx]
            if k = NodeKind.Binding || (k >= NodeKind.ExprIdent && k <= 105uy) then
                activeNodes.[activeCnt] <- idx
                activeCnt <- activeCnt + 1

        let mutable iter = 0
        let mutable changed = true
        while changed && iter < 24 do
            changed <- false
            let widenThisIter = iter >= 2

            // Forward sweep over active expression & binding nodes in postorder (zero struct copy via `&arenas.[f]`!)
            for ai = 0 to activeCnt - 1 do
                let i = activeNodes.[ai]
                let k = nk.[i]
                let f = int nf.[i]
                let a = &arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let n = a.Nodes.[so.[i]]

                match k with
                | NodeKind.ExprConst ->
                    if n.Token >= 0 && n.Token < a.TokenCount then
                        let t = a.Tokens.[n.Token]
                        if t.Kind = TokKind.Float then
                            let mutable fv = 0.0
                            if tryParseFloat64Utf8 a.Source t.Start t.Length &fv then
                                if setExactReal i fv fv then changed <- true
                        elif t.Kind = TokKind.Char then
                            if setExactInt i 0L 255L then changed <- true

                | NodeKind.ExprParen | NodeKind.ExprTyped | NodeKind.ExprEager ->
                    if n.Left >= 0 && n.Left < a.NodeCount then
                        let cg = baseId + n.Left
                        if Bitset.test rVal cg then
                            if setExactInt i rMin.[cg] rMax.[cg] then changed <- true
                        else
                            if clearInt i then changed <- true
                        if Bitset.test fVal cg && setExactReal i fMin.[cg] fMax.[cg] then changed <- true

                | NodeKind.ExprSeq ->
                    if n.Right >= 0 && n.Right < a.NodeCount then
                        let rg = baseId + n.Right
                        if Bitset.test rVal rg then
                            if setExactInt i rMin.[rg] rMax.[rg] then changed <- true
                        else
                            if clearInt i then changed <- true
                        if Bitset.test fVal rg && setExactReal i fMin.[rg] fMax.[rg] then changed <- true

                | NodeKind.ExprLetOrUse when n.Right >= 1 ->
                    let bodyG = baseId + a.Extra.[n.Left + n.Right - 1]
                    if bodyG >= 0 && bodyG < sn then
                        if Bitset.test rVal bodyG then
                            if setExactInt i rMin.[bodyG] rMax.[bodyG] then changed <- true
                        else
                            if clearInt i then changed <- true
                        if Bitset.test fVal bodyG && setExactReal i fMin.[bodyG] fMax.[bodyG] then changed <- true

                | NodeKind.ExprPrefix ->
                    if n.Left >= 0 && n.Left < a.NodeCount && n.Token >= 0 && n.Token < a.TokenCount then
                        let cg = baseId + n.Left
                        let opK = a.Tokens.[n.Token].Kind
                        if Bitset.test rVal cg then
                            if opK = TokKind.Minus && rMin.[cg] > Int64.MinValue && rMax.[cg] > Int64.MinValue then
                                if setExactInt i (-rMax.[cg]) (-rMin.[cg]) then changed <- true
                            elif opK = TokKind.Plus then
                                if setExactInt i rMin.[cg] rMax.[cg] then changed <- true
                            else
                                if clearInt i then changed <- true
                        else
                            if clearInt i then changed <- true
                        if Bitset.test fVal cg then
                            if opK = TokKind.Minus then
                                if setExactReal i (-fMax.[cg]) (-fMin.[cg]) then changed <- true
                            elif opK = TokKind.Plus then
                                if setExactReal i fMin.[cg] fMax.[cg] then changed <- true

                | NodeKind.ExprInfix ->
                    if n.Left >= 0 && n.Right >= 0 && n.Left < a.NodeCount && n.Right < a.NodeCount && n.Token >= 0 && n.Token < a.TokenCount then
                        let lg = baseId + n.Left
                        let rg = baseId + n.Right
                        let opK = a.Tokens.[n.Token].Kind
                        // Integer interval transfer (strictly monotone to Top via `clearInt` on overflow/unboundedness!)
                        let mutable computedInt = false
                        if Bitset.test rVal lg && Bitset.test rVal rg then
                            let mutable lo = 0L
                            let mutable hi = 0L
                            if opK = TokKind.Plus then
                                if checkedAdd rMin.[lg] rMin.[rg] &lo && checkedAdd rMax.[lg] rMax.[rg] &hi then
                                    computedInt <- true
                                    if setExactInt i lo hi then changed <- true
                            elif opK = TokKind.Minus then
                                if checkedSub rMin.[lg] rMax.[rg] &lo && checkedSub rMax.[lg] rMin.[rg] &hi then
                                    computedInt <- true
                                    if setExactInt i lo hi then changed <- true
                            elif opK = TokKind.Star then
                                let mutable p1, p2, p3, p4 = 0L, 0L, 0L, 0L
                                if checkedMul rMin.[lg] rMin.[rg] &p1 && checkedMul rMin.[lg] rMax.[rg] &p2 &&
                                   checkedMul rMax.[lg] rMin.[rg] &p3 && checkedMul rMax.[lg] rMax.[rg] &p4 then
                                    computedInt <- true
                                    if setExactInt i (min (min p1 p2) (min p3 p4)) (max (max p1 p2) (max p3 p4)) then changed <- true
                            elif opK = TokKind.OpStarDivMod && a.Tokens.[n.Token].Length = 1 && a.Source.[a.Tokens.[n.Token].Start] = '/'B then
                                if (rMin.[rg] > 0L || rMax.[rg] < 0L) && not (rMin.[lg] = Int64.MinValue && rMin.[rg] = -1L) then
                                    let q1 = rMin.[lg] / rMin.[rg]
                                    let q2 = rMin.[lg] / rMax.[rg]
                                    let q3 = rMax.[lg] / rMin.[rg]
                                    let q4 = rMax.[lg] / rMax.[rg]
                                    computedInt <- true
                                    if setExactInt i (min (min q1 q2) (min q3 q4)) (max (max q1 q2) (max q3 q4)) then changed <- true
                            elif opK = TokKind.Percent && rMin.[rg] > 0L then
                                let nLo = if rMin.[lg] >= 0L then 0L else -(rMax.[rg] - 1L)
                                let nHi = if rMin.[lg] >= 0L then min rMax.[lg] (rMax.[rg] - 1L) else rMax.[rg] - 1L
                                computedInt <- true
                                if setExactInt i nLo nHi then changed <- true
                            elif opK = TokKind.OpAmp && a.Tokens.[n.Token].Length = 3 && rMin.[lg] >= 0L && rMin.[rg] >= 0L then
                                computedInt <- true
                                if setExactInt i 0L (min rMax.[lg] rMax.[rg]) then changed <- true
                            elif opK = TokKind.OpBar && a.Tokens.[n.Token].Length = 3 && rMin.[lg] >= 0L && rMin.[rg] >= 0L then
                                // Non-negative bitwise OR stays within next power-of-two mask covering both maxima
                                let hiOr =
                                    let m = rMax.[lg] ||| rMax.[rg]
                                    if m <= 255L then 255L
                                    elif m <= 65535L then 65535L
                                    elif m <= 4294967295L then 4294967295L
                                    else Int64.MaxValue
                                computedInt <- true
                                if setExactInt i (max rMin.[lg] rMin.[rg]) hiOr then changed <- true
                            elif opK = TokKind.Caret && a.Tokens.[n.Token].Length = 3 && rMin.[lg] >= 0L && rMin.[rg] >= 0L then
                                let m = max rMax.[lg] rMax.[rg]
                                let hiXor =
                                    if m <= 255L then 255L
                                    elif m <= 65535L then 65535L
                                    elif m <= 4294967295L then 4294967295L
                                    else Int64.MaxValue
                                computedInt <- true
                                if setExactInt i 0L hiXor then changed <- true
                            elif opK = TokKind.OpCompare && a.Tokens.[n.Token].Length = 3 && a.Source.[a.Tokens.[n.Token].Start] = '>'B &&
                                 rMin.[lg] >= 0L && rMin.[rg] >= 0L && rMax.[rg] <= 63L then
                                computedInt <- true
                                if setExactInt i (rMin.[lg] >>> int rMax.[rg]) (rMax.[lg] >>> int rMin.[rg]) then changed <- true
                            elif opK = TokKind.OpCompare && a.Tokens.[n.Token].Length = 3 && a.Source.[a.Tokens.[n.Token].Start] = '<'B &&
                                 rMin.[lg] >= 0L && rMin.[rg] >= 0L && rMax.[rg] <= 30L && rMax.[lg] <= (Int64.MaxValue >>> int rMax.[rg]) then
                                computedInt <- true
                                if setExactInt i (rMin.[lg] <<< int rMin.[rg]) (rMax.[lg] <<< int rMax.[rg]) then changed <- true
                        elif Bitset.test rVal rg then
                            if opK = TokKind.Percent && rMin.[rg] > 0L && rMax.[rg] > 0L then
                                computedInt <- true
                                if setExactInt i (-(rMax.[rg] - 1L)) (rMax.[rg] - 1L) then changed <- true
                            elif opK = TokKind.OpAmp && a.Tokens.[n.Token].Length = 3 && rMin.[rg] >= 0L then
                                computedInt <- true
                                if setExactInt i 0L rMax.[rg] then changed <- true
                        elif Bitset.test rVal lg then
                            if opK = TokKind.OpAmp && a.Tokens.[n.Token].Length = 3 && rMin.[lg] >= 0L then
                                computedInt <- true
                                if setExactInt i 0L rMax.[lg] then changed <- true
                        if not computedInt then
                            if clearInt i then changed <- true

                        // Real outward-rounded interval transfer (`numeric-selection.md` §9.1, `rounding.md` §4.3)
                        if Bitset.test fVal lg && Bitset.test fVal rg then
                            let aLo, aHi = fMin.[lg], fMax.[lg]
                            let bLo, bHi = fMin.[rg], fMax.[rg]
                            if opK = TokKind.Plus then
                                let rLo = Math.BitDecrement(aLo + bLo)
                                let rHi = Math.BitIncrement(aHi + bHi)
                                if setExactReal i rLo rHi then changed <- true
                            elif opK = TokKind.Minus then
                                let rLo = Math.BitDecrement(aLo - bHi)
                                let rHi = Math.BitIncrement(aHi - bLo)
                                if setExactReal i rLo rHi then changed <- true
                            elif opK = TokKind.Star then
                                let p1, p2, p3, p4 = aLo * bLo, aLo * bHi, aHi * bLo, aHi * bHi
                                let rLo = Math.BitDecrement(min (min p1 p2) (min p3 p4))
                                let rHi = Math.BitIncrement(max (max p1 p2) (max p3 p4))
                                if setExactReal i rLo rHi then changed <- true
                            elif opK = TokKind.OpStarDivMod && a.Tokens.[n.Token].Length = 1 && a.Source.[a.Tokens.[n.Token].Start] = '/'B then
                                if bLo > 0.0 || bHi < 0.0 then
                                    let q1, q2, q3, q4 = aLo / bLo, aLo / bHi, aHi / bLo, aHi / bHi
                                    let rLo = Math.BitDecrement(min (min q1 q2) (min q3 q4))
                                    let rHi = Math.BitIncrement(max (max q1 q2) (max q3 q4))
                                    if setExactReal i rLo rHi then changed <- true

                | NodeKind.ExprIf when n.Right >= 3 ->
                    let tg = baseId + a.Extra.[n.Left + 1]
                    let eg = baseId + a.Extra.[n.Left + 2]
                    if tg >= 0 && tg < sn && eg >= 0 && eg < sn then
                        if Bitset.test rVal tg && Bitset.test rVal eg then
                            if setExactInt i (min rMin.[tg] rMin.[eg]) (max rMax.[tg] rMax.[eg]) then changed <- true
                        else
                            if clearInt i then changed <- true
                        if Bitset.test fVal tg && Bitset.test fVal eg then
                            if setExactReal i (min fMin.[tg] fMin.[eg]) (max fMax.[tg] fMax.[eg]) then changed <- true

                | NodeKind.ExprMatch when n.Right >= 0 && n.Right < a.NodeCount ->
                    let cn = a.Nodes.[n.Right]
                    if byte (cn.Header &&& 0xFF) = NodeKind.ExprMatchClause && byte ((cn.Header >>> 8) &&& 0xFF) = 1uy && cn.Right > 0 then
                        let mutable allInt = true
                        let mutable loI = Int64.MaxValue
                        let mutable hiI = Int64.MinValue
                        for ci = 0 to cn.Right - 1 do
                            let clLoc = a.Extra.[cn.Left + ci]
                            if clLoc >= 0 && clLoc < a.NodeCount then
                                let cl = a.Nodes.[clLoc]
                                if cl.Right >= 3 then
                                    let bodyLoc = a.Extra.[cl.Left + 2]
                                    let bG = if bodyLoc >= 0 && bodyLoc < a.NodeCount then baseId + bodyLoc else -1
                                    if bG >= 0 && bG < sn && Bitset.test rVal bG then
                                        if rMin.[bG] < loI then loI <- rMin.[bG]
                                        if rMax.[bG] > hiI then hiI <- rMax.[bG]
                                    else allInt <- false
                                else allInt <- false
                        if allInt && loI <= hiI then
                            if setExactInt i loI hiI then changed <- true
                        else
                            if clearInt i then changed <- true

                | NodeKind.ExprArray ->
                    if isIntArrayPhgType ts nodeTy.[i] then
                        if n.Right = 0 then
                            () // Empty `[||]`: defer to union-find peers
                        else
                            let mutable allB = true
                            let mutable loA = Int64.MaxValue
                            let mutable hiA = Int64.MinValue
                            for ei = 0 to n.Right - 1 do
                                let eg = baseId + a.Extra.[n.Left + ei]
                                if eg >= 0 && eg < sn && Bitset.test rVal eg then
                                    if rMin.[eg] < loA then loA <- rMin.[eg]
                                    if rMax.[eg] > hiA then hiA <- rMax.[eg]
                                else allB <- false
                            if allB && loA <= hiA then
                                if ufSeedCell i loA hiA then changed <- true
                            else
                                if ufMarkUnknown i then changed <- true

                | NodeKind.ExprIndexGet ->
                    if n.Left >= 0 && n.Left < a.NodeCount then
                        let arrG = baseId + n.Left
                        if isIntArrayPhgType ts nodeTy.[arrG] then
                            let r = ufFind arrG
                            if r >= 0 && ufValid.[r] && not ufUnknown.[r] then
                                if setExactInt i ufMin.[r] ufMax.[r] then changed <- true
                            else
                                if clearInt i then changed <- true
                        elif safeKindOfTy ts nodeTy.[arrG] = PhgTypeKind.String then
                            if setExactInt i 0L 255L then changed <- true

                | NodeKind.ExprIndexSet ->
                    if n.Left >= 0 && n.Left < a.NodeCount && n.Right >= 0 && n.Right < a.NodeCount then
                        let lhsN = a.Nodes.[n.Left]
                        if byte (lhsN.Header &&& 0xFF) = NodeKind.ExprIndexGet && lhsN.Left >= 0 && lhsN.Left < a.NodeCount then
                            let arrG = baseId + lhsN.Left
                            let valG = baseId + n.Right
                            if isIntArrayPhgType ts nodeTy.[arrG] then
                                if Bitset.test rVal valG then
                                    if ufSeedCell arrG rMin.[valG] rMax.[valG] then changed <- true
                                else
                                    if ufMarkUnknown arrG then changed <- true

                | NodeKind.ExprSet | NodeKind.ExprLongIdentSet ->
                    if n.Left >= 0 && n.Left < a.NodeCount && n.Right >= 0 && n.Right < a.NodeCount then
                        let lhsG = baseId + n.Left
                        let rhsG = baseId + n.Right
                        let defG = refT.[lhsG]
                        if defG >= 0 && defG < sn && isIntPhgType ts nodeTy.[defG] then
                            if Bitset.test rVal rhsG && not isUnboundedDef.[defG] then
                                if joinInt defG rMin.[rhsG] rMax.[rhsG] widenThisIter then changed <- true
                            else
                                if not isUnboundedDef.[defG] then
                                    isUnboundedDef.[defG] <- true
                                    changed <- true
                                if clearInt defG then changed <- true

                | NodeKind.Binding when n.Right >= 2 ->
                    let rhsG = baseId + a.Extra.[n.Left + 1]
                    if rhsG >= 0 && rhsG < sn then
                        if fnParamCount.[i] = 0 then
                            if isMutableDef.[i] then
                                if not isUnboundedDef.[i] then
                                    if Bitset.test rVal rhsG then
                                        if joinInt i rMin.[rhsG] rMax.[rhsG] widenThisIter then changed <- true
                                    else
                                        isUnboundedDef.[i] <- true
                                        if clearInt i then changed <- true
                                        changed <- true
                            else
                                if Bitset.test rVal rhsG then
                                    if setExactInt i rMin.[rhsG] rMax.[rhsG] then changed <- true
                                else
                                    if clearInt i then changed <- true
                                if Bitset.test fVal rhsG && setExactReal i fMin.[rhsG] fMax.[rhsG] then changed <- true
                        elif not fnIsExtern.[i] then
                            // Function return range = body range (mirrors rhsG monotonically; never latches Top prematurely on iter 0!)
                            if Bitset.test rVal rhsG && not isUnboundedDef.[i] then
                                if setExactInt i rMin.[rhsG] rMax.[rhsG] then changed <- true
                            else
                                if clearInt i then changed <- true
                            if Bitset.test fVal rhsG && setExactReal i fMin.[rhsG] fMax.[rhsG] then changed <- true

                | NodeKind.ExprIdent ->
                    let defG = refT.[i]
                    if defG >= 0 && defG < sn then
                        if isIntPhgType ts nodeTy.[i] then
                            let hasInit = Bitset.test rVal defG && not isUnboundedDef.[defG] && not paramArgUnbounded.[defG]
                            let initLo = if hasInit then rMin.[defG] else 1L
                            let initHi = if hasInit then rMax.[defG] else 0L
                            let struct (rLo, rHi, rHas) = refineIdentWithWhileAndIf i defG initLo initHi hasInit
                            if rHas && rLo <= rHi then
                                if setExactInt i rLo rHi then changed <- true
                            else
                                if clearInt i then changed <- true
                        if Bitset.test fVal defG && setExactReal i fMin.[defG] fMax.[defG] then changed <- true

                | NodeKind.ExprApp ->
                    let struct (okApp, hG, cnt) = tryDecomposeApp i
                    if okApp then
                        // Unqualified prelude numeric intrinsics: `int`, `float`, `abs`, `min`, `max`, `clamp`, `floor`, `ceiling`, `round`, `truncate`, `sqrt`
                        if nk.[hG] = NodeKind.ExprIdent then
                            let hf = int nf.[hG]
                            let ha = arenas.[hf]
                            let ht = ha.Nodes.[so.[hG]].Token
                            if ht >= 0 && ht < ha.TokenCount then
                                let sp = ha.TokenSpan(ht)
                                if cnt = 1 then
                                    let ag = callArgBuf.[0]
                                    if ag >= 0 && ag < sn then
                                        if spanEq sp "int" then
                                            if safeKindOfTy ts nodeTy.[ag] = PhgTypeKind.Char then
                                                if setExactInt i 0L 255L then changed <- true
                                            elif Bitset.test rVal ag then
                                                if setExactInt i rMin.[ag] rMax.[ag] then changed <- true
                                            elif Bitset.test fVal ag && fMin.[ag] >= float Int64.MinValue && fMax.[ag] <= 9.223372036854774e18 then
                                                if setExactInt i (int64 (Math.Truncate fMin.[ag])) (int64 (Math.Truncate fMax.[ag])) then changed <- true
                                            else
                                                if clearInt i then changed <- true
                                        elif spanEq sp "float" then
                                            if Bitset.test rVal ag then
                                                if setExactReal i (float rMin.[ag]) (float rMax.[ag]) then changed <- true
                                            elif Bitset.test fVal ag then
                                                if setExactReal i fMin.[ag] fMax.[ag] then changed <- true
                                        elif spanEq sp "abs" then
                                            if Bitset.test rVal ag && rMin.[ag] > Int64.MinValue then
                                                let loA = if rMin.[ag] <= 0L && rMax.[ag] >= 0L then 0L else min (abs rMin.[ag]) (abs rMax.[ag])
                                                let hiA = max (abs rMin.[ag]) (abs rMax.[ag])
                                                if setExactInt i loA hiA then changed <- true
                                            elif isIntPhgType ts nodeTy.[i] then
                                                if clearInt i then changed <- true
                                            if Bitset.test fVal ag then
                                                let loA = if fMin.[ag] <= 0.0 && fMax.[ag] >= 0.0 then 0.0 else min (abs fMin.[ag]) (abs fMax.[ag])
                                                let hiA = max (abs fMin.[ag]) (abs fMax.[ag])
                                                if setExactReal i loA hiA then changed <- true
                                        elif spanEq sp "sqrt" && Bitset.test fVal ag && fMin.[ag] >= 0.0 then
                                            if setExactReal i (Math.BitDecrement(sqrt fMin.[ag])) (Math.BitIncrement(sqrt fMax.[ag])) then changed <- true
                                        elif (spanEq sp "floor" || spanEq sp "ceiling" || spanEq sp "round" || spanEq sp "truncate") then
                                            if Bitset.test fVal ag then
                                                let loF =
                                                    if spanEq sp "floor" then Math.Floor fMin.[ag]
                                                    elif spanEq sp "ceiling" then Math.Ceiling fMin.[ag]
                                                    elif spanEq sp "round" then Math.Round fMin.[ag]
                                                    else Math.Truncate fMin.[ag]
                                                let hiF =
                                                    if spanEq sp "floor" then Math.Floor fMax.[ag]
                                                    elif spanEq sp "ceiling" then Math.Ceiling fMax.[ag]
                                                    elif spanEq sp "round" then Math.Round fMax.[ag]
                                                    else Math.Truncate fMax.[ag]
                                                if setExactReal i loF hiF then changed <- true
                                                if isIntPhgType ts nodeTy.[i] then
                                                    if loF >= float Int64.MinValue && hiF <= 9.223372036854774e18 then
                                                        if setExactInt i (int64 loF) (int64 hiF) then changed <- true
                                                    else
                                                        if clearInt i then changed <- true
                                            elif isIntPhgType ts nodeTy.[i] then
                                                if clearInt i then changed <- true
                                elif cnt = 2 then
                                    let a0, a1 = callArgBuf.[0], callArgBuf.[1]
                                    if a0 >= 0 && a0 < sn && a1 >= 0 && a1 < sn then
                                        if spanEq sp "min" then
                                            if Bitset.test rVal a0 && Bitset.test rVal a1 then
                                                if setExactInt i (min rMin.[a0] rMin.[a1]) (min rMax.[a0] rMax.[a1]) then changed <- true
                                            elif isIntPhgType ts nodeTy.[i] then
                                                if clearInt i then changed <- true
                                        elif spanEq sp "max" then
                                            if Bitset.test rVal a0 && Bitset.test rVal a1 then
                                                if setExactInt i (max rMin.[a0] rMin.[a1]) (max rMax.[a0] rMax.[a1]) then changed <- true
                                            elif isIntPhgType ts nodeTy.[i] then
                                                if clearInt i then changed <- true
                                elif cnt = 3 && spanEq sp "clamp" then
                                    let loG, hiG = callArgBuf.[0], callArgBuf.[1]
                                    if loG >= 0 && loG < sn && hiG >= 0 && hiG < sn && Bitset.test rVal loG && Bitset.test rVal hiG && rMin.[loG] <= rMax.[hiG] then
                                        if setExactInt i rMin.[loG] rMax.[hiG] then changed <- true
                                    elif isIntPhgType ts nodeTy.[i] then
                                        if clearInt i then changed <- true
                        else
                            let struct (isQ, qf, mTok, oTok) = tryGetQualOp hG
                            if isQ then
                                let qa = arenas.[qf]
                                let ms = qa.TokenSpan(mTok)
                                let os = qa.TokenSpan(oTok)
                                if (spanEq ms "ReadOnlyView" || spanEq ms "BorrowedView") && (spanEq os "get" || spanEq os "item") && cnt = 2 then
                                    if setExactInt i 0L 255L then changed <- true
                                elif spanEq os "length" && cnt = 1 then
                                    if setExactInt i 0L Int64.MaxValue then changed <- true
                                elif spanEq ms "Array" && spanEq os "get" && cnt = 2 then
                                    let arrG = callArgBuf.[0]
                                    if arrG >= 0 && arrG < sn && isIntArrayPhgType ts nodeTy.[arrG] then
                                        let r = ufFind arrG
                                        if r >= 0 && ufValid.[r] && not ufUnknown.[r] then
                                            if setExactInt i ufMin.[r] ufMax.[r] then changed <- true
                                        else
                                            if clearInt i then changed <- true
                                elif spanEq ms "Array" && spanEq os "set" && cnt = 3 then
                                    let arrG = callArgBuf.[0]
                                    let valG = callArgBuf.[2]
                                    if arrG >= 0 && arrG < sn && isIntArrayPhgType ts nodeTy.[arrG] then
                                        if valG >= 0 && valG < sn && Bitset.test rVal valG then
                                            if ufSeedCell arrG rMin.[valG] rMax.[valG] then changed <- true
                                        else
                                            if ufMarkUnknown arrG then changed <- true
                                elif spanEq ms "Array" && spanEq os "create" && cnt = 2 then
                                    let valG = callArgBuf.[1]
                                    if isIntArrayPhgType ts nodeTy.[i] then
                                        if valG >= 0 && valG < sn && Bitset.test rVal valG then
                                            if ufSeedCell i rMin.[valG] rMax.[valG] then changed <- true
                                        else
                                            if ufMarkUnknown i then changed <- true

                        // Direct inter-procedural call-site parameter join + return range transfer!
                        let defG = refT.[hG]
                        if defG >= 0 && defG < sn && fnParamCount.[defG] = cnt then
                            if not fnIsExtern.[defG] && not isEscapingFn.[defG] then
                                let pSt = fnParamStart.[defG]
                                for pi = 0 to cnt - 1 do
                                    let pG = fnParams.[pSt + pi]
                                    let argG = callArgBuf.[pi]
                                    if pG >= 0 && pG < sn && isIntPhgType ts nodeTy.[pG] then
                                        paramHasCallArg.[pG] <- true
                                        if argG >= 0 && argG < sn && Bitset.test rVal argG then
                                            if not paramArgUnbounded.[pG] && joinInt pG rMin.[argG] rMax.[argG] widenThisIter then
                                                changed <- true
                                        else
                                            if not paramArgUnbounded.[pG] then
                                                paramArgUnbounded.[pG] <- true
                                                isUnboundedDef.[pG] <- true
                                                changed <- true
                                            if clearInt pG then changed <- true
                            // Return range from function / extern binding to call expression
                            if Bitset.test rVal defG && not isUnboundedDef.[defG] then
                                if setExactInt i rMin.[defG] rMax.[defG] then changed <- true
                            else
                                if clearInt i then changed <- true
                            if Bitset.test fVal defG then
                                if setExactReal i fMin.[defG] fMax.[defG] then changed <- true
                | _ -> ()

            iter <- iter + 1

        // Soundness guard: if any recursive/cyclic chain still grew at iter = 16, clear unbounded defs!
        if changed then
            for g = 0 to sn - 1 do
                if isMutableDef.[g] || (nk.[g] = NodeKind.Binding && fnParamCount.[g] > 0) then
                    isUnboundedDef.[g] <- true

        // --------------------------------------------------------------------
        // 5. Clear invalidated unbounded defs & settle PHG Coeffects (`SelectedWidth`, `SelectedFlags`, `ElemSelectedWidth`)
        // --------------------------------------------------------------------
        for g = 0 to sn - 1 do
            if isUnboundedDef.[g] || paramArgUnbounded.[g] then
                let w = g >>> 6
                rVal.[w] <- rVal.[w] &&& (~~~(1UL <<< (g &&& 63)))

        // Propagate cleared unbounded status & settle PHG Coeffects on every node (including function Binding return types!)
        let unwrapRetTy (g: int) : int =
            let mutable ty = safeFindTy ts nodeTy.[g]
            if (nk.[g] = NodeKind.Binding || nk.[g] = NodeKind.ValDecl) && fnParamCount.[g] > 0 then
                for _ = 1 to fnParamCount.[g] do
                    if ty >= 0 && ts.Kinds.[ty] = PhgTypeKind.Fun then
                        ty <- safeFindTy ts ts.Data1.[ty]
            ty

        for g = 0 to sn - 1 do
            let effTy = unwrapRetTy g
            let isEscapingFnRet = nk.[g] = NodeKind.Binding && fnParamCount.[g] > 0 && isEscapingFn.[g]
            if isIntPhgType ts effTy then
                if not isEscapingFnRet && Bitset.test rVal g && rMin.[g] <= rMax.[g] then
                    let struct (wBits, isUns) = selectNativeCarrier rMin.[g] rMax.[g]
                    selW.[g] <- wBits
                    let mutable fl = PhgNumericFlags.Settled
                    if isUns then fl <- fl ||| PhgNumericFlags.Unsigned
                    selF.[g] <- fl
                else
                    selW.[g] <- regBits
                    selF.[g] <- 0uy
            elif isIntArrayPhgType ts effTy then
                let r = ufFind g
                if not isEscapingFnRet && r >= 0 && ufValid.[r] && not ufUnknown.[r] && ufMin.[r] <= ufMax.[r] then
                    let struct (ewBits, eUns) = selectNativeCarrier ufMin.[r] ufMax.[r]
                    elemW.[g] <- ewBits
                    let mutable fl = PhgNumericFlags.ElemSettled
                    if eUns then fl <- fl ||| PhgNumericFlags.ElemUnsigned
                    selF.[g] <- fl
                else
                    elemW.[g] <- regBits
                    selF.[g] <- 0uy
            elif isFloatPhgType ts effTy then
                if Bitset.test fVal g then
                    let loF, hiF = fMin.[g], fMax.[g]
                    if Double.IsNaN(loF) || Double.IsNaN(hiF) || Double.IsInfinity(loF) || Double.IsInfinity(hiF) then
                        // `numeric-selection.md` §2.1: R_cov = ∅ -> hard coverage error CCS8012!
                        ws.AddDiag(CompilerDiagCode.CoverageFailure, CompilerSeverity.Error, int nf.[g], so.[g], 0)
                        selF.[g] <- PhgNumericFlags.RealF64
                    else
                        // Accuracy-only objective (`numeric-selection.md` §2): select optimal representation per substrate
                        // (IEEE f64 on CPU/GPU, compact f32/FixedPoint/Posit when MCU/FPGA envelope favors bounded range)
                        let maxAbs = max (abs loF) (abs hiF)
                        let selectedRealFlag =
                            if platform.Substrate = TargetSubstrate.Mcu && maxAbs <= 32767.0 then
                                PhgNumericFlags.RealF32
                            else
                                PhgNumericFlags.RealF64
                        selF.[g] <- selectedRealFlag
                        // Emit `RealRangeBounds` QF_LRA obligation for bounded real intervals (`maxAbs <= 10^9`)
                        if maxAbs <= 1_000_000_000.0 && rev.Obligations.Count < 16384 then
                            let loMicro = int64 (Math.Floor(loF * 1_000_000.0))
                            let hiMicro = int64 (Math.Ceiling(hiF * 1_000_000.0))
                            let limitUnits = 1_000_000_000
                            let status =
                                if loMicro >= -int64 limitUnits * 1_000_000L && hiMicro <= int64 limitUnits * 1_000_000L then
                                    PhgObligationStatus.DischargedStatically
                                else PhgObligationStatus.PendingSolver
                            rev.Obligations.Add(g, PhgObligationKind.RealRangeBounds, status, loMicro, hiMicro, limitUnits) |> ignore
                else
                    // Bare float unobservable exception (`numeric-selection.md` §6) -> IEEE f64
                    selF.[g] <- PhgNumericFlags.RealF64
            // Record explicit rounding-mode coeffects (`rounding.md` §3-4) on `truncate` / `floor` / `ceiling`
            if nk.[g] = NodeKind.ExprApp then
                let f = int nf.[g]
                let a = arenas.[f]
                let n = a.Nodes.[so.[g]]
                if n.Left >= 0 && n.Left < a.NodeCount && byte (a.Nodes.[n.Left].Header &&& 0xFF) = NodeKind.ExprIdent then
                    let t = a.Nodes.[n.Left].Token
                    if t >= 0 && t < a.TokenCount then
                        let sp = a.TokenSpan(t)
                        if spanEq sp "truncate" then
                            selF.[g] <- selF.[g] ||| PhgNumericFlags.RoundToward0
                        elif spanEq sp "floor" || spanEq sp "ceiling" then
                            selF.[g] <- selF.[g] ||| PhgNumericFlags.RoundDirected

        // Mirror each settled parameter PatNamed coeffect onto its outer PatParen/PatTyped/PatAttrib wrapper node!
        for g = 0 to sn - 1 do
            if (nk.[g] = NodeKind.Binding || nk.[g] = NodeKind.ValDecl) && fnParamCount.[g] > 0 then
                let f = int nf.[g]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let bn = a.Nodes.[so.[g]]
                if bn.Right >= 2 then
                    let headPat = a.Extra.[bn.Left]
                    if headPat >= 0 && headPat < a.NodeCount then
                        let pn = a.Nodes.[headPat]
                        let pSt = fnParamStart.[g]
                        for j = 0 to fnParamCount.[g] - 1 do
                            let outerG = baseId + a.Extra.[pn.Left + 1 + j]
                            let innerG = fnParams.[pSt + j]
                            if outerG >= 0 && outerG < sn && innerG >= 0 && innerG < sn && outerG <> innerG then
                                selW.[outerG] <- selW.[innerG]
                                selF.[outerG] <- selF.[innerG]
                                elemW.[outerG] <- elemW.[innerG]
                                if Bitset.test rVal innerG then
                                    rMin.[outerG] <- rMin.[innerG]
                                    rMax.[outerG] <- rMax.[innerG]
                                    Bitset.set rVal outerG
