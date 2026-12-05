module ClefCompilerService.PlatformPredicates

open System
open System.Collections.Generic
open System.Globalization
open System.Numerics
open System.Text
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker

/// Compile-time value inside a `ClefPredicate` quotation (`spec/platform-predicates.md` §3).
/// Integer values are exact mathematical `BigInteger` (never host-width truncated!).
[<Struct>]
type private QVal =
    | QInt of iv: BigInteger
    | QBool of bv: bool
    | QStr of sv: string
    | QRec of recG: int // global nodeId of a declaration-only ExprRecord

/// Device region declaration extracted from `DeviceRegion` record literal (`spec/platform-predicates.md` §4).
[<Struct>]
type private RegionDecl =
    { Name: string
      BaseAddress: uint64
      Size: uint64
      DeclNodeG: int }

/// Device register declaration extracted from `DeviceRegister` record literal.
[<Struct>]
type private RegisterDecl =
    { Name: string
      RegionName: string
      Offset: uint32
      WidthBytes: byte
      PermMask: byte
      DeclNodeG: int }

/// Device grant declaration extracted from `DeviceGrant` record literal.
[<Struct>]
type private GrantDecl =
    { Name: string
      RegionName: string
      PermMask: byte
      RequiredPredicate: string
      DeclNodeG: int }

let private unquoteString (raw: string) : string =
    if raw.Length >= 2 && raw.[0] = '"' && raw.[raw.Length - 1] = '"' then
        raw.Substring(1, raw.Length - 2)
    else raw

let private tryParseBigInt (raw: string) : ValueOption<BigInteger> =
    if String.IsNullOrEmpty(raw) then ValueNone
    else
        let s = raw.Replace("_", "")
        if s.StartsWith("0x", StringComparison.OrdinalIgnoreCase) then
            let hex = s.Substring(2)
            let mutable v = BigInteger.Zero
            // Prefix "0" so BigInteger treats hex as unsigned non-negative
            if BigInteger.TryParse("0" + hex, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, &v) then
                ValueSome v
            else ValueNone
        elif s.StartsWith("0b", StringComparison.OrdinalIgnoreCase) then
            let mutable v = BigInteger.Zero
            let mutable ok = s.Length > 2
            for i = 2 to s.Length - 1 do
                match s.[i] with
                | '0' -> v <- v <<< 1
                | '1' -> v <- (v <<< 1) ||| BigInteger.One
                | _ -> ok <- false
            if ok then ValueSome v else ValueNone
        else
            let mutable v = BigInteger.Zero
            if BigInteger.TryParse(s, NumberStyles.Integer, CultureInfo.InvariantCulture, &v) then
                ValueSome v
            else ValueNone

let private getRecordFieldName (arena: ParseArena) (rfId: int) : string =
    if rfId < 0 || rfId >= arena.NodeCount then ""
    else
        let rf = arena.Nodes.[rfId]
        if rf.Left >= 0 && rf.Left < arena.NodeCount then
            let idn = arena.Nodes.[rf.Left]
            if idn.Right >= 1 then
                let tokIdx = arena.Extra.[idn.Left + idn.Right - 1]
                arena.TokenText(tokIdx)
            elif idn.Token >= 0 && idn.Token < arena.TokenCount then
                arena.TokenText(idn.Token)
            else ""
        else ""

let private getRecordFields (arena: ParseArena) (recId: int) : Dictionary<string, int> =
    let dict = Dictionary<string, int>(StringComparer.Ordinal)
    if recId >= 0 && recId < arena.NodeCount then
        let n = arena.Nodes.[recId]
        if byte (n.Header &&& 0xFF) = NodeKind.ExprRecord then
            let hasCopy = byte ((n.Header >>> 8) &&& 0xFF) <> 0uy
            let startIdx = if hasCopy && n.Right >= 1 then 1 else 0
            for i = startIdx to n.Right - 1 do
                let rfId = arena.Extra.[n.Left + i]
                let fname = getRecordFieldName arena rfId
                if fname.Length > 0 then
                    dict.[fname] <- arena.Nodes.[rfId].Right
    dict

let private parseAccessPerm (s: string) : byte =
    match s with
    | "ReadOnly" | "RO" | "Read" -> 1uy
    | "WriteOnly" | "WO" | "Write" -> 2uy
    | "ReadWrite" | "RW" -> 3uy
    | _ -> 0uy

/// Evaluate a compile-time `ClefPredicate` quotation AST over mathematical `BigInteger` & `bool`
/// (`spec/platform-predicates.md` §3; `Phase4Substrates.eval_qexpr`).
/// Division/modulo by zero, unresolved variables, or type mismatches yield `ValueNone` (-> `PredPending`).
let rec private evalQuoteNode
    (arenas: ParseArena[])
    (rev: PhgRevision)
    (immutableDecls: Dictionary<string, struct (int * int)>)
    (fileIdx: int)
    (localId: int)
    (depth: int) : ValueOption<QVal> =
    if depth > 64 || fileIdx < 0 || fileIdx >= arenas.Length then ValueNone
    else
        let a = arenas.[fileIdx]
        if localId < 0 || localId >= a.NodeCount then ValueNone
        else
            let n = a.Nodes.[localId]
            let nk = byte (n.Header &&& 0xFF)
            match nk with
            | NodeKind.ExprParen ->
                evalQuoteNode arenas rev immutableDecls fileIdx n.Left (depth + 1)
            | NodeKind.ExprTyped ->
                evalQuoteNode arenas rev immutableDecls fileIdx n.Left (depth + 1)
            | NodeKind.ExprQuote ->
                evalQuoteNode arenas rev immutableDecls fileIdx n.Left (depth + 1)
            | NodeKind.ExprConst ->
                if n.Token >= 0 && n.Token < a.TokenCount then
                    let tok = a.Tokens.[n.Token]
                    let txt = a.TokenText(n.Token)
                    if tok.Kind = TokKind.Int then
                        match tryParseBigInt txt with
                        | ValueSome bi -> ValueSome (QInt bi)
                        | ValueNone -> ValueNone
                    elif tok.Kind = TokKind.String then
                        ValueSome (QStr (unquoteString txt))
                    elif txt = "true" then ValueSome (QBool true)
                    elif txt = "false" then ValueSome (QBool false)
                    else ValueNone
                else ValueNone
            | NodeKind.ExprBool ->
                if n.Token >= 0 && n.Token < a.TokenCount then
                    let txt = a.TokenText(n.Token)
                    if txt = "true" then ValueSome (QBool true)
                    elif txt = "false" then ValueSome (QBool false)
                    else ValueNone
                else ValueNone
            | NodeKind.ExprRecord ->
                ValueSome (QRec (rev.FileNodeBases.[fileIdx] + localId))
            | NodeKind.ExprIdent ->
                if n.Token >= 0 && n.Token < a.TokenCount then
                    let name = a.TokenText(n.Token)
                    if name = "true" then ValueSome (QBool true)
                    elif name = "false" then ValueSome (QBool false)
                    else
                        let mutable entry = struct (-1, -1)
                        if immutableDecls.TryGetValue(name, &entry) then
                            let struct (df, dn) = entry
                            evalQuoteNode arenas rev immutableDecls df dn (depth + 1)
                        else ValueNone
                else ValueNone
            | NodeKind.ExprLongIdent ->
                // Declaration-only record field projection: `platform.WordSize` or `cfg.FlashKb`
                if n.Right >= 2 then
                    let headName = a.TokenText(a.Extra.[n.Left])
                    let mutable entry = struct (-1, -1)
                    if immutableDecls.TryGetValue(headName, &entry) then
                        let struct (df, dn) = entry
                        let mutable curVal = evalQuoteNode arenas rev immutableDecls df dn (depth + 1)
                        let mutable seg = 1
                        while seg < n.Right && curVal.IsSome do
                            match curVal with
                            | ValueSome (QRec recG) ->
                                let rf = int rev.NodeFile.[recG]
                                let rLocal = recG - rev.FileNodeBases.[rf]
                                let fields = getRecordFields arenas.[rf] rLocal
                                let fieldName = a.TokenText(a.Extra.[n.Left + seg])
                                let mutable rhsLocal = -1
                                if fields.TryGetValue(fieldName, &rhsLocal) then
                                    curVal <- evalQuoteNode arenas rev immutableDecls rf rhsLocal (depth + 1)
                                else
                                    curVal <- ValueNone
                            | _ -> curVal <- ValueNone
                            seg <- seg + 1
                        curVal
                    else ValueNone
                elif n.Right = 1 then
                    let name = a.TokenText(a.Extra.[n.Left])
                    let mutable entry = struct (-1, -1)
                    if immutableDecls.TryGetValue(name, &entry) then
                        let struct (df, dn) = entry
                        evalQuoteNode arenas rev immutableDecls df dn (depth + 1)
                    else ValueNone
                else ValueNone
            | NodeKind.ExprPrefix ->
                let opTxt = if n.Token >= 0 && n.Token < a.TokenCount then a.TokenText(n.Token) else ""
                match evalQuoteNode arenas rev immutableDecls fileIdx n.Left (depth + 1) with
                | ValueSome (QInt x) when opTxt = "-" -> ValueSome (QInt (-x))
                | ValueSome (QInt x) when opTxt = "+" -> ValueSome (QInt x)
                | _ -> ValueNone
            | NodeKind.ExprApp ->
                // Support `not expr`
                if n.Left >= 0 && n.Left < a.NodeCount then
                    let fnNode = a.Nodes.[n.Left]
                    if byte (fnNode.Header &&& 0xFF) = NodeKind.ExprIdent && fnNode.Token >= 0 && a.TokenText(fnNode.Token) = "not" then
                        match evalQuoteNode arenas rev immutableDecls fileIdx n.Right (depth + 1) with
                        | ValueSome (QBool b) -> ValueSome (QBool (not b))
                        | _ -> ValueNone
                    else ValueNone
                else ValueNone
            | NodeKind.ExprInfix ->
                let opTxt = if n.Token >= 0 && n.Token < a.TokenCount then a.TokenText(n.Token) else ""
                if opTxt = "&&" then
                    match evalQuoteNode arenas rev immutableDecls fileIdx n.Left (depth + 1) with
                    | ValueSome (QBool false) -> ValueSome (QBool false)
                    | ValueSome (QBool true) ->
                        match evalQuoteNode arenas rev immutableDecls fileIdx n.Right (depth + 1) with
                        | ValueSome (QBool r) -> ValueSome (QBool r)
                        | _ -> ValueNone
                    | _ -> ValueNone
                elif opTxt = "||" then
                    match evalQuoteNode arenas rev immutableDecls fileIdx n.Left (depth + 1) with
                    | ValueSome (QBool true) -> ValueSome (QBool true)
                    | ValueSome (QBool false) ->
                        match evalQuoteNode arenas rev immutableDecls fileIdx n.Right (depth + 1) with
                        | ValueSome (QBool r) -> ValueSome (QBool r)
                        | _ -> ValueNone
                    | _ -> ValueNone
                else
                    match evalQuoteNode arenas rev immutableDecls fileIdx n.Left (depth + 1),
                          evalQuoteNode arenas rev immutableDecls fileIdx n.Right (depth + 1) with
                    | ValueSome (QInt x), ValueSome (QInt y) ->
                        match opTxt with
                        | "+" -> ValueSome (QInt (x + y))
                        | "-" -> ValueSome (QInt (x - y))
                        | "*" -> ValueSome (QInt (x * y))
                        | "/" -> if y.IsZero then ValueNone else ValueSome (QInt (x / y))
                        | "%" -> if y.IsZero then ValueNone else ValueSome (QInt (x % y))
                        | "=" -> ValueSome (QBool (x = y))
                        | "<>" -> ValueSome (QBool (x <> y))
                        | "<" -> ValueSome (QBool (x < y))
                        | "<=" -> ValueSome (QBool (x <= y))
                        | ">" -> ValueSome (QBool (x > y))
                        | ">=" -> ValueSome (QBool (x >= y))
                        | _ -> ValueNone
                    | ValueSome (QBool x), ValueSome (QBool y) ->
                        match opTxt with
                        | "=" -> ValueSome (QBool (x = y))
                        | "<>" -> ValueSome (QBool (x <> y))
                        | _ -> ValueNone
                    | ValueSome (QStr x), ValueSome (QStr y) ->
                        match opTxt with
                        | "=" -> ValueSome (QBool (String.Equals(x, y, StringComparison.Ordinal)))
                        | "<>" -> ValueSome (QBool (not (String.Equals(x, y, StringComparison.Ordinal))))
                        | _ -> ValueNone
                    | _, _ -> ValueNone
            | NodeKind.ExprIf ->
                if n.Right >= 3 then
                    match evalQuoteNode arenas rev immutableDecls fileIdx a.Extra.[n.Left] (depth + 1) with
                    | ValueSome (QBool true) -> evalQuoteNode arenas rev immutableDecls fileIdx a.Extra.[n.Left + 1] (depth + 1)
                    | ValueSome (QBool false) -> evalQuoteNode arenas rev immutableDecls fileIdx a.Extra.[n.Left + 2] (depth + 1)
                    | _ -> ValueNone
                else ValueNone
            | _ -> ValueNone

let private extractStaticString
    (arenas: ParseArena[])
    (rev: PhgRevision)
    (immutableDecls: Dictionary<string, struct (int * int)>)
    (fileIdx: int)
    (localId: int) : string option =
    match evalQuoteNode arenas rev immutableDecls fileIdx localId 0 with
    | ValueSome (QStr s) -> Some s
    | _ -> None

let private extractStaticUInt64
    (arenas: ParseArena[])
    (rev: PhgRevision)
    (immutableDecls: Dictionary<string, struct (int * int)>)
    (fileIdx: int)
    (localId: int) : uint64 option =
    match evalQuoteNode arenas rev immutableDecls fileIdx localId 0 with
    | ValueSome (QInt bi) when bi >= BigInteger.Zero && bi <= BigInteger(UInt64.MaxValue) -> Some (uint64 bi)
    | _ -> None

let private extractPermToken (a: ParseArena) (localId: int) : byte =
    if localId < 0 || localId >= a.NodeCount then 0uy
    else
        let n = a.Nodes.[localId]
        let nk = byte (n.Header &&& 0xFF)
        if nk = NodeKind.ExprConst && n.Token >= 0 && a.Tokens.[n.Token].Kind = TokKind.String then
            parseAccessPerm (unquoteString (a.TokenText(n.Token)))
        elif nk = NodeKind.ExprIdent && n.Token >= 0 then
            parseAccessPerm (a.TokenText(n.Token))
        elif nk = NodeKind.ExprLongIdent && n.Right >= 1 then
            parseAccessPerm (a.TokenText(a.Extra.[n.Left + n.Right - 1]))
        else 0uy

/// Flatten an `ExprApp` chain `f a b` into `(headLocalId, [| a; b |])`.
let private collectAppChain (a: ParseArena) (appLocalId: int) : struct (int * int[]) =
    let args = ResizeArray<int>(4)
    let mutable cur = appLocalId
    let mutable guard = 0
    while cur >= 0 && cur < a.NodeCount && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprApp && guard < 16 do
        args.Add(a.Nodes.[cur].Right)
        cur <- a.Nodes.[cur].Left
        guard <- guard + 1
    args.Reverse()
    struct (cur, args.ToArray())

/// Check `ClefPredicate` declarations and static MMIO device-access bindings (`spec/platform-predicates.md`).
/// Zero allocation when no `ExprQuote`, `Mmio.*`, or predicate/MMIO record declarations exist!
let check (ws: CompilerWorkspace) (arenas: ParseArena[]) (rev: PhgRevision) : unit =
    let sn = rev.SyntaxNodeCount
    let subs = rev.Substrates
    subs.Reset()
    if sn <= 0 then ()
    else
        // Fast O(N) scan: does this compilation unit contain any quotation or MMIO intrinsic?
        let mutable hasQuoteOrMmio = false
        let mutable i = 0
        while i < sn && not hasQuoteOrMmio do
            let nk = rev.NodeKind.[i]
            if nk = NodeKind.ExprQuote || PhgIntrinsicTag.moduleOf rev.IntrinsicTag.[i] = PhgIntrinsicModule.Mmio then
                hasQuoteOrMmio <- true
            i <- i + 1
        if not hasQuoteOrMmio then ()
        else
            // 1. Collect immutable top-level / module `let` bindings for compile-time predicate evaluation
            let immutableDecls = Dictionary<string, struct (int * int)>(StringComparer.Ordinal)
            for f = 0 to rev.FileCount - 1 do
                let a = arenas.[f]
                for nid = 0 to a.NodeCount - 1 do
                    let n = a.Nodes.[nid]
                    if byte (n.Header &&& 0xFF) = NodeKind.Binding && n.Right >= 2 then
                        let flags = byte ((n.Header >>> 8) &&& 0xFF)
                        let isMutable = (flags &&& 1uy) <> 0uy
                        let patId = a.Extra.[n.Left]
                        let rhsId = a.Extra.[n.Left + 1]
                        // Only immutable value bindings (zero parameters) are compile-time predicate references
                        if not isMutable && patId >= 0 && patId < a.NodeCount && rhsId >= 0 && rhsId < a.NodeCount then
                            let pat = a.Nodes.[patId]
                            let pk = byte (pat.Header &&& 0xFF)
                            let nameOpt =
                                if pk = NodeKind.PatNamed && pat.Token >= 0 && pat.Token < a.TokenCount then
                                    Some (a.TokenText(pat.Token))
                                elif pk = NodeKind.PatTyped && pat.Left >= 0 && pat.Left < a.NodeCount then
                                    let inner = a.Nodes.[pat.Left]
                                    if byte (inner.Header &&& 0xFF) = NodeKind.PatNamed && inner.Token >= 0 then
                                        Some (a.TokenText(inner.Token))
                                    else None
                                else None
                            match nameOpt with
                            | Some nm when nm.Length > 0 ->
                                if not (immutableDecls.ContainsKey(nm)) then
                                    immutableDecls.[nm] <- struct (f, rhsId)
                            | _ -> ()

            // 2. Discover `ClefPredicate`, `DeviceRegion`, `DeviceRegister`, `DeviceGrant`, `DeviceAccessPlan` records
            let predNames = HashSet<string>(StringComparer.Ordinal)
            let regions = Dictionary<string, RegionDecl>(StringComparer.Ordinal)
            let registers = Dictionary<string, RegisterDecl>(StringComparer.Ordinal)
            let grants = Dictionary<string, GrantDecl>(StringComparer.Ordinal)
            let mutable hasDeviceAccessPlan = false

            for f = 0 to rev.FileCount - 1 do
                let a = arenas.[f]
                let fBase = rev.FileNodeBases.[f]
                for nid = 0 to a.NodeCount - 1 do
                    let n = a.Nodes.[nid]
                    if byte (n.Header &&& 0xFF) = NodeKind.ExprRecord then
                        let fields = getRecordFields a nid
                        let gId = fBase + nid
                        // A. `ClefPredicate = { Name; Condition = <@ ... @>; Source }`
                        if fields.ContainsKey("Name") && fields.ContainsKey("Condition") then
                            let nameNode = fields.["Name"]
                            let condNode = fields.["Condition"]
                            let srcStr =
                                if fields.ContainsKey("Source") then
                                    match extractStaticString arenas rev immutableDecls f fields.["Source"] with
                                    | Some s -> s
                                    | None -> ""
                                else ""
                            match extractStaticString arenas rev immutableDecls f nameNode with
                            | None ->
                                ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, f, nid, 0)
                            | Some predName ->
                                if not (predNames.Add(predName)) then
                                    // Duplicate predicate name -> CCS8209
                                    ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, f, nid, 0)
                                else
                                    let condAst = a.Nodes.[condNode]
                                    let state =
                                        if byte (condAst.Header &&& 0xFF) <> NodeKind.ExprQuote then
                                            // Non-quotation Condition -> malformed declaration (CCS8209)
                                            ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, f, condNode, 0)
                                            PhgPredState.Pending
                                        else
                                            match evalQuoteNode arenas rev immutableDecls f condAst.Left 0 with
                                            | ValueSome (QBool true) -> PhgPredState.Established
                                            | ValueSome (QBool false) -> PhgPredState.Contradicted
                                            | _ -> PhgPredState.Pending
                                    subs.AddPredicate(PhgPredicateEntry(predName, state, srcStr, gId)) |> ignore
                        // B. `DeviceRegion = { RegionName; BaseAddress; Size }`
                        elif fields.ContainsKey("RegionName") && fields.ContainsKey("BaseAddress") && fields.ContainsKey("Size") then
                            match extractStaticString arenas rev immutableDecls f fields.["RegionName"],
                                  extractStaticUInt64 arenas rev immutableDecls f fields.["BaseAddress"],
                                  extractStaticUInt64 arenas rev immutableDecls f fields.["Size"] with
                            | Some rName, Some baseAddr, Some sz when sz > 0UL ->
                                if regions.ContainsKey(rName) then
                                    ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, f, nid, 0)
                                else
                                    regions.[rName] <- { Name = rName; BaseAddress = baseAddr; Size = sz; DeclNodeG = gId }
                            | _ ->
                                ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, f, nid, 0)
                        // C. `DeviceRegister = { RegisterName; Region; Offset; Width; Access }`
                        elif fields.ContainsKey("RegisterName") && fields.ContainsKey("Region") && fields.ContainsKey("Offset") && fields.ContainsKey("Width") then
                            match extractStaticString arenas rev immutableDecls f fields.["RegisterName"],
                                  extractStaticString arenas rev immutableDecls f fields.["Region"],
                                  extractStaticUInt64 arenas rev immutableDecls f fields.["Offset"],
                                  extractStaticUInt64 arenas rev immutableDecls f fields.["Width"] with
                            | Some regName, Some rName, Some off, Some w when (w = 1UL || w = 2UL || w = 4UL) ->
                                let perm =
                                    if fields.ContainsKey("Access") then extractPermToken a fields.["Access"]
                                    else 3uy
                                if perm = 0uy || registers.ContainsKey(regName) then
                                    ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, f, nid, 0)
                                else
                                    registers.[regName] <-
                                        { Name = regName; RegionName = rName; Offset = uint32 off; WidthBytes = byte w; PermMask = perm; DeclNodeG = gId }
                            | _ ->
                                ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, f, nid, 0)
                        // D. `DeviceGrant = { GrantName; Region; Access; Predicate }`
                        elif fields.ContainsKey("GrantName") && fields.ContainsKey("Region") && fields.ContainsKey("Predicate") then
                            match extractStaticString arenas rev immutableDecls f fields.["GrantName"],
                                  extractStaticString arenas rev immutableDecls f fields.["Region"],
                                  extractStaticString arenas rev immutableDecls f fields.["Predicate"] with
                            | Some gName, Some rName, Some pName ->
                                let perm =
                                    if fields.ContainsKey("Access") then extractPermToken a fields.["Access"]
                                    else 3uy
                                if perm = 0uy || grants.ContainsKey(gName) then
                                    ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, f, nid, 0)
                                else
                                    grants.[gName] <-
                                        { Name = gName; RegionName = rName; PermMask = perm; RequiredPredicate = pName; DeclNodeG = gId }
                                hasDeviceAccessPlan <- true
                            | _ ->
                                ws.AddDiag(CompilerDiagCode.BoundaryContractViolation, CompilerSeverity.Error, f, nid, 0)
                        // E. `DeviceAccessPlan`
                        elif fields.ContainsKey("Grants") && fields.ContainsKey("Regions") then
                            hasDeviceAccessPlan <- true

            // 3. Validate every `Mmio.bind8/16/32 grantName registerName` call site (and block raw MMIO when plan active)
            for f = 0 to rev.FileCount - 1 do
                let a = arenas.[f]
                let fBase = rev.FileNodeBases.[f]
                for nid = 0 to a.NodeCount - 1 do
                    let n = a.Nodes.[nid]
                    if byte (n.Header &&& 0xFF) = NodeKind.ExprApp then
                        let parentG = rev.Parent.[fBase + nid]
                        let parentIsApp = parentG >= 0 && parentG < sn && rev.NodeKind.[parentG] = NodeKind.ExprApp && rev.FileNodeBases.[f] + a.Nodes.[parentG - fBase].Left = fBase + nid
                        if not parentIsApp then
                            let struct (headId, args) = collectAppChain a nid
                            if headId >= 0 && headId < a.NodeCount then
                                let headG = fBase + headId
                                if PhgIntrinsicTag.moduleOf rev.IntrinsicTag.[headG] = PhgIntrinsicModule.Mmio then
                                    let hn = a.Nodes.[headId]
                                    if byte (hn.Header &&& 0xFF) = NodeKind.ExprLongIdent && hn.Right >= 2 then
                                        let memTxt = a.TokenText(a.Extra.[hn.Left + hn.Right - 1])
                                        let bindWidth =
                                            match memTxt with
                                            | "bind8"  -> 1uy
                                            | "bind16" -> 2uy
                                            | "bind32" -> 4uy
                                            | _        -> 0uy
                                        if bindWidth > 0uy then
                                            if args.Length < 2 then
                                                ws.AddDiag(CompilerDiagCode.MmioAccessNotEstablished, CompilerSeverity.Error, f, nid, 0)
                                            else
                                                match extractStaticString arenas rev immutableDecls f args.[0],
                                                      extractStaticString arenas rev immutableDecls f args.[1] with
                                                | Some grantName, Some regName ->
                                                    let mutable grant = Unchecked.defaultof<GrantDecl>
                                                    let mutable reg = Unchecked.defaultof<RegisterDecl>
                                                    let mutable region = Unchecked.defaultof<RegionDecl>
                                                    if not (grants.TryGetValue(grantName, &grant)) ||
                                                       not (registers.TryGetValue(regName, &reg)) ||
                                                       not (regions.TryGetValue(reg.RegionName, &region)) ||
                                                       not (String.Equals(grant.RegionName, reg.RegionName, StringComparison.Ordinal)) then
                                                        ws.AddDiag(CompilerDiagCode.MmioAccessNotEstablished, CompilerSeverity.Error, f, nid, 0)
                                                    else
                                                        // Verify predicate is STRICTLY Established (Pending or Contradicted -> CCS8210!)
                                                        let predOk =
                                                            match subs.TryGetPredicate(grant.RequiredPredicate) with
                                                            | ValueSome pe -> pe.State = PhgPredState.Established
                                                            | ValueNone -> false
                                                        let widthOk = reg.WidthBytes = bindWidth
                                                        let alignOk = (reg.Offset % uint32 bindWidth) = 0u
                                                        let boundsOk = uint64 reg.Offset + uint64 bindWidth <= region.Size
                                                        // Effective permission is meet (AND) of grant & register permissions
                                                        let effPerm = grant.PermMask &&& reg.PermMask
                                                        let permOk = effPerm <> 0uy
                                                        if predOk && widthOk && alignOk && boundsOk && permOk then
                                                            subs.AddMmioEvidence(
                                                                PhgMmioEvidence(
                                                                    fBase + nid,
                                                                    grantName,
                                                                    regName,
                                                                    region.BaseAddress,
                                                                    reg.Offset,
                                                                    bindWidth,
                                                                    effPerm,
                                                                    grant.RequiredPredicate)) |> ignore
                                                        else
                                                            ws.AddDiag(CompilerDiagCode.MmioAccessNotEstablished, CompilerSeverity.Error, f, nid, 0)
                                                | _ ->
                                                    // Dynamic/non-immutable grant or register name -> CCS8210
                                                    ws.AddDiag(CompilerDiagCode.MmioAccessNotEstablished, CompilerSeverity.Error, f, nid, 0)
                                        elif hasDeviceAccessPlan && (memTxt = "read8" || memTxt = "read16" || memTxt = "read32" || memTxt = "write8" || memTxt = "write16" || memTxt = "write32") then
                                            // When a DeviceAccessPlan is active, raw integer-address MMIO is closed (`platform-predicates.md` §4)!
                                            if args.Length >= 1 then
                                                let arg0G = fBase + args.[0]
                                                let arg0Tk = rev.Types.KindOf(rev.NodeType.[arg0G])
                                                if isIntegerKind arg0Tk then
                                                    ws.AddDiag(CompilerDiagCode.MmioAccessNotEstablished, CompilerSeverity.Error, f, nid, 0)
