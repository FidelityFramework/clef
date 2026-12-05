module ClefArena.ClefParser

open System
open System.Runtime.CompilerServices
open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds
open ClefArena.Utf8Lexer
open ClefArena.ArenaBuilder

// ============================================================================
// Helpers for token classification and offside checks
// ============================================================================

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isAccessMod (k: byte) =
    k = TokKind.KwPrivate || k = TokKind.KwInternal || k = TokKind.KwPublic

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isIdentOrKwAsMember (k: byte) =
    k = TokKind.Ident || k = TokKind.KwGlobal || k = TokKind.KwDefault || k = TokKind.KwBase || k = TokKind.KwNew

/// Tokens that can never start an expression (delimiters/keywords that terminate an expression or block).
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isExprTerminator (k: byte) =
    k = TokKind.Eof || k = TokKind.RParen || k = TokKind.RBrack || k = TokKind.BarRBrack ||
    k = TokKind.RBrace || k = TokKind.BarRBrace || k = TokKind.GreaterRBrack ||
    k = TokKind.RQuoteTyped || k = TokKind.RQuoteRaw ||
    k = TokKind.InterpPart || k = TokKind.InterpEnd ||
    k = TokKind.Comma || k = TokKind.Colon || k = TokKind.Semicolon || k = TokKind.SemicolonSemi ||
    k = TokKind.KwThen || k = TokKind.KwElse || k = TokKind.KwElif ||
    k = TokKind.KwWith || k = TokKind.KwFinally || k = TokKind.KwIn ||
    k = TokKind.KwDone || k = TokKind.KwEnd || k = TokKind.KwTo || k = TokKind.KwDownto ||
    k = TokKind.KwWhen || k = TokKind.RArrow || k = TokKind.Bar ||
    k = TokKind.KwAnd || k = TokKind.KwAndBang ||
    k = TokKind.KwMember || k = TokKind.KwStatic || k = TokKind.KwAbstract ||
    k = TokKind.KwOverride || k = TokKind.KwDefault || k = TokKind.KwInterface ||
    k = TokKind.KwInherit || k = TokKind.KwVal || k = TokKind.KwType ||
    k = TokKind.KwOpen || k = TokKind.KwModule || k = TokKind.KwNamespace ||
    k = TokKind.KwException

/// 256-entry lookup table for `EmitInfixChainSimd` lookahead `k2`:
///   0uy = safe delimiter / operator (may stay in flat SIMD infix chain)
///   1uy = always bail to general path (app-arg start or `.` postfix)
///   2uy = bail iff right-adjacent unary app arg (`(flags &&& (AdjLeft ||| AdjRight)) = AdjRight`: `-x`, `+x`, `&x`, `&&x`)
///   3uy = bail iff left-adjacent postfix (`(flags &&& AdjLeft) <> 0uy`: `f<T>`)
let private infixLeafStopTable : byte[] =
    let t = Array.zeroCreate<byte> 256
    for k in [|
        TokKind.Dot
        TokKind.Ident; TokKind.Int; TokKind.Float; TokKind.Char; TokKind.String
        TokKind.ByteArray; TokKind.InterpStart; TokKind.InterpFull; TokKind.KeywordString
        TokKind.KwTrue; TokKind.KwFalse; TokKind.KwNull; TokKind.KwBase; TokKind.KwGlobal
        TokKind.LParen; TokKind.LBrack; TokKind.LBrackBar; TokKind.LBrace; TokKind.LBraceBar
        TokKind.LQuoteTyped; TokKind.LQuoteRaw; TokKind.KwBegin; TokKind.KwStruct
        TokKind.OpPrefix; TokKind.Underscore |] do
        t.[int k] <- 1uy
    for k in [| TokKind.Minus; TokKind.Plus; TokKind.Amp; TokKind.AmpAmp |] do
        t.[int k] <- 2uy
    t.[int TokKind.Less] <- 3uy
    t

/// Tokens that can start an application argument (atomic expression).
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private canStartAppArg (st: ParserState) : bool =
    let k = st.CurKind()
    match k with
    | TokKind.Ident | TokKind.Int | TokKind.Float | TokKind.Char | TokKind.String
    | TokKind.ByteArray | TokKind.InterpStart | TokKind.InterpFull | TokKind.KeywordString
    | TokKind.KwTrue | TokKind.KwFalse | TokKind.KwNull | TokKind.KwBase | TokKind.KwGlobal
    | TokKind.LParen | TokKind.LBrack | TokKind.LBrackBar | TokKind.LBrace | TokKind.LBraceBar
    | TokKind.LQuoteTyped | TokKind.LQuoteRaw | TokKind.KwBegin | TokKind.KwStruct
    | TokKind.OpPrefix | TokKind.Underscore -> true
    // Adjacent unary `-x` or `+x` as application argument: space before `-`, no space after `-`
    | TokKind.Minus | TokKind.Plus ->
        (not (st.IsAdjLeft())) && st.IsAdjRight()
    | TokKind.Amp | TokKind.AmpAmp ->
        (not (st.IsAdjLeft())) && st.IsAdjRight()
    | _ -> false

/// Check if current token is offside (on a new line with col <= stopCol, or col < minCol).
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isOffside (st: ParserState) (minCol: int) : bool =
    minCol >= 0 && st.HasNewlineBefore() && st.CurCol() < minCol

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isSameOrDedent (st: ParserState) (col: int) : bool =
    col >= 0 && st.HasNewlineBefore() && st.CurCol() <= col

/// Parse a dotted LongIdent: `A.B.C` (emitting `ExprIdent` for 1 segment or `ExprLongIdent` / N-ary for >1).
let private parseLongIdentTokens (st: ParserState) (mark: int) : int =
    if st.CurKind() = TokKind.Ident || st.CurKind() = TokKind.KwGlobal then
        let first = st.Advance()
        st.PushScratch(first)
        while st.CurKind() = TokKind.Dot && st.PeekKind(1) = TokKind.Ident do
            st.Advance() |> ignore // '.'
            st.PushScratch(st.Advance())
        st.MarkScratch() - mark
    else
        st.MarkScratch() - mark

let private parseLongIdentParts (st: ParserState) : int =
    let mark = st.MarkScratch()
    if st.CurKind() = TokKind.Ident || st.CurKind() = TokKind.KwGlobal then
        st.PushScratch(st.Advance())
        while st.CurKind() = TokKind.Dot && st.PeekKind(1) = TokKind.Ident do
            st.Advance() |> ignore
            st.PushScratch(st.Advance())
    mark

/// Parse optional access modifier (`private` | `internal` | `public`), returning flag bits.
let private parseAccess (st: ParserState) : byte =
    match st.CurKind() with
    | TokKind.KwPrivate -> st.Advance() |> ignore; 1uy
    | TokKind.KwInternal -> st.Advance() |> ignore; 2uy
    | TokKind.KwPublic -> st.Advance() |> ignore; 3uy
    | _ -> 0uy

// ============================================================================
// Mutually recursive parsers: Attributes, Types, Patterns, Expressions, Decls
// ============================================================================

/// Parse `[<Attr1; Attr2(arg)>]` attribute lists (zero or more consecutive blocks).
let rec private parseAttributes (st: ParserState) : int =
    if st.CurKind() <> TokKind.LBrackLess then -1
    else
        let outerMark = st.MarkScratch()
        let firstTok = st.Pos
        while st.CurKind() = TokKind.LBrackLess do
            let openTok = st.Advance()
            let mutable more = true
            let mutable parsedAny = false
            while more && st.CurKind() <> TokKind.GreaterRBrack && st.CurKind() <> TokKind.Eof do
                let before = st.Pos
                let attrTok = st.Pos
                // Optional target `assembly:` / `return:` / `field:`
                if (st.CurKind() = TokKind.Ident || st.CurKind() = TokKind.KwReturn || st.CurKind() = TokKind.KwModule || st.CurKind() = TokKind.KwType) &&
                   st.PeekKind(1) = TokKind.Colon then
                    st.Advance() |> ignore
                    st.Advance() |> ignore
                if st.CurKind() <> TokKind.Ident && st.CurKind() <> TokKind.KwGlobal then
                    st.MarkError()
                let idMark = parseLongIdentParts st
                let idNode = st.EmitNary(NodeKind.ExprLongIdent, 0uy, 0, attrTok, idMark)
                // Optional attribute arguments `(...)` or literal/ident arg
                let argNode =
                    if st.CurKind() = TokKind.LParen || st.CurKind() = TokKind.String || st.CurKind() = TokKind.Int ||
                       st.CurKind() = TokKind.KwTrue || st.CurKind() = TokKind.KwFalse then
                        parseAtomicExpr st -1
                    else -1
                let attrNode = st.EmitBinary(NodeKind.Attribute, attrTok, idNode, argNode)
                st.PushScratch(attrNode)
                parsedAny <- true
                if st.CurKind() = TokKind.Semicolon then st.Advance() |> ignore
                elif st.CurKind() = TokKind.GreaterRBrack then more <- false
                else
                    if st.Pos = before then st.MarkError(); st.Advance() |> ignore
                    more <- false
            if not parsedAny then st.MarkError()
            if st.CurKind() = TokKind.GreaterRBrack then st.Advance() |> ignore
            elif st.CurKind() = TokKind.Greater && st.PeekKind(1) = TokKind.RBrack then
                st.Advance() |> ignore; st.Advance() |> ignore
            else st.MarkError()
            ignore openTok
        st.EmitNary(NodeKind.AttributeList, 0uy, 0, firstTok, outerMark)

// ----------------------------------------------------------------------------
// Types & Units of Measure
// ----------------------------------------------------------------------------

and private parseMeasureAtom (st: ParserState) : int =
    let k = st.CurKind()
    if k = TokKind.Int then
        let t = st.Advance()
        st.EmitLeaf(NodeKind.TypeStaticConst, t)
    elif k = TokKind.TypeVar then
        let t = st.Advance()
        st.EmitLeaf(NodeKind.TypeVar, t)
    elif k = TokKind.Underscore then
        let t = st.Advance()
        st.EmitLeaf(NodeKind.TypeAnon, t)
    elif k = TokKind.LParen then
        let t = st.Advance()
        let inner = parseMeasureExpr st
        if st.CurKind() = TokKind.RParen then st.Advance() |> ignore else st.MarkError()
        st.EmitUnary(NodeKind.TypeParen, t, inner)
    elif k = TokKind.Ident || k = TokKind.KwGlobal then
        let tok = st.Pos
        let mark = parseLongIdentParts st
        let baseNode = st.EmitNary(NodeKind.TypeLongIdent, 0uy, 0, tok, mark)
        baseNode
    else
        st.MarkError()
        st.EmitLeaf(NodeKind.TypeAnon, st.Pos)

and private parseMeasurePow (st: ParserState) : int =
    let mutable left = parseMeasureAtom st
    if st.CurKind() = TokKind.Caret then
        let op = st.Advance()
        let neg =
            if st.CurKind() = TokKind.Minus then st.Advance() |> ignore; 1uy else 0uy
        let expNode =
            if st.CurKind() = TokKind.LParen then
                let p = st.Advance()
                let neg2 = if st.CurKind() = TokKind.Minus then st.Advance() |> ignore; 1uy else 0uy
                let n = if st.CurKind() = TokKind.Int then st.EmitLeaf(NodeKind.TypeStaticConst, st.Advance()) else st.MarkError(); -1
                if st.CurKind() = TokKind.RParen then st.Advance() |> ignore else st.MarkError()
                st.Emit(NodeKind.TypeParen, neg2, 0, p, n, -1)
            elif st.CurKind() = TokKind.Int then
                st.EmitLeaf(NodeKind.TypeStaticConst, st.Advance())
            else
                st.MarkError(); -1
        left <- st.Emit(NodeKind.TypeMeasurePower, neg, 0, op, left, expNode)
    elif st.CurKind() = TokKind.OpAtHat && st.TokEquals(st.Pos, "^-"B) then
        let op = st.Advance()
        let expNode =
            if st.CurKind() = TokKind.Int then st.EmitLeaf(NodeKind.TypeStaticConst, st.Advance())
            else st.MarkError(); -1
        left <- st.Emit(NodeKind.TypeMeasurePower, 1uy, 0, op, left, expNode)
    left

and private parseMeasureExpr (st: ParserState) : int =
    let mutable left = parseMeasurePow st
    let mutable cont = true
    while cont do
        let k = st.CurKind()
        if k = TokKind.Star then
            let op = st.Advance()
            let right = parseMeasurePow st
            left <- st.EmitBinary(NodeKind.TypeMeasureProd, op, left, right)
        elif k = TokKind.OpStarDivMod && st.TokEquals(st.Pos, "/"B) then
            let op = st.Advance()
            let right = parseMeasurePow st
            left <- st.EmitBinary(NodeKind.TypeMeasureDivide, op, left, right)
        elif k = TokKind.Ident || k = TokKind.LParen || k = TokKind.TypeVar then
            // Implicit product in units of measure: `kg m / s^2`
            let op = st.Pos
            let right = parseMeasurePow st
            left <- st.EmitBinary(NodeKind.TypeMeasureProd, op, left, right)
        else
            cont <- false
    left

and private parseTypeAtom (st: ParserState) : int =
    let k = st.CurKind()
    let mutable node =
        match k with
        | TokKind.TypeVar ->
            st.EmitLeaf(NodeKind.TypeVar, st.Advance())
        | TokKind.Underscore ->
            st.EmitLeaf(NodeKind.TypeAnon, st.Advance())
        | TokKind.Hash ->
            let t = st.Advance()
            let inner = parseTypeAtom st
            st.EmitUnary(NodeKind.TypeHashConstraint, t, inner)
        | TokKind.Int | TokKind.String | TokKind.KwTrue | TokKind.KwFalse | TokKind.KwNull ->
            st.EmitLeaf(NodeKind.TypeStaticConst, st.Advance())
        | TokKind.Minus when st.PeekKind(1) = TokKind.Int ->
            let t = st.Advance()
            let n = st.Advance()
            st.Emit(NodeKind.TypeStaticConst, 1uy, 0, t, n, -1)
        | TokKind.KwConst ->
            let t = st.Advance()
            let e = parseAtomicExpr st -1
            st.EmitUnary(NodeKind.TypeStaticConst, t, e)
        | TokKind.KwStruct when st.PeekKind(1) = TokKind.LParen || st.PeekKind(1) = TokKind.LBraceBar ->
            let sTok = st.Advance()
            if st.CurKind() = TokKind.LParen then
                let inner = parseTypeAtom st
                st.Emit(NodeKind.TypeParen, 2uy, 0, sTok, inner, -1)
            else
                parseAnonRecdType st true
        | TokKind.LBraceBar ->
            parseAnonRecdType st false
        | TokKind.LParen ->
            let openTok = st.Advance()
            if st.CurKind() = TokKind.RParen then
                st.Advance() |> ignore
                st.EmitNary(NodeKind.TypeLongIdent, 0uy, 0, openTok, st.MarkScratch())
            else
                let first = parseType st
                if st.CurKind() = TokKind.Comma then
                    // Prefix generic tuple args: `('a, 'b) Result`
                    let mark = st.MarkScratch()
                    st.PushScratch(first)
                    while st.CurKind() = TokKind.Comma do
                        st.Advance() |> ignore
                        st.PushScratch(parseType st)
                    if st.CurKind() = TokKind.RParen then st.Advance() |> ignore else st.MarkError()
                    let argsNode = st.EmitNary(NodeKind.TypeParen, 1uy, 0, openTok, mark)
                    if st.CurKind() = TokKind.Ident || st.CurKind() = TokKind.KwGlobal then
                        let idTok = st.Pos
                        let idMark = parseLongIdentParts st
                        let head = st.EmitNary(NodeKind.TypeLongIdent, 0uy, 0, idTok, idMark)
                        let appMark = st.MarkScratch()
                        st.PushScratch(head)
                        st.PushScratch(argsNode)
                        st.EmitNary(NodeKind.TypeApp, 0uy, 0, idTok, appMark)
                    else
                        argsNode
                else
                    if st.CurKind() = TokKind.RParen then st.Advance() |> ignore else st.MarkError()
                    st.EmitUnary(NodeKind.TypeParen, openTok, first)
        | TokKind.Ident | TokKind.KwGlobal | TokKind.KwBase ->
            let tok = st.Pos
            // Check signature parameter `name: Type` or `?name: Type`
            let idMark = parseLongIdentParts st
            let count = st.MarkScratch() - idMark
            let baseNode = st.EmitNary(NodeKind.TypeLongIdent, 0uy, count, tok, idMark)
            // Optional `<typeArgs>` or `<measureExpr>`
            if st.CurKind() = TokKind.Less then
                parseAngleTypeArgs st baseNode
            else
                baseNode
        | TokKind.QMark when st.PeekKind(1) = TokKind.Ident && st.PeekKind(2) = TokKind.Colon ->
            let q = st.Advance()
            let id = st.Advance()
            st.Advance() |> ignore // ':'
            let ty = parseType st
            st.Emit(NodeKind.TypeSigParam, 1uy, id, q, ty, -1)
        | _ ->
            st.MarkError()
            st.EmitLeaf(NodeKind.TypeAnon, st.Advance())

    // Postfix type constructors: `int list`, `int option`, `int[]`, `int[,]`, `float<m/s> array`, `T | null`
    let mutable post = true
    while post do
        let pk = st.CurKind()
        if pk = TokKind.LBrack && st.IsAdjLeft() then
            let bTok = st.Advance()
            let mutable rank = 1
            while st.CurKind() = TokKind.Comma do
                st.Advance() |> ignore
                rank <- rank + 1
            if st.CurKind() = TokKind.RBrack then st.Advance() |> ignore else st.MarkError()
            node <- st.Emit(NodeKind.TypeArray, byte rank, 0, bTok, node, -1)
        elif (pk = TokKind.Ident || pk = TokKind.KwGlobal) && not (st.HasNewlineBefore()) then
            // Postfix type application like `int list`, `string option`, `'a seq`
            // Do NOT consume if followed by `:` (named parameter/field)
            if st.PeekKind(1) = TokKind.Colon then
                post <- false
            else
                let idTok = st.Pos
                let idMark = parseLongIdentParts st
                let ctor = st.EmitNary(NodeKind.TypeLongIdent, 0uy, 0, idTok, idMark)
                let appMark = st.MarkScratch()
                st.PushScratch(ctor)
                st.PushScratch(node)
                node <- st.EmitNary(NodeKind.TypeApp, 1uy, 0, idTok, appMark)
        elif pk = TokKind.Caret then
            // Measure power inside generic args like `<m^2>`
            let op = st.Advance()
            let neg = if st.CurKind() = TokKind.Minus then st.Advance() |> ignore; 1uy else 0uy
            let expNode =
                if st.CurKind() = TokKind.Int then st.EmitLeaf(NodeKind.TypeStaticConst, st.Advance())
                elif st.CurKind() = TokKind.LParen then
                    let p = st.Advance()
                    let neg2 = if st.CurKind() = TokKind.Minus then st.Advance() |> ignore; 1uy else 0uy
                    let n = if st.CurKind() = TokKind.Int then st.EmitLeaf(NodeKind.TypeStaticConst, st.Advance()) else -1
                    if st.CurKind() = TokKind.RParen then st.Advance() |> ignore else st.MarkError()
                    st.Emit(NodeKind.TypeParen, neg2, 0, p, n, -1)
                else st.MarkError(); -1
            node <- st.Emit(NodeKind.TypeMeasurePower, neg, 0, op, node, expNode)
        elif pk = TokKind.OpAtHat && st.TokEquals(st.Pos, "^-"B) then
            let op = st.Advance()
            let expNode = if st.CurKind() = TokKind.Int then st.EmitLeaf(NodeKind.TypeStaticConst, st.Advance()) else st.MarkError(); -1
            node <- st.Emit(NodeKind.TypeMeasurePower, 1uy, 0, op, node, expNode)
        elif pk = TokKind.OpStarDivMod && st.TokEquals(st.Pos, "/"B) then
            // Measure division inside `<m/s>` or `<m/s^2>`
            let op = st.Advance()
            let rhs = parseTypeAtom st
            node <- st.EmitBinary(NodeKind.TypeMeasureDivide, op, node, rhs)
        elif pk = TokKind.Bar && st.PeekKind(1) = TokKind.KwNull then
            let bTok = st.Advance()
            st.Advance() |> ignore
            node <- st.EmitUnary(NodeKind.TypeWithNull, bTok, node)
        else
            post <- false
    node

and private parseAngleTypeArgs (st: ParserState) (headNode: int) : int =
    let ltTok = st.Advance() // '<'
    let mark = st.MarkScratch()
    st.PushScratch(headNode)
    if not (st.TryConsumeGreater()) then
        let mutable more = true
        while more && st.CurKind() <> TokKind.Eof do
            st.PushScratch(parseType st)
            if st.CurKind() = TokKind.Comma then st.Advance() |> ignore
            elif st.TryConsumeGreater() then more <- false
            else st.MarkError(); more <- false
        if more then st.MarkError()
    st.EmitNary(NodeKind.TypeApp, 0uy, 0, ltTok, mark)

and private parseAnonRecdType (st: ParserState) (isStruct: bool) : int =
    let openTok = st.Advance() // '{|'
    let mark = st.MarkScratch()
    while st.CurKind() <> TokKind.BarRBrace && st.CurKind() <> TokKind.Eof do
        let fTok = st.Pos
        if st.CurKind() = TokKind.Ident then st.Advance() |> ignore else st.MarkError()
        if st.CurKind() = TokKind.Colon then st.Advance() |> ignore else st.MarkError()
        let ty = parseType st
        st.PushScratch(st.EmitUnary(NodeKind.RecordField, fTok, ty))
        if st.CurKind() = TokKind.Semicolon then st.Advance() |> ignore
        elif st.CurKind() <> TokKind.BarRBrace && not (st.HasNewlineBefore()) then st.MarkError()
        if st.Pos = fTok then st.MarkError(); st.Advance() |> ignore
    if st.CurKind() = TokKind.BarRBrace then st.Advance() |> ignore else st.MarkError()
    st.EmitNary(NodeKind.TypeAnonRecd, (if isStruct then 1uy else 0uy), 0, openTok, mark)

and private parseTupleType (st: ParserState) : int =
    // Handle optional parameter label `name: Type` inside tuple/sig types
    let parseElem () =
        if st.CurKind() = TokKind.Ident && st.PeekKind(1) = TokKind.Colon then
            let id = st.Advance()
            st.Advance() |> ignore
            let ty = parseTypeAtom st
            st.EmitUnary(NodeKind.TypeSigParam, id, ty)
        else
            parseTypeAtom st
    let first = parseElem ()
    if st.CurKind() <> TokKind.Star then
        first
    else
        let starTok = st.Pos
        let mark = st.MarkScratch()
        st.PushScratch(first)
        while st.CurKind() = TokKind.Star do
            st.Advance() |> ignore
            st.PushScratch(parseElem ())
        st.EmitNary(NodeKind.TypeTuple, 0uy, 0, starTok, mark)

and private parseFunType (st: ParserState) : int =
    let left = parseTupleType st
    if st.CurKind() = TokKind.RArrow then
        let arrow = st.Advance()
        let right = parseFunType st // right-associative
        st.EmitBinary(NodeKind.TypeFun, arrow, left, right)
    else
        left

and private parseType (st: ParserState) : int =
    let mutable ty = parseFunType st
    // Optional `when` type constraints
    if st.CurKind() = TokKind.KwWhen then
        let wTok = st.Advance()
        let mark = st.MarkScratch()
        st.PushScratch(ty)
        let mutable more = true
        while more && st.CurKind() <> TokKind.Eof do
            st.PushScratch(parseTypeConstraint st)
            if st.CurKind() = TokKind.KwAnd then st.Advance() |> ignore
            else more <- false
        ty <- st.EmitNary(NodeKind.TypeWithConstraints, 0uy, 0, wTok, mark)
    ty

and private parseTypeConstraint (st: ParserState) : int =
    let tok = st.Pos
    let lhs = parseTypeAtom st
    if st.CurKind() = TokKind.Colon then
        st.Advance() |> ignore
        let rhs =
            if st.CurKind() = TokKind.LParen then
                // Member / ctor / delegate constraint: `(new : unit -> 'a)` or `(static member (+): ...)`
                let p = st.Advance()
                let mutable depth = 1
                while depth > 0 && st.CurKind() <> TokKind.Eof do
                    if st.CurKind() = TokKind.LParen then depth <- depth + 1
                    elif st.CurKind() = TokKind.RParen then depth <- depth - 1
                    st.Advance() |> ignore
                st.EmitLeaf(NodeKind.TypeConstraint, p)
            elif st.CurKind() = TokKind.KwStruct || st.CurKind() = TokKind.KwNull || st.CurKind() = TokKind.KwDelegate then
                let k = st.Advance()
                if st.CurKind() = TokKind.KwOf then
                    st.Advance() |> ignore
                    let dt = parseType st
                    st.EmitUnary(NodeKind.TypeConstraint, k, dt)
                else
                    st.EmitLeaf(NodeKind.TypeConstraint, k)
            elif st.CurKind() = TokKind.Ident && (st.TokEquals(st.Pos, "not"B) && st.PeekKind(1) = TokKind.KwStruct) then
                let n = st.Advance()
                st.Advance() |> ignore
                st.EmitLeaf(NodeKind.TypeConstraint, n)
            else
                parseType st
        st.EmitBinary(NodeKind.TypeConstraint, tok, lhs, rhs)
    elif st.CurKind() = TokKind.ColonGreater then
        st.Advance() |> ignore
        let rhs = parseType st
        st.EmitBinary(NodeKind.TypeConstraint, tok, lhs, rhs)
    else
        lhs

// ----------------------------------------------------------------------------
// Patterns
// ----------------------------------------------------------------------------

and private parseAtomicPat (st: ParserState) : int =
    let attrs = parseAttributes st
    let pat =
        let k = st.CurKind()
        match k with
        | TokKind.Underscore ->
            let u = st.Advance()
            if st.CurKind() = TokKind.Dot && st.PeekKind(1) = TokKind.Ident then
                // Member pattern `_.MemberName`
                let mark = st.MarkScratch()
                st.PushScratch(u)
                while st.CurKind() = TokKind.Dot && st.PeekKind(1) = TokKind.Ident do
                    st.Advance() |> ignore
                    st.PushScratch(st.Advance())
                st.EmitNary(NodeKind.PatLongIdent, 0uy, 0, u, mark)
            else
                st.EmitLeaf(NodeKind.PatWild, u)
        | TokKind.KwNull ->
            st.EmitLeaf(NodeKind.PatNull, st.Advance())
        | TokKind.KwTrue | TokKind.KwFalse | TokKind.Int | TokKind.Float | TokKind.Char | TokKind.String | TokKind.ByteArray | TokKind.KeywordString ->
            let t = st.Advance()
            if (k = TokKind.Int || k = TokKind.Float) && st.CurKind() = TokKind.Less && st.IsAdjLeft() then
                let lt = st.Advance()
                let m =
                    if st.TryConsumeGreater() then -1
                    else
                        let me = parseMeasureExpr st
                        if not (st.TryConsumeGreater()) then st.MarkError()
                        me
                st.EmitBinary(NodeKind.PatConst, t, lt, m)
            else
                st.EmitLeaf(NodeKind.PatConst, t)
        | TokKind.Minus when st.PeekKind(1) = TokKind.Int || st.PeekKind(1) = TokKind.Float ->
            let m = st.Advance()
            let n = st.Advance()
            st.Emit(NodeKind.PatConst, 1uy, 0, m, n, -1)
        | TokKind.KwMutable ->
            let mTok = st.Advance()
            let acc = parseAccess st
            if st.CurKind() = TokKind.Ident then
                let id = st.Advance()
                st.Emit(NodeKind.PatNamed, (1uy ||| (acc <<< 2)), mTok, id, -1, -1)
            else
                st.MarkError(); st.EmitLeaf(NodeKind.PatWild, mTok)
        | TokKind.KwPrivate | TokKind.KwInternal | TokKind.KwPublic ->
            let acc = parseAccess st
            let mutFlag = if st.CurKind() = TokKind.KwMutable then st.Advance() |> ignore; 1uy else 0uy
            let inner = parseAtomicPat st
            st.Emit(NodeKind.PatNamed, (mutFlag ||| (acc <<< 2)), st.Pos, inner, -1, -1)
        | TokKind.QMark when st.PeekKind(1) = TokKind.Ident ->
            let q = st.Advance()
            let id = st.Advance()
            st.Emit(NodeKind.PatOptionalVal, 0uy, 0, id, q, -1)
        | TokKind.ColonQMark ->
            let tok = st.Advance()
            let ty = parseTypeAtom st
            st.EmitUnary(NodeKind.PatIsInst, tok, ty)
        | TokKind.LParen ->
            let openTok = st.Advance()
            if st.CurKind() = TokKind.RParen then
                st.Advance() |> ignore
                st.EmitLeaf(NodeKind.PatUnit, openTok)
            elif st.CurKind() = TokKind.Bar then
                // Active pattern definition `(|A|B|)` or `(|A|_|)`
                let mark = st.MarkScratch()
                while st.CurKind() = TokKind.Bar do
                    st.Advance() |> ignore
                    if st.CurKind() = TokKind.Ident || st.CurKind() = TokKind.Underscore then
                        st.PushScratch(st.Advance())
                if st.CurKind() = TokKind.RParen then st.Advance() |> ignore else st.MarkError()
                st.EmitNary(NodeKind.PatNamed, 2uy, 0, openTok, mark)
            elif isOpPattern st then
                // Operator definition `(+)`, `(|>)`, `(*)`
                let opTok = st.Advance()
                if st.CurKind() = TokKind.RParen then st.Advance() |> ignore else st.MarkError()
                st.Emit(NodeKind.PatNamed, 4uy, 0, opTok, -1, -1)
            else
                let inner = parsePat st
                if st.CurKind() = TokKind.RParen then st.Advance() |> ignore else st.MarkError()
                st.EmitUnary(NodeKind.PatParen, openTok, inner)
        | TokKind.KwStruct when st.PeekKind(1) = TokKind.LParen ->
            let sTok = st.Advance()
            let p = parseAtomicPat st
            st.Emit(NodeKind.PatParen, 1uy, 0, sTok, p, -1)
        | TokKind.LBrack ->
            let openTok = st.Advance()
            let mark = st.MarkScratch()
            while st.CurKind() <> TokKind.RBrack && st.CurKind() <> TokKind.Eof do
                let before = st.Pos
                st.PushScratch(parsePat st)
                if st.CurKind() = TokKind.Semicolon then st.Advance() |> ignore
                elif st.Pos = before then st.MarkError(); st.Advance() |> ignore
            if st.CurKind() = TokKind.RBrack then st.Advance() |> ignore else st.MarkError()
            st.EmitNary(NodeKind.PatList, 0uy, 0, openTok, mark)
        | TokKind.LBrackBar ->
            let openTok = st.Advance()
            let mark = st.MarkScratch()
            while st.CurKind() <> TokKind.BarRBrack && st.CurKind() <> TokKind.Eof do
                let before = st.Pos
                st.PushScratch(parsePat st)
                if st.CurKind() = TokKind.Semicolon then st.Advance() |> ignore
                elif st.Pos = before then st.MarkError(); st.Advance() |> ignore
            if st.CurKind() = TokKind.BarRBrack then st.Advance() |> ignore else st.MarkError()
            st.EmitNary(NodeKind.PatArray, 0uy, 0, openTok, mark)
        | TokKind.LBrace ->
            let openTok = st.Advance()
            let mark = st.MarkScratch()
            while st.CurKind() <> TokKind.RBrace && st.CurKind() <> TokKind.Eof do
                let fTok = st.Pos
                if st.CurKind() <> TokKind.Ident && st.CurKind() <> TokKind.KwGlobal then
                    st.MarkError()
                let idMark = parseLongIdentParts st
                let idNode = st.EmitNary(NodeKind.ExprLongIdent, 0uy, 0, fTok, idMark)
                if st.CurKind() = TokKind.Equals then st.Advance() |> ignore else st.MarkError()
                let fPat = parsePat st
                st.PushScratch(st.EmitBinary(NodeKind.PatRecordField, fTok, idNode, fPat))
                if st.CurKind() = TokKind.Semicolon then st.Advance() |> ignore
                elif st.CurKind() <> TokKind.RBrace && not (st.HasNewlineBefore()) then st.MarkError()
                if st.Pos = fTok then st.MarkError(); st.Advance() |> ignore
            if st.CurKind() = TokKind.RBrace then st.Advance() |> ignore else st.MarkError()
            st.EmitNary(NodeKind.PatRecord, 0uy, 0, openTok, mark)
        | TokKind.Ident | TokKind.KwGlobal | TokKind.KwBase ->
            let tok = st.Pos
            if st.PeekKind(1) = TokKind.Dot && st.PeekKind(2) = TokKind.Ident then
                let idMark = parseLongIdentParts st
                st.EmitNary(NodeKind.PatLongIdent, 0uy, 0, tok, idMark)
            else
                let id = st.Advance()
                let b0 = st.TokByte(id, 0)
                if b0 >= 'A'B && b0 <= 'Z'B then
                    st.EmitLeaf(NodeKind.PatLongIdent, id)
                else
                    st.EmitLeaf(NodeKind.PatNamed, id)
        | _ ->
            st.MarkError()
            st.EmitLeaf(NodeKind.PatWild, st.Advance())
    if attrs >= 0 then st.EmitBinary(NodeKind.PatAttrib, st.Pos, attrs, pat) else pat

and private isOpPattern (st: ParserState) : bool =
    let k = st.CurKind()
    let next = st.PeekKind(1)
    next = TokKind.RParen && (
        k = TokKind.Plus || k = TokKind.Minus || k = TokKind.Star || k = TokKind.Equals ||
        k = TokKind.Less || k = TokKind.Greater || k = TokKind.Amp || k = TokKind.AmpAmp ||
        k = TokKind.BarBar || k = TokKind.Dollar || k = TokKind.Percent || k = TokKind.Caret ||
        k = TokKind.QMark || k = TokKind.QMarkQMark || k = TokKind.ColonEquals ||
        k = TokKind.OpCompare || k = TokKind.OpAtHat || k = TokKind.OpPlusMinus ||
        k = TokKind.OpStarDivMod || k = TokKind.OpStarStar || k = TokKind.OpPrefix ||
        k = TokKind.OpBar || k = TokKind.OpAmp || k = TokKind.OpDynamic)

and private canStartPatArg (st: ParserState) : bool =
    match st.CurKind() with
    | TokKind.Ident | TokKind.Underscore | TokKind.LParen | TokKind.LBrack | TokKind.LBrackBar
    | TokKind.LBrace | TokKind.Int | TokKind.Float | TokKind.Char | TokKind.String | TokKind.ByteArray
    | TokKind.KwTrue | TokKind.KwFalse | TokKind.KwNull | TokKind.KwStruct | TokKind.QMark
    | TokKind.LBrackLess -> true
    | TokKind.Minus -> st.PeekKind(1) = TokKind.Int || st.PeekKind(1) = TokKind.Float
    | _ -> false

/// Parse constructor/application pattern: `Some x`, `Node (l, r)`, `Pair(a, b)`
and private parseAppPat (st: ParserState) : int =
    let head = parseAtomicPat st
    let headKind = nodeKind &st.Nodes.[head]
    if (headKind = NodeKind.PatLongIdent || headKind = NodeKind.PatNamed) &&
       not (st.HasNewlineBefore()) && canStartPatArg st then
        let tok = st.Nodes.[head].Token
        let mark = st.MarkScratch()
        st.PushScratch(head)
        while not (st.HasNewlineBefore()) && canStartPatArg st do
            st.PushScratch(parseAtomicPat st)
        st.EmitNary(NodeKind.PatLongIdent, 1uy, 0, tok, mark)
    else
        head

and private parseConsPat (st: ParserState) : int =
    let left = parseAppPat st
    if st.CurKind() = TokKind.ColonColon then
        let op = st.Advance()
        let right = parseConsPat st // right-associative
        st.EmitBinary(NodeKind.PatCons, op, left, right)
    else
        left

and private parseAsPat (st: ParserState) : int =
    let mutable p = parseConsPat st
    if st.CurKind() = TokKind.KwAs then
        let tok = st.Advance()
        let name = if st.CurKind() = TokKind.Ident then st.EmitLeaf(NodeKind.PatNamed, st.Advance()) else st.MarkError(); -1
        p <- st.EmitBinary(NodeKind.PatAs, tok, p, name)
    p

and private parseOrAndPat (st: ParserState) : int =
    let mutable left = parseAsPat st
    let mutable cont = true
    while cont do
        if st.CurKind() = TokKind.Amp then
            let tok = st.Advance()
            let right = parseAsPat st
            left <- st.EmitBinary(NodeKind.PatAnds, tok, left, right)
        elif st.CurKind() = TokKind.Bar && not (st.HasNewlineBefore()) then
            // Inline or-pattern `A | B` (when `|` is NOT at start of a new match-clause line!)
            // Actually also check next isn't a match clause boundary; inside parens or before `->`/`when`/`=`, `|` is PatOr
            let tok = st.Advance()
            let right = parseAsPat st
            left <- st.EmitBinary(NodeKind.PatOr, tok, left, right)
        else
            cont <- false
    left

and private parseTypedPat (st: ParserState) : int =
    let mutable p = parseOrAndPat st
    if st.CurKind() = TokKind.Colon then
        let c = st.Advance()
        let ty = parseType st
        p <- st.EmitBinary(NodeKind.PatTyped, c, p, ty)
    p

and private parsePat (st: ParserState) : int =
    let first = parseTypedPat st
    if st.CurKind() <> TokKind.Comma then
        first
    else
        let cTok = st.Pos
        let mark = st.MarkScratch()
        st.PushScratch(first)
        while st.CurKind() = TokKind.Comma do
            st.Advance() |> ignore
            st.PushScratch(parseTypedPat st)
        let tup = st.EmitNary(NodeKind.PatTuple, 0uy, 0, cTok, mark)
        if st.CurKind() = TokKind.Colon then
            let c = st.Advance()
            let ty = parseType st
            st.EmitBinary(NodeKind.PatTyped, c, tup, ty)
        elif st.CurKind() = TokKind.KwAs then
            let a = st.Advance()
            let name = if st.CurKind() = TokKind.Ident then st.EmitLeaf(NodeKind.PatNamed, st.Advance()) else -1
            st.EmitBinary(NodeKind.PatAs, a, tup, name)
        else
            tup

/// Parse a binding head pattern (`let f x y = ...` or `let (a, b) = ...` or `let x : int = ...`).
/// Returns `(headPatNode, returnTypeOpt, isFuncArgs)`.
and private parseBindingHead (st: ParserState) (letCol: int) : struct (int * int) =
    // Parse head name/pattern (without swallowing `=` or `:`)
    let first = parseAtomicPat st
    let headKind = nodeKind &st.Nodes.[first]
    let headPat =
        if (headKind = NodeKind.PatNamed || headKind = NodeKind.PatLongIdent) &&
           st.CurKind() <> TokKind.Equals && st.CurKind() <> TokKind.Colon &&
           st.CurKind() <> TokKind.Comma && (not (st.HasNewlineBefore()) || st.CurCol() > letCol) then
            // Optional generic type parameters on function: `let f<'a, 'b> x = ...`
            if st.CurKind() = TokKind.Less && st.IsAdjLeft() then
                let save = st.Save()
                st.Advance() |> ignore
                let mutable ok = true
                let mutable closed = false
                let mutable expectParam = true
                while ok && not closed do
                    if st.TryConsumeGreater() then
                        closed <- true
                    elif expectParam then
                        if st.CurKind() = TokKind.LBrackLess then
                            let errBefore = st.HasError
                            parseAttributes st |> ignore
                            if st.HasError && not errBefore then ok <- false
                        if ok then
                            if st.CurKind() = TokKind.TypeVar || st.CurKind() = TokKind.Ident ||
                               (st.CurKind() = TokKind.Caret && st.PeekKind(1) = TokKind.Ident) then
                                if st.CurKind() = TokKind.Caret then st.Advance() |> ignore
                                st.Advance() |> ignore
                                expectParam <- false
                            else
                                ok <- false
                    else
                        if st.CurKind() = TokKind.Comma then
                            st.Advance() |> ignore
                            expectParam <- true
                        elif st.CurKind() = TokKind.KwWhen then
                            while not (st.TryConsumeGreater()) && st.CurKind() <> TokKind.Eof do st.Advance() |> ignore
                            if st.CurKind() = TokKind.Eof then ok <- false
                            else closed <- true
                        else
                            ok <- false
                if not (ok && closed) then
                    st.Restore(save)
                    st.MarkError()
            // Function parameter patterns (may wrap across indented lines before `=` or `:`)
            if st.CurKind() <> TokKind.Equals && st.CurKind() <> TokKind.Colon &&
               (not (st.HasNewlineBefore()) || st.CurCol() > letCol) && canStartPatArg st then
                let tok = st.Nodes.[first].Token
                let mark = st.MarkScratch()
                st.PushScratch(first)
                while st.CurKind() <> TokKind.Equals && st.CurKind() <> TokKind.Colon &&
                      (not (st.HasNewlineBefore()) || st.CurCol() > letCol) && canStartPatArg st do
                    st.PushScratch(parseAtomicPat st)
                st.EmitNary(NodeKind.PatLongIdent, 2uy, 0, tok, mark)
            else
                first
        elif st.CurKind() = TokKind.Comma then
            let cTok = st.Pos
            let mark = st.MarkScratch()
            st.PushScratch(first)
            while st.CurKind() = TokKind.Comma do
                st.Advance() |> ignore
                st.PushScratch(parseTypedPat st)
            st.EmitNary(NodeKind.PatTuple, 0uy, 0, cTok, mark)
        else
            first
    let retType =
        if st.CurKind() = TokKind.Colon then
            st.Advance() |> ignore
            parseType st
        else -1
    struct (headPat, retType)

// ----------------------------------------------------------------------------
// Expressions (with proved 256-bit SIMD fast paths for flat chains!)
// ----------------------------------------------------------------------------

and private parseAtomicExpr (st: ParserState) (minCol: int) : int =
    let k = st.CurKind()
    let mutable node =
        match k with
        | TokKind.Ident ->
            let id = st.Advance()
            // Fast path: check if single identifier or dotted path `A.B.c`
            if st.CurKind() = TokKind.Dot && st.PeekKind(1) = TokKind.Ident then
                let mark = st.MarkScratch()
                st.PushScratch(id)
                while st.CurKind() = TokKind.Dot && st.PeekKind(1) = TokKind.Ident do
                    st.Advance() |> ignore
                    st.PushScratch(st.Advance())
                st.EmitNary(NodeKind.ExprLongIdent, 0uy, 0, id, mark)
            else
                st.EmitLeaf(NodeKind.ExprIdent, id)
        | TokKind.KwGlobal when st.PeekKind(1) = TokKind.Dot ->
            let tok = st.Pos
            let mark = parseLongIdentParts st
            st.EmitNary(NodeKind.ExprLongIdent, 0uy, 0, tok, mark)
        | TokKind.KwBase ->
            st.EmitLeaf(NodeKind.ExprIdent, st.Advance())
        | TokKind.Underscore ->
            let uTok = st.Advance()
            if st.CurKind() = TokKind.Dot && st.PeekKind(1) = TokKind.Ident then
                // Dot lambda shorthand `_.Prop`
                st.Advance() |> ignore
                let prop = st.Advance()
                st.Emit(NodeKind.ExprDotLambda, 0uy, 0, uTok, prop, -1)
            else
                st.EmitLeaf(NodeKind.ExprIdent, uTok)
        | TokKind.Int | TokKind.Float ->
            let t = st.Advance()
            // Unit of measure on numeric literal: `12.0<m>`, `0.0<m/s>`, `99< >`, `99<\n>`
            if st.CurKind() = TokKind.Less && st.IsAdjLeft() then
                let save = st.Save()
                let lt = st.Advance()
                if st.TryConsumeGreater() then
                    st.EmitBinary(NodeKind.ExprConstMeasure, t, lt, -1)
                else
                    let errBefore = st.HasError
                    let m = parseMeasureExpr st
                    if (not st.HasError || errBefore) && st.TryConsumeGreater() then
                        st.EmitBinary(NodeKind.ExprConstMeasure, t, lt, m)
                    else
                        st.Restore(save)
                        st.EmitLeaf(NodeKind.ExprConst, t)
            else
                st.EmitLeaf(NodeKind.ExprConst, t)
        | TokKind.Char | TokKind.String | TokKind.ByteArray | TokKind.KeywordString | TokKind.InterpFull ->
            st.EmitLeaf(NodeKind.ExprConst, st.Advance())
        | TokKind.KwTrue | TokKind.KwFalse ->
            st.EmitLeaf(NodeKind.ExprBool, st.Advance())
        | TokKind.KwNull ->
            st.EmitLeaf(NodeKind.ExprNull, st.Advance())
        | TokKind.InterpStart ->
            parseInterpolatedString st
        | TokKind.LParen ->
            parseParenExprOnly st
        | TokKind.KwBegin ->
            let openTok = st.Advance()
            let inner = parseExpr st -1
            if st.CurKind() = TokKind.KwEnd then st.Advance() |> ignore else st.RecordError(DiagCode.UnmatchedDelimiter, int TokKind.KwEnd)
            st.EmitUnary(NodeKind.ExprParen, openTok, inner)
        | TokKind.KwStruct when st.PeekKind(1) = TokKind.LParen || st.PeekKind(1) = TokKind.LBraceBar ->
            let sTok = st.Advance()
            if st.CurKind() = TokKind.LParen then
                let p = parseAtomicExpr st minCol
                st.Emit(NodeKind.ExprParen, 1uy, 0, sTok, p, -1)
            else
                parseAnonRecdExpr st true
        | TokKind.LBrack ->
            parseListOrArrayExpr st false
        | TokKind.LBrackBar ->
            parseListOrArrayExpr st true
        | TokKind.LBrace ->
            parseBraceExpr st
        | TokKind.LBraceBar ->
            parseAnonRecdExpr st false
        | TokKind.LQuoteTyped | TokKind.LQuoteRaw ->
            let qTok = st.Advance()
            let isRaw = k = TokKind.LQuoteRaw
            let inner = parseExpr st -1
            let closeKind = if isRaw then TokKind.RQuoteRaw else TokKind.RQuoteTyped
            if st.CurKind() = closeKind then st.Advance() |> ignore else st.MarkError()
            st.Emit(NodeKind.ExprQuote, (if isRaw then 1uy else 0uy), 0, qTok, inner, -1)
        | TokKind.OpPrefix | TokKind.Percent | TokKind.PercentPercent ->
            let op = st.Advance()
            let operand = parseAtomicExpr st minCol
            st.EmitUnary(NodeKind.ExprPrefix, op, operand)
        | TokKind.Amp | TokKind.AmpAmp ->
            let op = st.Advance()
            let operand = parseAtomicExpr st minCol
            st.Emit(NodeKind.ExprAddressOf, (if k = TokKind.AmpAmp then 1uy else 0uy), 0, op, operand, -1)
        | TokKind.Minus | TokKind.Plus ->
            let op = st.Advance()
            let operand = parseAtomicExpr st minCol
            st.EmitUnary(NodeKind.ExprPrefix, op, operand)
        | _ ->
            st.MarkError()
            st.EmitLeaf(NodeKind.ExprIdent, st.Advance())

    // Postfix loop: `.Field`, `.Method`, `.[idx]`, adjacent `[idx]`, adjacent `(args)`, adjacent `<TypeArgs>`, adjacent `{ compExpr }`
    parsePostfix st node minCol

and private parseParenExprOnly (st: ParserState) : int =
    let openTok = st.Advance()
    if st.CurKind() = TokKind.RParen then
        st.Advance() |> ignore
        st.EmitLeaf(NodeKind.ExprUnit, openTok)
    elif isOpPattern st then
        let opTok = st.Advance()
        st.Advance() |> ignore // ')'
        st.Emit(NodeKind.ExprIdent, 1uy, 0, opTok, -1, -1)
    else
        let inner = parseExpr st -1
        let innerTyped =
            if st.CurKind() = TokKind.Colon then
                let c = st.Advance()
                let ty = parseType st
                st.EmitBinary(NodeKind.ExprTyped, c, inner, ty)
            else inner
        if st.CurKind() = TokKind.RParen then st.Advance() |> ignore else st.RecordError(DiagCode.UnmatchedDelimiter, int TokKind.RParen)
        st.EmitUnary(NodeKind.ExprParen, openTok, innerTyped)

and private parsePostfix (st: ParserState) (initial: int) (minCol: int) : int =
    let mutable node = initial
    let mutable cont = true
    while cont do
        let k = st.CurKind()
        if k = TokKind.Dot then
            let dotTok = st.Advance()
            if st.CurKind() = TokKind.LBrack then
                // Indexed get: `x.[i]` or `x.[a..b]`
                let idx = parseIndexExpr st
                node <- st.EmitBinary(NodeKind.ExprIndexGet, dotTok, node, idx)
            elif st.CurKind() = TokKind.Ident || st.CurKind() = TokKind.KwEnd || st.CurKind() = TokKind.KwDefault then
                let prop = st.Advance()
                node <- st.EmitBinary(NodeKind.ExprDotGet, dotTok, node, prop)
            else
                st.MarkError(); cont <- false
        elif k = TokKind.LBrack && st.IsAdjLeft() && st.PeekKind(1) <> TokKind.RBrack then
            // Modern F#/Clef indexer without dot: `arr[i]` or `arr[a..b]` (never `x[]` empty list application!)
            let idx = parseIndexExpr st
            node <- st.EmitBinary(NodeKind.ExprIndexGet, st.Pos, node, idx)
        elif k = TokKind.LParen && st.IsAdjLeft() then
            // High-precedence adjacent call `f(x)` / `line.Substring(18).Trim()`:
            // Parse ONLY `(x)` so chained `.Trim()` attaches to `f(x)`, not `(x)`!
            let openTok = st.Pos
            let arg = parseParenExprOnly st
            node <- st.Emit(NodeKind.ExprApp, 1uy, 0, openTok, node, arg)
        elif k = TokKind.Less && st.IsAdjLeft() then
            // Speculative generic type application `foo<int, string>`
            let save = st.Save()
            let ltTok = st.Advance()
            let mark = st.MarkScratch()
            st.PushScratch(node)
            let mutable ok = true
            if not (st.TryConsumeGreater()) then
                let mutable more = true
                while more && ok && st.CurKind() <> TokKind.Eof do
                    let beforeErr = st.HasError
                    let ty = parseType st
                    if st.HasError && not beforeErr then ok <- false
                    else
                        st.PushScratch(ty)
                        if st.CurKind() = TokKind.Comma then st.Advance() |> ignore
                        elif st.TryConsumeGreater() then more <- false
                        else ok <- false
                if more then ok <- false
            if ok then
                node <- st.EmitNary(NodeKind.ExprTypeApp, 0uy, 0, ltTok, mark)
            else
                st.DiscardScratch(mark)
                st.Restore(save)
                cont <- false
        elif k = TokKind.LBrace && not (st.HasNewlineBefore()) &&
             not (isRecordBraceAt st 1) &&
             (nodeKind &st.Nodes.[node] = NodeKind.ExprIdent || nodeKind &st.Nodes.[node] = NodeKind.ExprLongIdent || nodeKind &st.Nodes.[node] = NodeKind.ExprApp || nodeKind &st.Nodes.[node] = NodeKind.ExprDotGet) then
            // Computation expression: `seq { ... }`, `async { ... }`, `task { ... }` (excluding record literals `f { X = 1 }`)
            let braceTok = st.Pos
            let body = parseCompExprBody st
            node <- st.EmitBinary(NodeKind.ExprCompExpr, braceTok, node, body)
        else
            cont <- false
    node

/// Look ahead past `{` (at offset `off`) to check if it begins a record literal `{ Field = ... }` or `{ r with Field = ... }`.
and private isRecordBraceAt (st: ParserState) (off: int) : bool =
    let mutable i = off
    if st.PeekKind(i) = TokKind.RBrace then true
    else
        while st.PeekKind(i) = TokKind.Ident && st.PeekKind(i + 1) = TokKind.Dot do i <- i + 2
        if st.PeekKind(i) = TokKind.Ident && st.PeekKind(i + 1) = TokKind.Equals then true
        elif st.PeekKind(i) = TokKind.Ident && st.PeekKind(i + 1) = TokKind.KwWith then true
        else false

and private parseIndexExpr (st: ParserState) : int =
    let openTok = st.Advance() // '['
    let parseSingleIndex () =
        if st.CurKind() = TokKind.DotDot then
            let dd = st.Advance()
            let hi = if st.CurKind() = TokKind.RBrack || st.CurKind() = TokKind.Comma then -1 else parseExpr st -1
            st.EmitBinary(NodeKind.ExprIndexRange, dd, -1, hi)
        else
            let lo =
                if st.CurKind() = TokKind.Caret then
                    let c = st.Advance()
                    st.EmitUnary(NodeKind.ExprIndexFromEnd, c, parseInfixExpr st -1 1)
                else
                    parseInfixExpr st -1 1
            if st.CurKind() = TokKind.DotDot then
                let dd = st.Advance()
                let hi =
                    if st.CurKind() = TokKind.RBrack || st.CurKind() = TokKind.Comma then -1
                    elif st.CurKind() = TokKind.Caret then
                        let c = st.Advance()
                        st.EmitUnary(NodeKind.ExprIndexFromEnd, c, parseInfixExpr st -1 1)
                    else parseInfixExpr st -1 1
                st.EmitBinary(NodeKind.ExprIndexRange, dd, lo, hi)
            else lo
    let first = parseSingleIndex ()
    let res =
        if st.CurKind() = TokKind.Comma then
            let mark = st.MarkScratch()
            st.PushScratch(first)
            while st.CurKind() = TokKind.Comma do
                st.Advance() |> ignore
                st.PushScratch(parseSingleIndex ())
            st.EmitNary(NodeKind.ExprTuple, 0uy, 0, openTok, mark)
        else first
    if st.CurKind() = TokKind.RBrack then st.Advance() |> ignore else st.MarkError()
    res

and private parseInterpolatedString (st: ParserState) : int =
    let startTok = st.Advance() // InterpStart
    let mark = st.MarkScratch()
    st.PushScratch(st.EmitLeaf(NodeKind.ExprConst, startTok))
    let mutable doneInterp = false
    while not doneInterp && st.CurKind() <> TokKind.Eof do
        let expr = parseExpr st -1
        // Optional `,alignment` or `:format` inside `{expr,align:fmt}`
        if st.CurKind() = TokKind.Comma then
            st.Advance() |> ignore
            parseInfixExpr st -1 1 |> ignore
        if st.CurKind() = TokKind.Colon then
            st.Advance() |> ignore
            while st.CurKind() <> TokKind.InterpPart && st.CurKind() <> TokKind.InterpEnd && st.CurKind() <> TokKind.Eof do
                st.Advance() |> ignore
        st.PushScratch(expr)
        if st.CurKind() = TokKind.InterpPart then
            st.PushScratch(st.EmitLeaf(NodeKind.ExprConst, st.Advance()))
        elif st.CurKind() = TokKind.InterpEnd then
            st.PushScratch(st.EmitLeaf(NodeKind.ExprConst, st.Advance()))
            doneInterp <- true
        else
            st.MarkError(); doneInterp <- true
    st.EmitNary(NodeKind.ExprInterpString, 0uy, 0, startTok, mark)

and private parseListOrArrayExpr (st: ParserState) (isArray: bool) : int =
    let openTok = st.Advance()
    let closeKind = if isArray then TokKind.BarRBrack else TokKind.RBrack
    if st.CurKind() = closeKind then
        st.Advance() |> ignore
        st.EmitNary((if isArray then NodeKind.ExprArray else NodeKind.ExprList), 0uy, 0, openTok, st.MarkScratch())
    else
        // Check comprehension `[ for ... ]`, `[ while ... ]`, `[ let ... ]`, `[ yield ... ]`
        let k = st.CurKind()
        if k = TokKind.KwFor || k = TokKind.KwWhile || k = TokKind.KwYield || k = TokKind.KwYieldBang || k = TokKind.KwLet || k = TokKind.KwIf then
            let inner = parseSeqExpr st -1 true
            if st.CurKind() = closeKind then st.Advance() |> ignore else st.MarkError()
            st.EmitUnary((if isArray then NodeKind.ExprArrayComp else NodeKind.ExprListComp), openTok, inner)
        else
            let elemCol = st.CurCol()
            let first = parseTupleExpr st elemCol
            if st.CurKind() = TokKind.DotDot then
                // Range `[a..b]` or `[a..step..b]`
                let dd1 = st.Advance()
                let second = parseTupleExpr st elemCol
                let rangeNode =
                    if st.CurKind() = TokKind.DotDot then
                        let dd2 = st.Advance()
                        let third = parseTupleExpr st elemCol
                        let mark = st.MarkScratch()
                        st.PushScratch(first); st.PushScratch(second); st.PushScratch(third)
                        st.EmitNary(NodeKind.ExprIndexRange, 1uy, 0, dd2, mark)
                    else
                        st.EmitBinary(NodeKind.ExprIndexRange, dd1, first, second)
                if st.CurKind() = closeKind then st.Advance() |> ignore else st.RecordError(DiagCode.UnmatchedDelimiter, int closeKind)
                st.EmitUnary((if isArray then NodeKind.ExprArrayComp else NodeKind.ExprListComp), openTok, rangeNode)
            elif st.CurKind() = TokKind.RArrow then
                // `[ expr -> ... ]` rare, fallback
                st.Advance() |> ignore
                let body = parseSeqExpr st -1 true
                if st.CurKind() = closeKind then st.Advance() |> ignore else st.RecordError(DiagCode.UnmatchedDelimiter, int closeKind)
                st.EmitBinary((if isArray then NodeKind.ExprArrayComp else NodeKind.ExprListComp), openTok, first, body)
            else
                let mark = st.MarkScratch()
                st.PushScratch(first)
                while st.CurKind() <> closeKind && st.CurKind() <> TokKind.Eof do
                    let before = st.Pos
                    if st.CurKind() = TokKind.Semicolon then st.Advance() |> ignore
                    if st.CurKind() <> closeKind && st.CurKind() <> TokKind.Eof then
                        st.PushScratch(parseTupleExpr st elemCol)
                    if st.Pos = before then st.MarkError(); st.Advance() |> ignore
                if st.CurKind() = closeKind then st.Advance() |> ignore else st.RecordError(DiagCode.UnmatchedDelimiter, int closeKind)
                st.EmitNary((if isArray then NodeKind.ExprArray else NodeKind.ExprList), 0uy, 0, openTok, mark)

and private parseAnonRecdExpr (st: ParserState) (isStruct: bool) : int =
    let openTok = st.Advance() // '{|'
    let mark = st.MarkScratch()
    // Optional copy-and-update `{| expr with A = 1 |}`
    let save = st.Save()
    let mutable hasCopy = false
    if st.CurKind() <> TokKind.BarRBrace then
        // Quick check: if not `Ident =`, try copy-expr followed by `with`
        if not (st.CurKind() = TokKind.Ident && st.PeekKind(1) = TokKind.Equals) then
            let copyExpr = parseInfixExpr st -1 1
            if st.CurKind() = TokKind.KwWith then
                st.Advance() |> ignore
                st.PushScratch(copyExpr)
                hasCopy <- true
            else
                st.Restore(save)
    while st.CurKind() <> TokKind.BarRBrace && st.CurKind() <> TokKind.Eof do
        let before = st.Pos
        let fTok = st.Pos
        if st.CurKind() <> TokKind.Ident && st.CurKind() <> TokKind.KwGlobal then
            st.MarkError()
        let idMark = parseLongIdentParts st
        let idNode = st.EmitNary(NodeKind.ExprLongIdent, 0uy, 0, fTok, idMark)
        if st.CurKind() = TokKind.Equals then st.Advance() |> ignore else st.MarkError()
        let v = parseTupleExpr st -1
        st.PushScratch(st.EmitBinary(NodeKind.ExprRecordField, fTok, idNode, v))
        if st.CurKind() = TokKind.Semicolon then st.Advance() |> ignore
        elif st.CurKind() <> TokKind.BarRBrace && not (st.HasNewlineBefore()) then st.MarkError()
        if st.Pos = before then st.MarkError(); st.Advance() |> ignore
    if st.CurKind() = TokKind.BarRBrace then st.Advance() |> ignore else st.MarkError()
    let flags = (if isStruct then 1uy else 0uy) ||| (if hasCopy then 2uy else 0uy)
    st.EmitNary(NodeKind.ExprAnonRecd, flags, 0, openTok, mark)

and private parseCompExprBody (st: ParserState) : int =
    let openTok = st.Advance() // '{'
    if st.CurKind() = TokKind.RBrace then
        st.Advance() |> ignore
        st.EmitLeaf(NodeKind.ExprCompExpr, openTok)
    else
        let bodyCol = st.CurCol()
        let body = parseSeqExpr st (if st.HasNewlineBefore() then bodyCol else -1) true
        if st.CurKind() = TokKind.RBrace then st.Advance() |> ignore else st.MarkError()
        body

and private parseBraceExpr (st: ParserState) : int =
    let openTok = st.Advance() // '{'
    if st.CurKind() = TokKind.RBrace then
        st.Advance() |> ignore
        st.EmitNary(NodeKind.ExprRecord, 0uy, 0, openTok, st.MarkScratch())
    elif st.CurKind() = TokKind.KwNew then
        // Object expression `{ new T(args) with member ... interface ... }`
        st.Advance() |> ignore
        let ty = parseType st
        let args = if st.CurKind() = TokKind.LParen then parseAtomicExpr st -1 else -1
        let mark = st.MarkScratch()
        st.PushScratch(ty); st.PushScratch(args)
        if st.CurKind() = TokKind.KwWith then st.Advance() |> ignore
        while st.CurKind() <> TokKind.RBrace && st.CurKind() <> TokKind.Eof do
            let before = st.Pos
            st.PushScratch(parseMemberDefn st -1)
            if st.Pos = before then st.MarkError(); st.Advance() |> ignore
        if st.CurKind() = TokKind.RBrace then st.Advance() |> ignore else st.MarkError()
        st.EmitNary(NodeKind.ExprObjExpr, 0uy, 0, openTok, mark)
    elif st.CurKind() = TokKind.KwFor || st.CurKind() = TokKind.KwWhile || st.CurKind() = TokKind.KwLet ||
         st.CurKind() = TokKind.KwLetBang || st.CurKind() = TokKind.KwUse || st.CurKind() = TokKind.KwUseBang ||
         st.CurKind() = TokKind.KwYield || st.CurKind() = TokKind.KwYieldBang || st.CurKind() = TokKind.KwReturn ||
         st.CurKind() = TokKind.KwReturnBang || st.CurKind() = TokKind.KwDo || st.CurKind() = TokKind.KwDoBang ||
         st.CurKind() = TokKind.KwIf || st.CurKind() = TokKind.KwMatch || st.CurKind() = TokKind.KwMatchBang ||
         st.CurKind() = TokKind.KwTry then
        // Anonymous seq/computation expression `{ for ... }` / `{ yield ... }`
        let body = parseSeqExpr st -1 true
        if st.CurKind() = TokKind.RBrace then st.Advance() |> ignore else st.MarkError()
        st.EmitUnary(NodeKind.ExprCompExpr, openTok, body)
    else
        // Record `{ A = 1; B = 2 }` OR copy-and-update `{ r with A = 1 }` OR fallback `{ seqExpr }`
        let save = st.Save()
        let isFieldAssign () =
            let mutable i = 0
            while st.PeekKind(i) = TokKind.Ident && st.PeekKind(i + 1) = TokKind.Dot do i <- i + 2
            st.PeekKind(i) = TokKind.Ident && st.PeekKind(i + 1) = TokKind.Equals
        let mark = st.MarkScratch()
        let mutable hasCopy = false
        let mutable isRecord = isFieldAssign ()
        if not isRecord then
            let expr = parseInfixExpr st -1 1
            if st.CurKind() = TokKind.KwWith then
                st.Advance() |> ignore
                st.PushScratch(expr)
                hasCopy <- true
                isRecord <- true
            else
                // Not a record; parse as brace computation expression!
                st.DiscardScratch(mark)
                st.Restore(save)
                let body = parseSeqExpr st -1 true
                if st.CurKind() = TokKind.RBrace then st.Advance() |> ignore else st.MarkError()
                isRecord <- false
                st.EmitUnary(NodeKind.ExprCompExpr, openTok, body) |> ignore
        if isRecord then
            let mutable fieldCount = 0
            while st.CurKind() <> TokKind.RBrace && st.CurKind() <> TokKind.Eof do
                let before = st.Pos
                let fTok = st.Pos
                if st.CurKind() <> TokKind.Ident && st.CurKind() <> TokKind.KwGlobal then
                    st.MarkError()
                let idMark = parseLongIdentParts st
                let idNode = st.EmitNary(NodeKind.ExprLongIdent, 0uy, 0, fTok, idMark)
                if st.CurKind() = TokKind.Equals then st.Advance() |> ignore else st.MarkError()
                let fieldCol = st.TokCol(fTok)
                let v =
                    if st.HasNewlineBefore() then parseSeqExpr st (st.CurCol()) true
                    else parseTupleExpr st fieldCol
                st.PushScratch(st.EmitBinary(NodeKind.ExprRecordField, fTok, idNode, v))
                fieldCount <- fieldCount + 1
                if st.CurKind() = TokKind.Semicolon then st.Advance() |> ignore
                elif st.CurKind() <> TokKind.RBrace && not (st.HasNewlineBefore()) then st.MarkError()
                if st.Pos = before then st.MarkError(); st.Advance() |> ignore
            if hasCopy && fieldCount = 0 then st.MarkError()
            if st.CurKind() = TokKind.RBrace then st.Advance() |> ignore else st.RecordError(DiagCode.UnmatchedDelimiter, int TokKind.RBrace)
            st.EmitNary(NodeKind.ExprRecord, (if hasCopy then 1uy else 0uy), 0, openTok, mark)
        else
            st.NodeCount - 1

/// Function application with **proved 256-bit SIMD fast path** for flat identifier chains!
and private parseAppExpr (st: ParserState) (minCol: int) : int =
    let k = st.CurKind()
    // Prefix keyword expressions that bind at application level: `assert`, `lazy`, `eager`, `new`, `upcast`, `downcast`, `fixed`
    if k = TokKind.KwAssert then
        let t = st.Advance()
        st.EmitUnary(NodeKind.ExprAssert, t, parseAppExpr st minCol)
    elif k = TokKind.KwLazy then
        let t = st.Advance()
        st.EmitUnary(NodeKind.ExprLazy, t, parseAppExpr st minCol)
    elif k = TokKind.KwEager then
        let t = st.Advance()
        st.EmitUnary(NodeKind.ExprEager, t, parseAppExpr st minCol)
    elif k = TokKind.KwUpcast then
        let t = st.Advance()
        st.EmitUnary(NodeKind.ExprInferredUpcast, t, parseAppExpr st minCol)
    elif k = TokKind.KwDowncast then
        let t = st.Advance()
        st.EmitUnary(NodeKind.ExprInferredDowncast, t, parseAppExpr st minCol)
    elif k = TokKind.KwFixed then
        let t = st.Advance()
        st.EmitUnary(NodeKind.ExprFixed, t, parseAppExpr st minCol)
    elif k = TokKind.KwNew then
        let t = st.Advance()
        let ty = parseTypeAtom st
        let arg = parseAtomicExpr st minCol
        st.EmitBinary(NodeKind.ExprNew, t, ty, arg)
    elif k = TokKind.Minus || k = TokKind.Plus then
        // Unary `-f x` applies to the whole application `-(f x)`
        let op = st.Advance()
        let inner = parseAppExpr st minCol
        st.EmitUnary(NodeKind.ExprPrefix, op, inner)
    else
        let mutable fn = parseAtomicExpr st minCol
        let mutable cont = true

        // FAST PATH: if `fn` is a single Ident/LongIdent and next tokens are simple bare Ident args
        // (not followed by `.`, `[`, `(`, `<`, `{`), collect and emit via proved 256-bit SIMD `EmitAppChainSimd`!
        // Note: on a new line, application arguments must be strictly indented (`col > minCol`)!
        if not (isSameOrDedent st minCol) && st.CurKind() = TokKind.Ident then
            let p1 = st.PeekKind(1)
            if p1 <> TokKind.Dot && not (p1 = TokKind.LParen && (st.Tokens.[st.Pos + 1].Flags &&& TokFlags.AdjLeft) <> 0uy) &&
               not (p1 = TokKind.LBrack && (st.Tokens.[st.Pos + 1].Flags &&& TokFlags.AdjLeft) <> 0uy) &&
               not (p1 = TokKind.Less && (st.Tokens.[st.Pos + 1].Flags &&& TokFlags.AdjLeft) <> 0uy) &&
               p1 <> TokKind.LBrace then
                let mark = st.MarkScratch()
                let mutable fast = true
                while fast && not (isSameOrDedent st minCol) && st.CurKind() = TokKind.Ident do
                    let nk = st.PeekKind(1)
                    let nextAdj = st.Pos + 1 < st.TokenCount && (st.Tokens.[st.Pos + 1].Flags &&& TokFlags.AdjLeft) <> 0uy
                    if nk = TokKind.Dot || nk = TokKind.LBrace ||
                       (nextAdj && (nk = TokKind.LParen || nk = TokKind.LBrack || nk = TokKind.Less)) then
                        fast <- false
                    else
                        st.PushScratch(st.Advance())
                if st.MarkScratch() > mark then
                    fn <- st.EmitAppChainSimd(fn, NodeKind.ExprIdent, st.Pos, mark)

        // General application loop (handles parens, literals, dotted args, adjacent `-x`, etc.)
        while cont && not (isSameOrDedent st minCol) && canStartAppArg st do
            // Check Clef CCS0597 tight-application rule: bare `Ident` followed immediately by `(` in arg position (`f x(y)`) is rejected!
            if st.CurKind() = TokKind.Ident && st.PeekKind(1) = TokKind.LParen &&
               (st.Tokens.[st.Pos + 1].Flags &&& TokFlags.AdjLeft) <> 0uy then
                st.RecordError(DiagCode.TightApplication, 0)
                cont <- false
            else
                let appTok = st.Pos
                let arg = parseAtomicExpr st minCol
                fn <- st.EmitBinary(NodeKind.ExprApp, appTok, fn, arg)
        fn

/// Pratt precedence-climbing infix parser across all 10 proved Clef operator tiers!
/// Uses `EmitInfixChainSimd` for flat same-tier left-associative identifier/const runs.
and private parseInfixExpr (st: ParserState) (minCol: int) (minPrec: int) : int =
    let mutable left = parseAppExpr st minCol
    let mutable cont = true
    while cont && not (isOffside st minCol) do
        let k = st.CurKind()
        let p = Precedence.prec k
        if p >= minPrec then
            // Handle type-cast operators (`:>`, `:?>`, `:?`) whose RHS is a TYPE, not an expression!
            if k = TokKind.ColonGreater || k = TokKind.ColonQMarkGreater || k = TokKind.ColonQMark then
                let op = st.Advance()
                let ty = parseType st
                let nk =
                    if k = TokKind.ColonGreater then NodeKind.ExprUpcast
                    elif k = TokKind.ColonQMarkGreater then NodeKind.ExprDowncast
                    else NodeKind.ExprTypeTest
                left <- st.EmitBinary(nk, op, left, ty)
            // Handle assignment `x <- v` (RHS can be any expression including `if`/`match`/`let`)
            elif k = TokKind.LArrow then
                let op = st.Advance()
                let rhs = parseTupleExpr st minCol
                let lk = nodeKind &st.Nodes.[left]
                let nk =
                    if lk = NodeKind.ExprIdent || lk = NodeKind.ExprLongIdent then NodeKind.ExprLongIdentSet
                    elif lk = NodeKind.ExprDotGet then NodeKind.ExprDotSet
                    elif lk = NodeKind.ExprIndexGet then NodeKind.ExprIndexSet
                    else NodeKind.ExprSet
                left <- st.EmitBinary(nk, op, left, rhs)
            else
                // FAST PATH: flat left-associative chain of same precedence `p` over simple leaf operands -> 256-bit SIMD!
                let isRight = Precedence.isRightAssoc p
                let mutable didFast = false
                if not isRight && p >= 7 && st.PeekKind(1) = TokKind.Ident &&
                   Precedence.prec (st.PeekKind(2)) = p then
                    let mark = st.MarkScratch()
                    let mutable fast = true
                    while fast && not (isOffside st minCol) && Precedence.prec (st.CurKind()) = p do
                        let k1 = st.PeekKind(1)
                        let k2 = st.PeekKind(2)
                        let stop = infixLeafStopTable.[int k2]
                        if k1 = TokKind.Ident &&
                           (stop = 0uy ||
                            (stop = 2uy && (st.Tokens.[st.Pos + 2].Flags &&& (TokFlags.AdjLeft ||| TokFlags.AdjRight)) <> TokFlags.AdjRight) ||
                            (stop = 3uy && (st.Tokens.[st.Pos + 2].Flags &&& TokFlags.AdjLeft) = 0uy)) &&
                           Precedence.prec k2 <= p then
                            st.PushScratch(st.Advance()) // opTok
                            st.PushScratch(st.Advance()) // argTok
                        else
                            fast <- false
                    if st.MarkScratch() > mark then
                        left <- st.EmitInfixChainSimd(left, NodeKind.ExprIdent, mark)
                        didFast <- true
                if not didFast then
                    let op = st.Advance()
                    let nextMinPrec = if isRight then p else p + 1
                    let right =
                        // In Clef, `|> fun x -> ...`, `|> match ...`, `&& if ...` allow keyword exprs on RHS of infix!
                        if isKeywordExprStart (st.CurKind()) then parseExpr st minCol
                        else parseInfixExpr st minCol nextMinPrec
                    left <- st.EmitBinary(NodeKind.ExprInfix, op, left, right)
        else
            cont <- false
    left

and private isKeywordExprStart (k: byte) : bool =
    k = TokKind.KwIf || k = TokKind.KwMatch || k = TokKind.KwMatchBang ||
    k = TokKind.KwFun || k = TokKind.KwFunction || k = TokKind.KwTry ||
    k = TokKind.KwLet || k = TokKind.KwLetBang || k = TokKind.KwUse || k = TokKind.KwUseBang ||
    k = TokKind.KwFor || k = TokKind.KwWhile || k = TokKind.KwWhileBang ||
    k = TokKind.KwDo || k = TokKind.KwDoBang || k = TokKind.KwYield || k = TokKind.KwYieldBang ||
    k = TokKind.KwReturn || k = TokKind.KwReturnBang

/// Parse non-sequential expression (tuples, control flow, lambdas, infix, application).
and private parseTupleExpr (st: ParserState) (minCol: int) : int =
    let k = st.CurKind()
    match k with
    | TokKind.KwIf -> parseIfExpr st minCol
    | TokKind.KwMatch | TokKind.KwMatchBang -> parseMatchExpr st minCol (k = TokKind.KwMatchBang)
    | TokKind.KwFun -> parseLambdaExpr st minCol
    | TokKind.KwFunction -> parseMatchLambdaExpr st minCol
    | TokKind.KwTry -> parseTryExpr st minCol
    | TokKind.KwFor -> parseForExpr st minCol
    | TokKind.KwWhile | TokKind.KwWhileBang -> parseWhileExpr st minCol (k = TokKind.KwWhileBang)
    | TokKind.KwDo | TokKind.KwDoBang ->
        let t = st.Advance()
        let doCol = st.TokCol(t)
        let body =
            if st.HasNewlineBefore() then parseSeqExpr st (st.CurCol()) true
            else parseTupleExpr st doCol
        st.EmitUnary((if k = TokKind.KwDoBang then NodeKind.ExprDoBang else NodeKind.ExprDo), t, body)
    | TokKind.KwYield | TokKind.KwReturn ->
        let t = st.Advance()
        let body = parseTupleExpr st minCol
        st.Emit(NodeKind.ExprYieldOrReturn, (if k = TokKind.KwYield then 1uy else 0uy), 0, t, body, -1)
    | TokKind.KwYieldBang | TokKind.KwReturnBang ->
        let t = st.Advance()
        let body = parseTupleExpr st minCol
        st.Emit(NodeKind.ExprYieldOrReturnFrom, (if k = TokKind.KwYieldBang then 1uy else 0uy), 0, t, body, -1)
    | TokKind.KwLet | TokKind.KwUse | TokKind.KwLetBang | TokKind.KwUseBang ->
        parseLetExpr st minCol
    | _ ->
        let first = parseRangeExpr st minCol
        if st.CurKind() = TokKind.Comma && not (isOffside st minCol) then
            let cTok = st.Pos
            let mark = st.MarkScratch()
            st.PushScratch(first)
            while st.CurKind() = TokKind.Comma && not (isOffside st minCol) do
                st.Advance() |> ignore
                st.PushScratch(parseRangeExpr st minCol)
            st.EmitNary(NodeKind.ExprTuple, 0uy, 0, cTok, mark)
        else
            first

/// Range expression: `a .. b` or `a .. step .. b` (binds looser than infix ops, tighter than comma).
and private parseRangeExpr (st: ParserState) (minCol: int) : int =
    let first = parseInfixExpr st minCol 1
    if st.CurKind() = TokKind.DotDot && not (isOffside st minCol) then
        let dd1 = st.Advance()
        let second = parseInfixExpr st minCol 1
        if st.CurKind() = TokKind.DotDot && not (isOffside st minCol) then
            let dd2 = st.Advance()
            let third = parseInfixExpr st minCol 1
            let mark = st.MarkScratch()
            st.PushScratch(first); st.PushScratch(second); st.PushScratch(third)
            st.EmitNary(NodeKind.ExprIndexRange, 1uy, 0, dd2, mark)
        else
            st.EmitBinary(NodeKind.ExprIndexRange, dd1, first, second)
    else
        first

and private parseIfExpr (st: ParserState) (minCol: int) : int =
    parseIfExprAligned st minCol (st.CurCol())

and private parseIfExprAligned (st: ParserState) (minCol: int) (alignCol: int) : int =
    let ifTok = st.Advance()
    let ifCol = min alignCol (st.TokCol(ifTok))
    let cond = parseExpr st -1
    if st.CurKind() = TokKind.KwThen then st.Advance() |> ignore else st.MarkError()
    let thenBranch =
        if st.CurKind() = TokKind.Eof || isExprTerminator (st.CurKind()) then
            st.RecordError(DiagCode.IncompleteConstruct, 0)
            st.EmitLeaf(NodeKind.ExprIdent, st.Pos)
        else
            let tCol = if st.HasNewlineBefore() then st.CurCol() else ifCol + 1
            parseSeqExpr st tCol true
    let elseBranch =
        if st.CurKind() = TokKind.KwElif && (not (st.HasNewlineBefore()) || st.CurCol() >= ifCol) then
            parseIfExprAligned st minCol ifCol
        elif st.CurKind() = TokKind.KwElse && (not (st.HasNewlineBefore()) || st.CurCol() >= ifCol) then
            let elseTok = st.Advance()
            let elseCol = min ifCol (st.TokCol(elseTok))
            if st.CurKind() = TokKind.KwIf && not (st.HasNewlineBefore()) then
                parseIfExprAligned st minCol elseCol
            else
                let eCol = if st.HasNewlineBefore() then st.CurCol() else elseCol + 1
                parseSeqExpr st eCol true
        else -1
    let mark = st.MarkScratch()
    st.PushScratch(cond); st.PushScratch(thenBranch)
    if elseBranch >= 0 then st.PushScratch(elseBranch)
    st.EmitNary(NodeKind.ExprIf, (if elseBranch >= 0 then 1uy else 0uy), 0, ifTok, mark)

and private parseMatchClauses (st: ParserState) (matchCol: int) : int =
    let mark = st.MarkScratch()
    let firstTok = st.Pos
    // Determine clause alignment column: first `|` or first pattern column
    let clauseCol =
        if st.CurKind() = TokKind.Bar then st.CurCol()
        else matchCol
    let mutable cont = true
    let mutable first = true
    while cont && st.CurKind() <> TokKind.Eof do
        if st.CurKind() = TokKind.Bar then
            if st.HasNewlineBefore() && st.CurCol() < matchCol then
                cont <- false
            else
                let barTok = st.Advance()
                let pat = parsePat st
                let guard =
                    if st.CurKind() = TokKind.KwWhen then
                        st.Advance() |> ignore
                        parseExpr st -1
                    else -1
                if st.CurKind() = TokKind.RArrow then st.Advance() |> ignore else st.MarkError()
                let bodyCol =
                    if st.HasNewlineBefore() then st.CurCol()
                    else clauseCol + 1
                let body = parseSeqExpr st bodyCol true
                let cMark = st.MarkScratch()
                st.PushScratch(pat); st.PushScratch(guard); st.PushScratch(body)
                st.PushScratch(st.EmitNary(NodeKind.ExprMatchClause, 0uy, 0, barTok, cMark))
                first <- false
        elif first && not (isExprTerminator (st.CurKind())) then
            // First clause without leading `|`
            let cTok = st.Pos
            let pat = parsePat st
            let guard =
                if st.CurKind() = TokKind.KwWhen then
                    st.Advance() |> ignore
                    parseExpr st -1
                else -1
            if st.CurKind() = TokKind.RArrow then st.Advance() |> ignore else st.MarkError()
            let bodyCol = if st.HasNewlineBefore() then st.CurCol() else clauseCol + 1
            let body = parseSeqExpr st bodyCol true
            let cMark = st.MarkScratch()
            st.PushScratch(pat); st.PushScratch(guard); st.PushScratch(body)
            st.PushScratch(st.EmitNary(NodeKind.ExprMatchClause, 0uy, 0, cTok, cMark))
            first <- false
        else
            cont <- false
    if first then st.MarkError()
    st.EmitNary(NodeKind.ExprMatchClause, 1uy, 0, firstTok, mark)

and private parseMatchExpr (st: ParserState) (minCol: int) (isBang: bool) : int =
    let mTok = st.Advance()
    let mCol = st.TokCol(mTok)
    let scrutinee = parseExpr st -1
    if st.CurKind() = TokKind.KwWith then st.Advance() |> ignore else st.MarkError()
    let clauses = parseMatchClauses st (if minCol >= 0 then min mCol minCol else mCol)
    st.EmitBinary((if isBang then NodeKind.ExprMatchBang else NodeKind.ExprMatch), mTok, scrutinee, clauses)

and private parseMatchLambdaExpr (st: ParserState) (minCol: int) : int =
    let fTok = st.Advance()
    let fCol = st.TokCol(fTok)
    let clauses = parseMatchClauses st (if minCol >= 0 then min fCol minCol else fCol)
    st.EmitUnary(NodeKind.ExprMatchLambda, fTok, clauses)

and private parseLambdaExpr (st: ParserState) (minCol: int) : int =
    let fTok = st.Advance()
    let fCol = st.TokCol(fTok)
    let mark = st.MarkScratch()
    while st.CurKind() <> TokKind.RArrow && st.CurKind() <> TokKind.Eof do
        st.PushScratch(parseAtomicPat st)
    if st.CurKind() = TokKind.RArrow then st.Advance() |> ignore else st.MarkError()
    let bodyCol =
        if st.HasNewlineBefore() then st.CurCol()
        elif minCol >= 0 then minCol + 1
        else -1
    let body = parseSeqExpr st bodyCol true
    st.PushScratch(body)
    st.EmitNary(NodeKind.ExprLambda, 0uy, 0, fTok, mark)

and private parseTryExpr (st: ParserState) (minCol: int) : int =
    let tTok = st.Advance()
    let tCol = st.TokCol(tTok)
    let bodyCol = if st.HasNewlineBefore() then st.CurCol() else tCol + 1
    let body = parseSeqExpr st bodyCol true
    if st.CurKind() = TokKind.KwWith then
        st.Advance() |> ignore
        let clauses = parseMatchClauses st (if minCol >= 0 then min tCol minCol else tCol)
        st.EmitBinary(NodeKind.ExprTryWith, tTok, body, clauses)
    elif st.CurKind() = TokKind.KwFinally then
        st.Advance() |> ignore
        let fCol = if st.HasNewlineBefore() then st.CurCol() else tCol + 1
        let fin = parseSeqExpr st fCol true
        st.EmitBinary(NodeKind.ExprTryFinally, tTok, body, fin)
    else
        st.MarkError()
        st.EmitUnary(NodeKind.ExprTryWith, tTok, body)

and private parseForExpr (st: ParserState) (minCol: int) : int =
    let fTok = st.Advance()
    let fCol = st.TokCol(fTok)
    // Distinguish `for i = a to/downto b do body` vs `for pat in src do/-> body`
    if st.CurKind() = TokKind.Ident && st.PeekKind(1) = TokKind.Equals then
        let id = st.Advance()
        st.Advance() |> ignore // '='
        let startE = parseExpr st -1
        let isDown =
            if st.CurKind() = TokKind.KwDownto then st.Advance() |> ignore; 1uy
            elif st.CurKind() = TokKind.KwTo then st.Advance() |> ignore; 0uy
            else st.MarkError(); 0uy
        let endE = parseExpr st -1
        if st.CurKind() = TokKind.KwDo || st.CurKind() = TokKind.RArrow then st.Advance() |> ignore else st.MarkError()
        let bodyCol = if st.HasNewlineBefore() then st.CurCol() else fCol + 1
        let body = parseSeqExpr st bodyCol true
        if st.CurKind() = TokKind.KwDone then st.Advance() |> ignore
        let mark = st.MarkScratch()
        st.PushScratch(id); st.PushScratch(startE); st.PushScratch(endE); st.PushScratch(body)
        st.EmitNary(NodeKind.ExprFor, isDown, 0, fTok, mark)
    else
        let pat = parsePat st
        if st.CurKind() = TokKind.KwIn then st.Advance() |> ignore else st.MarkError()
        let srcE = parseExpr st -1
        let isArrow =
            if st.CurKind() = TokKind.RArrow then st.Advance() |> ignore; 1uy
            elif st.CurKind() = TokKind.KwDo then st.Advance() |> ignore; 0uy
            else st.MarkError(); 0uy
        let bodyCol = if st.HasNewlineBefore() then st.CurCol() else fCol + 1
        let body = parseSeqExpr st bodyCol true
        if st.CurKind() = TokKind.KwDone then st.Advance() |> ignore
        let mark = st.MarkScratch()
        st.PushScratch(pat); st.PushScratch(srcE); st.PushScratch(body)
        st.EmitNary(NodeKind.ExprForEach, isArrow, 0, fTok, mark)

and private parseWhileExpr (st: ParserState) (minCol: int) (isBang: bool) : int =
    let wTok = st.Advance()
    let wCol = st.TokCol(wTok)
    let cond = parseExpr st -1
    if st.CurKind() = TokKind.KwDo then st.Advance() |> ignore else st.MarkError()
    let bodyCol = if st.HasNewlineBefore() then st.CurCol() else wCol + 1
    let body = parseSeqExpr st bodyCol true
    if st.CurKind() = TokKind.KwDone then st.Advance() |> ignore
    st.EmitBinary((if isBang then NodeKind.ExprWhileBang else NodeKind.ExprWhile), wTok, cond, body)

/// Parse a single `let`/`use`/`let!`/`use!` binding (used both at module level and inside expressions).
and private parseSingleBinding (st: ParserState) (letCol: int) (attrs: int) : int =
    let bTok = st.Pos
    let mutable flags = 0uy
    if st.CurKind() = TokKind.KwInline then st.Advance() |> ignore; flags <- flags ||| 1uy
    if st.CurKind() = TokKind.KwMutable then st.Advance() |> ignore; flags <- flags ||| 2uy
    let acc = parseAccess st
    if st.CurKind() = TokKind.KwMutable then st.Advance() |> ignore; flags <- flags ||| 2uy
    if st.CurKind() = TokKind.KwInline then st.Advance() |> ignore; flags <- flags ||| 1uy
    let struct (headPat, retType) = parseBindingHead st letCol
    let eqTok =
        if st.CurKind() = TokKind.Equals then st.Advance()
        else st.RecordError(DiagCode.UnexpectedToken, int TokKind.Equals); st.Pos
    // RHS offside: if RHS begins on a new line, its block column is `st.CurCol()`;
    // if on the same line as `=`, continuation lines must be strictly deeper than `letCol`!
    let rhs =
        if st.CurKind() = TokKind.Eof || (letCol >= 0 && st.HasNewlineBefore() && st.CurCol() <= letCol) then
            st.RecordError(DiagCode.IncompleteConstruct, 0)
            st.EmitLeaf(NodeKind.ExprIdent, st.Pos)
        else
            let rhsCol =
                if st.HasNewlineBefore() then st.CurCol()
                elif letCol >= 0 then letCol + 1
                else -1
            let mutable e = parseSeqExpr st rhsCol true
            if st.CurKind() = TokKind.Colon && (not (st.HasNewlineBefore()) || rhsCol < 0 || st.CurCol() >= rhsCol) then
                let cTok = st.Advance()
                let ty = parseType st
                e <- st.EmitBinary(NodeKind.ExprTyped, cTok, e, ty)
            e
    let mark = st.MarkScratch()
    st.PushScratch(headPat); st.PushScratch(rhs); st.PushScratch(retType); st.PushScratch(attrs)
    st.EmitNary(NodeKind.Binding, flags ||| (acc <<< 2), eqTok, bTok, mark)

and private parseLetExpr (st: ParserState) (minCol: int) : int =
    let lTok = st.Advance()
    let lk = st.Tokens.[lTok].Kind
    let letCol = st.TokCol(lTok)
    let isBang = lk = TokKind.KwLetBang || lk = TokKind.KwUseBang
    let isUse = lk = TokKind.KwUse || lk = TokKind.KwUseBang
    let isRec = if st.CurKind() = TokKind.KwRec then st.Advance() |> ignore; true else false
    let mark = st.MarkScratch()
    st.PushScratch(parseSingleBinding st letCol -1)
    while (st.CurKind() = TokKind.KwAnd || st.CurKind() = TokKind.KwAndBang) &&
          (not (st.HasNewlineBefore()) || st.CurCol() = letCol) do
        let andTok = st.Advance()
        let b = parseSingleBinding st letCol -1
        if st.Tokens.[andTok].Kind = TokKind.KwAndBang then
            st.PushScratch(st.EmitUnary(NodeKind.ExprAndBang, andTok, b))
        else
            st.PushScratch(b)
    // Optional `in` keyword OR body starting at `letCol` on next line (or after `;`)
    let body =
        if st.CurKind() = TokKind.KwIn then
            st.Advance() |> ignore
            parseSeqExpr st (if minCol >= 0 then minCol else letCol) true
        elif st.CurKind() = TokKind.Semicolon then
            st.Advance() |> ignore
            if isExprTerminator (st.CurKind()) then -1
            else parseSeqExpr st (if minCol >= 0 then minCol else letCol) true
        elif st.HasNewlineBefore() && st.CurCol() >= letCol && not (isExprTerminator (st.CurKind())) then
            parseSeqExpr st letCol true
        else
            -1
    st.PushScratch(body)
    let flags = (if isRec then 1uy else 0uy) ||| (if isUse then 2uy else 0uy)
    st.EmitNary((if isBang then NodeKind.ExprLetBang else NodeKind.ExprLetOrUse), flags, 0, lTok, mark)

/// Parse sequential expressions (`e1; e2` or offside newline-separated statements at `blockCol`).
/// Right-associative (`e1; (e2; e3)`) matching Clef's `%right SEMICOLON OBLOCKSEP`.
and private parseSeqExpr (st: ParserState) (blockCol: int) (allowSeq: bool) : int =
    let first = parseTupleExpr st blockCol
    if not allowSeq then first
    else
        let mark = st.MarkScratch()
        let mutable cont = true
        while cont && st.CurKind() <> TokKind.Eof do
            let before = st.Pos
            if st.CurKind() = TokKind.Semicolon then
                let semi = st.Advance()
                if isExprTerminator (st.CurKind()) || (blockCol >= 0 && st.HasNewlineBefore() && st.CurCol() < blockCol) then
                    cont <- false
                else
                    st.PushScratch(semi)
                    st.PushScratch(parseTupleExpr st blockCol)
            elif blockCol >= 0 && st.HasNewlineBefore() && st.CurCol() = blockCol &&
                 not (isExprTerminator (st.CurKind())) then
                let sepTok = st.Pos
                st.PushScratch(sepTok)
                st.PushScratch(parseTupleExpr st blockCol)
            elif blockCol < 0 && st.HasNewlineBefore() && not (isExprTerminator (st.CurKind())) then
                let sepTok = st.Pos
                st.PushScratch(sepTok)
                st.PushScratch(parseTupleExpr st blockCol)
            else
                cont <- false
            if cont && st.Pos = before then
                st.MarkError(); st.Advance() |> ignore; cont <- false
        let pairs = (st.MarkScratch() - mark) >>> 1
        if pairs = 0 then first
        else
            // Right-fold directly from scratch without allocation or stack depth: e0; (e1; (...; eN))
            let mutable acc = st.ScratchAt(mark + (pairs - 1) * 2 + 1)
            let mutable i = pairs - 1
            while i >= 1 do
                let sepTok = st.ScratchAt(mark + i * 2)
                let prevExpr = st.ScratchAt(mark + (i - 1) * 2 + 1)
                acc <- st.EmitBinary(NodeKind.ExprSeq, sepTok, prevExpr, acc)
                i <- i - 1
            let sep0 = st.ScratchAt(mark)
            st.DiscardScratch(mark)
            st.EmitBinary(NodeKind.ExprSeq, sep0, first, acc)

and private parseExpr (st: ParserState) (minCol: int) : int =
    parseSeqExpr st minCol true

// ----------------------------------------------------------------------------
// Type Definitions & Members
// ----------------------------------------------------------------------------

and private parseMemberDefn (st: ParserState) (minCol: int) : int =
    let attrs = parseAttributes st
    let mTok = st.Pos
    let k = st.CurKind()
    if k = TokKind.KwStatic || k = TokKind.KwMember || k = TokKind.KwOverride || k = TokKind.KwDefault then
        let isStatic = if k = TokKind.KwStatic then st.Advance() |> ignore; 1uy else 0uy
        if st.CurKind() = TokKind.KwMember || st.CurKind() = TokKind.KwOverride || st.CurKind() = TokKind.KwDefault then
            st.Advance() |> ignore
        if st.CurKind() = TokKind.KwVal then
            // Auto-property `member val X = expr [with get, set]`
            st.Advance() |> ignore
            let b = parseSingleBinding st (st.TokCol(mTok)) attrs
            if st.CurKind() = TokKind.KwWith then
                st.Advance() |> ignore
                while st.CurKind() = TokKind.Ident || st.CurKind() = TokKind.Comma do st.Advance() |> ignore
            st.Emit(NodeKind.MemberAutoProp, isStatic, 0, mTok, b, -1)
        else
            let b = parseSingleBinding st (st.TokCol(mTok)) attrs
            // Optional `with get () = ... and set v = ...`
            if st.CurKind() = TokKind.KwWith then
                st.Advance() |> ignore
                let mCol = st.TokCol(mTok)
                let g = parseSingleBinding st mCol -1
                let s = if st.CurKind() = TokKind.KwAnd then st.Advance() |> ignore; parseSingleBinding st mCol -1 else -1
                st.Emit(NodeKind.MemberGetSet, isStatic, b, mTok, g, s)
            else
                st.Emit(NodeKind.MemberDefn, isStatic, 0, mTok, b, -1)
    elif k = TokKind.KwAbstract then
        st.Advance() |> ignore
        if st.CurKind() = TokKind.KwMember then st.Advance() |> ignore
        let acc = parseAccess st
        let name = if st.CurKind() = TokKind.Ident then st.Advance() else st.Pos
        if st.CurKind() = TokKind.Colon then st.Advance() |> ignore
        let ty = parseType st
        if st.CurKind() = TokKind.KwWith then
            st.Advance() |> ignore
            while st.CurKind() = TokKind.Ident || st.CurKind() = TokKind.Comma do st.Advance() |> ignore
        st.Emit(NodeKind.MemberAbstract, acc, name, mTok, ty, attrs)
    elif k = TokKind.KwInherit then
        st.Advance() |> ignore
        let ty = parseType st
        let arg = if st.CurKind() = TokKind.LParen then parseAtomicExpr st -1 else -1
        st.EmitBinary(NodeKind.MemberInherit, mTok, ty, arg)
    elif k = TokKind.KwInterface then
        st.Advance() |> ignore
        let ty = parseType st
        let mark = st.MarkScratch()
        st.PushScratch(ty)
        if st.CurKind() = TokKind.KwWith then
            st.Advance() |> ignore
            let iCol = st.TokCol(mTok)
            while st.CurKind() <> TokKind.Eof && st.CurKind() <> TokKind.RBrace && st.CurKind() <> TokKind.KwEnd &&
                  (not (st.HasNewlineBefore()) || st.CurCol() > iCol) do
                st.PushScratch(parseMemberDefn st (iCol + 1))
        st.EmitNary(NodeKind.MemberInterface, 0uy, 0, mTok, mark)
    elif k = TokKind.KwVal then
        st.Advance() |> ignore
        let mutF = if st.CurKind() = TokKind.KwMutable then st.Advance() |> ignore; 1uy else 0uy
        let acc = parseAccess st
        let name = if st.CurKind() = TokKind.Ident then st.Advance() else st.Pos
        if st.CurKind() = TokKind.Colon then st.Advance() |> ignore
        let ty = parseType st
        st.Emit(NodeKind.MemberVal, mutF ||| (acc <<< 1), name, mTok, ty, attrs)
    elif k = TokKind.KwLet then
        st.Advance() |> ignore
        let isRec = if st.CurKind() = TokKind.KwRec then st.Advance() |> ignore; 1uy else 0uy
        let b = parseSingleBinding st (st.TokCol(mTok)) attrs
        st.Emit(NodeKind.MemberLet, isRec, 0, mTok, b, -1)
    elif k = TokKind.KwDo then
        st.Advance() |> ignore
        let e = parseSeqExpr st (st.TokCol(mTok) + 1) true
        st.EmitUnary(NodeKind.MemberLet, mTok, e)
    elif k = TokKind.KwNew then
        let b = parseSingleBinding st (st.TokCol(mTok)) attrs
        st.EmitUnary(NodeKind.MemberCtor, mTok, b)
    elif k = TokKind.KwOpen then
        st.Advance() |> ignore
        let idMark = parseLongIdentParts st
        if st.MarkScratch() = idMark then st.MarkError()
        st.EmitNary(NodeKind.MemberOpen, 0uy, 0, mTok, idMark)
    else
        st.MarkError()
        st.Advance() |> ignore
        st.EmitLeaf(NodeKind.MemberDefn, mTok)

and private parseTypeDefn (st: ParserState) (typeCol: int) (attrs: int) : int =
    let tTok = st.Pos
    let acc = parseAccess st
    // Optional prefix generic params: `type 'a Foo = ...` or `type ('a, 'b) Foo = ...`
    if st.CurKind() = TokKind.TypeVar then st.Advance() |> ignore
    elif st.CurKind() = TokKind.LParen then
        st.Advance() |> ignore
        while st.CurKind() <> TokKind.RParen && st.CurKind() <> TokKind.Eof do st.Advance() |> ignore
        if st.CurKind() = TokKind.RParen then st.Advance() |> ignore
    let nameMark = parseLongIdentParts st
    if st.MarkScratch() = nameMark then st.MarkError()
    let nameNode = st.EmitNary(NodeKind.ExprLongIdent, acc, 0, tTok, nameMark)
    // Optional generic type parameters `<'a, [<Measure>] 'u>`
    if st.CurKind() = TokKind.Less then
        st.Advance() |> ignore
        let mutable depth = 1
        while depth > 0 && st.CurKind() <> TokKind.Eof do
            if st.CurKind() = TokKind.LBrackLess then
                parseAttributes st |> ignore
                if st.CurKind() <> TokKind.TypeVar && st.CurKind() <> TokKind.Ident && st.CurKind() <> TokKind.Caret then
                    st.MarkError()
            elif st.CurKind() = TokKind.Less then depth <- depth + 1; st.Advance() |> ignore
            elif st.TryConsumeGreater() then depth <- depth - 1
            else st.Advance() |> ignore
    // Optional implicit constructor `(x: int, y: string)` + `as this`
    let ctorPat =
        if st.CurKind() = TokKind.LParen && not (st.HasNewlineBefore()) then
            let p = parseAtomicPat st
            if st.CurKind() = TokKind.KwAs then st.Advance() |> ignore; st.Advance() |> ignore
            p
        else -1
    let repr =
        if st.CurKind() = TokKind.Equals then
            st.Advance() |> ignore
            let reprAcc = parseAccess st
            ignore reprAcc
            let reprTok = st.Pos
            let rCol = if st.HasNewlineBefore() then st.CurCol() else typeCol + 1
            let rk = st.CurKind()
            if rk = TokKind.LBrace || (rk = TokKind.KwStruct && st.PeekKind(1) = TokKind.LBrace) then
                // Record type `{ [mutable] A: int; B: string }`
                let isStruct = if rk = TokKind.KwStruct then st.Advance() |> ignore; 1uy else 0uy
                st.Advance() |> ignore // '{'
                let fMark = st.MarkScratch()
                while st.CurKind() <> TokKind.RBrace && st.CurKind() <> TokKind.Eof do
                    let before = st.Pos
                    let fAttrs = parseAttributes st
                    let fTok = st.Pos
                    let isMut = if st.CurKind() = TokKind.KwMutable then st.Advance() |> ignore; 1uy else 0uy
                    let fName = if st.CurKind() = TokKind.Ident then st.Advance() else st.MarkError(); st.Pos
                    if st.CurKind() = TokKind.Colon then st.Advance() |> ignore else st.MarkError()
                    let fTy = parseType st
                    st.PushScratch(st.Emit(NodeKind.RecordField, isMut, fName, fTok, fTy, fAttrs))
                    if st.CurKind() = TokKind.Semicolon then st.Advance() |> ignore
                    elif st.CurKind() <> TokKind.RBrace && not (st.HasNewlineBefore()) then st.MarkError()
                    if st.Pos = before then st.MarkError(); st.Advance() |> ignore
                if st.CurKind() = TokKind.RBrace then st.Advance() |> ignore else st.MarkError()
                st.EmitNary(NodeKind.ReprRecord, isStruct, 0, reprTok, fMark)
            elif rk = TokKind.Bar || (rk = TokKind.Ident && (st.PeekKind(1) = TokKind.KwOf || st.PeekKind(1) = TokKind.Bar || (st.PeekKind(1) = TokKind.Equals && st.PeekKind(2) = TokKind.Int))) then
                // Discriminated union or Enum (mixing enum and union cases is a syntax error!)
                let cMark = st.MarkScratch()
                let mutable hasEnum = false
                let mutable hasUnion = false
                let mutable cont = true
                while cont && st.CurKind() <> TokKind.Eof do
                    if st.CurKind() = TokKind.Bar then
                        if st.HasNewlineBefore() && st.CurCol() < typeCol then cont <- false
                        else st.Advance() |> ignore
                    elif st.MarkScratch() > cMark then
                        cont <- false
                    if cont then
                        let cAttrs = parseAttributes st
                        let cTok = st.Pos
                        let cName = if st.CurKind() = TokKind.Ident then st.Advance() else st.MarkError(); st.Pos
                        if st.CurKind() = TokKind.KwOf then
                            hasUnion <- true
                            st.Advance() |> ignore
                            let payload = parseType st
                            st.PushScratch(st.Emit(NodeKind.UnionCase, 1uy, cName, cTok, payload, cAttrs))
                        elif st.CurKind() = TokKind.Equals then
                            hasEnum <- true
                            st.Advance() |> ignore
                            let v = parseAtomicExpr st -1
                            st.PushScratch(st.Emit(NodeKind.EnumCase, 0uy, cName, cTok, v, cAttrs))
                        else
                            hasUnion <- true
                            st.PushScratch(st.Emit(NodeKind.UnionCase, 0uy, cName, cTok, -1, cAttrs))
                if hasEnum && hasUnion then st.MarkError()
                st.EmitNary((if hasEnum then NodeKind.ReprEnum else NodeKind.ReprUnion), 0uy, 0, reprTok, cMark)
            elif rk = TokKind.KwClass || rk = TokKind.KwStruct ||
                 (rk = TokKind.KwInterface && ctorPat < 0 && st.PeekKind(1) <> TokKind.Ident && st.PeekKind(1) <> TokKind.KwGlobal) then
                let kindTok = st.Advance()
                let mMark = st.MarkScratch()
                while st.CurKind() <> TokKind.KwEnd && st.CurKind() <> TokKind.Eof do
                    st.PushScratch(parseMemberDefn st -1)
                if st.CurKind() = TokKind.KwEnd then st.Advance() |> ignore else st.MarkError()
                st.EmitNary(NodeKind.ReprObjectModel, 0uy, 0, kindTok, mMark)
            elif rk = TokKind.KwDelegate then
                let dTok = st.Advance()
                if st.CurKind() = TokKind.KwOf then st.Advance() |> ignore
                let ty = parseType st
                st.EmitUnary(NodeKind.ReprDelegate, dTok, ty)
            elif rk = TokKind.KwInherit || rk = TokKind.KwMember || rk = TokKind.KwStatic ||
                 rk = TokKind.KwAbstract || rk = TokKind.KwVal || rk = TokKind.KwLet || rk = TokKind.KwDo ||
                 rk = TokKind.KwInterface || rk = TokKind.KwOverride || rk = TokKind.KwDefault ||
                 rk = TokKind.LBrackLess then
                let mMark = st.MarkScratch()
                while st.CurKind() <> TokKind.Eof && (not (st.HasNewlineBefore()) || st.CurCol() >= rCol) &&
                      (st.CurKind() = TokKind.KwInherit || st.CurKind() = TokKind.KwMember || st.CurKind() = TokKind.KwStatic ||
                       st.CurKind() = TokKind.KwAbstract || st.CurKind() = TokKind.KwVal || st.CurKind() = TokKind.KwLet ||
                       st.CurKind() = TokKind.KwDo || st.CurKind() = TokKind.KwInterface || st.CurKind() = TokKind.KwOverride ||
                       st.CurKind() = TokKind.KwDefault || st.CurKind() = TokKind.LBrackLess) do
                    let before = st.Pos
                    st.PushScratch(parseMemberDefn st rCol)
                    if st.Pos = before then st.MarkError(); st.Advance() |> ignore
                st.EmitNary(NodeKind.ReprObjectModel, 1uy, 0, reprTok, mMark)
            else
                // Type abbreviation `type Foo = Bar * Baz`
                let ty = parseType st
                st.EmitUnary(NodeKind.ReprAbbrev, reprTok, ty)
        else
            // Empty / measure type: `[<Measure>] type m`
            st.EmitLeaf(NodeKind.ReprNone, tTok)
    // Optional trailing members (`with member ...` or indented members directly after record/union!)
    let membersNode =
        if st.CurKind() = TokKind.KwWith then
            let wTok = st.Advance()
            let mMark = st.MarkScratch()
            while st.CurKind() <> TokKind.Eof && (not (st.HasNewlineBefore()) || st.CurCol() > typeCol) &&
                  (st.CurKind() = TokKind.KwMember || st.CurKind() = TokKind.KwStatic || st.CurKind() = TokKind.KwOverride ||
                   st.CurKind() = TokKind.KwDefault || st.CurKind() = TokKind.KwInterface || st.CurKind() = TokKind.KwAbstract ||
                   st.CurKind() = TokKind.LBrackLess) do
                let before = st.Pos
                st.PushScratch(parseMemberDefn st (typeCol + 1))
                if st.Pos = before then st.MarkError(); st.Advance() |> ignore
            st.EmitNary(NodeKind.ReprObjectModel, 2uy, 0, wTok, mMark)
        elif st.HasNewlineBefore() && st.CurCol() > typeCol &&
             (st.CurKind() = TokKind.KwMember || st.CurKind() = TokKind.KwStatic || st.CurKind() = TokKind.KwOverride ||
              st.CurKind() = TokKind.KwDefault || st.CurKind() = TokKind.KwInterface || st.CurKind() = TokKind.KwAbstract ||
              st.CurKind() = TokKind.LBrackLess) then
            let wTok = st.Pos
            let mMark = st.MarkScratch()
            while st.CurKind() <> TokKind.Eof && (not (st.HasNewlineBefore()) || st.CurCol() > typeCol) &&
                  (st.CurKind() = TokKind.KwMember || st.CurKind() = TokKind.KwStatic || st.CurKind() = TokKind.KwOverride ||
                   st.CurKind() = TokKind.KwDefault || st.CurKind() = TokKind.KwInterface || st.CurKind() = TokKind.KwAbstract ||
                   st.CurKind() = TokKind.LBrackLess) do
                let before = st.Pos
                st.PushScratch(parseMemberDefn st (typeCol + 1))
                if st.Pos = before then st.MarkError(); st.Advance() |> ignore
            st.EmitNary(NodeKind.ReprObjectModel, 2uy, 0, wTok, mMark)
        else -1
    let mark = st.MarkScratch()
    st.PushScratch(nameNode); st.PushScratch(repr); st.PushScratch(ctorPat); st.PushScratch(membersNode); st.PushScratch(attrs)
    st.EmitNary(NodeKind.TypeDefn, 0uy, 0, tTok, mark)

// ----------------------------------------------------------------------------
// Module Declarations & Whole File Entry Points
// ----------------------------------------------------------------------------

and private parseModuleDecl (st: ParserState) (declCol: int) : int =
    let attrs = parseAttributes st
    let dTok = st.Pos
    let curCol = if attrs >= 0 then st.TokCol(st.Nodes.[attrs].Token) else st.CurCol()
    let k = st.CurKind()
    match k with
    | TokKind.HashDirective ->
        st.EmitLeaf(NodeKind.HashDirective, st.Advance())
    | TokKind.KwOpen ->
        let oTok = st.Advance()
        let isType = if st.CurKind() = TokKind.KwType then st.Advance() |> ignore; 1uy else 0uy
        let idMark =
            if st.HasNewlineBefore() && st.CurCol() <= curCol then
                st.MarkError()
                st.MarkScratch()
            else
                let m = parseLongIdentParts st
                if st.MarkScratch() = m then st.MarkError()
                m
        st.EmitNary(NodeKind.Open, isType, 0, oTok, idMark)
    | TokKind.KwLet ->
        let lTok = st.Advance()
        let isRec = if st.CurKind() = TokKind.KwRec then st.Advance() |> ignore; 1uy else 0uy
        let mark = st.MarkScratch()
        st.PushScratch(parseSingleBinding st curCol attrs)
        while st.CurKind() = TokKind.KwAnd && (not (st.HasNewlineBefore()) || st.CurCol() = curCol) do
            st.Advance() |> ignore
            let bAttrs = parseAttributes st
            st.PushScratch(parseSingleBinding st curCol bAttrs)
        st.EmitNary(NodeKind.LetDecl, isRec, 0, lTok, mark)
    | TokKind.KwType ->
        let tTok = st.Advance()
        let mark = st.MarkScratch()
        st.PushScratch(parseTypeDefn st curCol attrs)
        while st.CurKind() = TokKind.KwAnd && (not (st.HasNewlineBefore()) || st.CurCol() = curCol) do
            st.Advance() |> ignore
            let a2 = parseAttributes st
            st.PushScratch(parseTypeDefn st curCol a2)
        st.EmitNary(NodeKind.TypesDecl, 0uy, 0, tTok, mark)
    | TokKind.KwModule ->
        let mTok = st.Advance()
        let isRec = if st.CurKind() = TokKind.KwRec then st.Advance() |> ignore; 1uy else 0uy
        let acc = parseAccess st
        let nameTok = if st.CurKind() = TokKind.Ident then st.Advance() else st.MarkError(); st.Pos
        if st.CurKind() = TokKind.Equals || st.CurKind() = TokKind.Colon then
            let sep = st.Advance()
            if st.Tokens.[sep].Kind = TokKind.Colon && st.CurKind() = TokKind.KwSig then
                // Signature nested module: `module Nested = sig ... end` or `module Nested : sig ... end`
                st.Advance() |> ignore
                let mark = st.MarkScratch()
                st.PushScratch(attrs)
                while st.CurKind() <> TokKind.KwEnd && st.CurKind() <> TokKind.Eof do
                    let before = st.Pos
                    st.PushScratch(parseModuleDecl st (st.CurCol()))
                    if st.Pos = before then st.MarkError(); st.Advance() |> ignore
                if st.CurKind() = TokKind.KwEnd then st.Advance() |> ignore else st.MarkError()
                st.EmitNary(NodeKind.SigNestedModule, isRec ||| (acc <<< 1), nameTok, mTok, mark)
            elif st.CurKind() = TokKind.KwSig then
                st.Advance() |> ignore
                let mark = st.MarkScratch()
                st.PushScratch(attrs)
                while st.CurKind() <> TokKind.KwEnd && st.CurKind() <> TokKind.Eof do
                    let before = st.Pos
                    st.PushScratch(parseModuleDecl st (st.CurCol()))
                    if st.Pos = before then st.MarkError(); st.Advance() |> ignore
                if st.CurKind() = TokKind.KwEnd then st.Advance() |> ignore else st.MarkError()
                st.EmitNary(NodeKind.SigNestedModule, isRec ||| (acc <<< 1), nameTok, mTok, mark)
            // Distinguish `module Alias = A.B` (same line, dotted ident, no nested decl) vs `module Nested =\n    ...`
            elif not (st.HasNewlineBefore()) && (st.CurKind() = TokKind.Ident || st.CurKind() = TokKind.KwGlobal) &&
                 (st.PeekKind(1) = TokKind.Dot || st.PeekKind(1) = TokKind.Eof || (st.Pos + 1 < st.TokenCount && (st.Tokens.[st.Pos + 1].Flags &&& TokFlags.NewlineBefore) <> 0uy)) then
                let idMark = parseLongIdentParts st
                let target = st.EmitNary(NodeKind.ExprLongIdent, 0uy, 0, st.Pos, idMark)
                st.Emit(NodeKind.ModuleAbbrev, acc, nameTok, mTok, target, attrs)
            else
                let innerCol = if st.HasNewlineBefore() then st.CurCol() else curCol + 1
                let mark = st.MarkScratch()
                st.PushScratch(attrs)
                while st.CurKind() <> TokKind.Eof && (not (st.HasNewlineBefore()) || st.CurCol() >= innerCol) do
                    let before = st.Pos
                    st.PushScratch(parseModuleDecl st innerCol)
                    if st.Pos = before then st.MarkError(); st.Advance() |> ignore
                st.EmitNary(NodeKind.NestedModule, isRec ||| (acc <<< 1), nameTok, mTok, mark)
        else
            st.MarkError()
            let mark = st.MarkScratch()
            st.PushScratch(attrs)
            st.EmitNary(NodeKind.NestedModule, isRec ||| (acc <<< 1), nameTok, mTok, mark)
    | TokKind.KwExtern ->
        let eTok = st.Advance()
        let retTy = parseType st
        let acc = parseAccess st
        let name = if st.CurKind() = TokKind.Ident then st.Advance() else st.Pos
        let mark = st.MarkScratch()
        st.PushScratch(retTy); st.PushScratch(attrs)
        if st.CurKind() = TokKind.LParen then
            st.Advance() |> ignore
            while st.CurKind() <> TokKind.RParen && st.CurKind() <> TokKind.Eof do
                let before = st.Pos
                let _ = parseAttributes st
                st.PushScratch(parseType st)
                if st.CurKind() = TokKind.Ident then st.Advance() |> ignore
                if st.CurKind() = TokKind.Comma then st.Advance() |> ignore
                elif st.Pos = before then st.Advance() |> ignore
            if st.CurKind() = TokKind.RParen then st.Advance() |> ignore else st.MarkError()
        st.EmitNary(NodeKind.ValDecl, 128uy ||| acc, name, eTok, mark)
    | TokKind.KwException ->
        let eTok = st.Advance()
        let acc = parseAccess st
        let name = if st.CurKind() = TokKind.Ident then st.Advance() else st.MarkError(); st.Pos
        let payload =
            if st.CurKind() = TokKind.KwOf then st.Advance() |> ignore; parseType st
            elif st.CurKind() = TokKind.Equals then
                st.Advance() |> ignore
                let m = parseLongIdentParts st
                st.EmitNary(NodeKind.ExprLongIdent, 0uy, 0, st.Pos, m)
            else -1
        st.Emit(NodeKind.ExceptionDecl, acc, name, eTok, payload, attrs)
    | TokKind.KwVal ->
        // Signature `val [inline] [mutable] [access] name : Type`
        let vTok = st.Advance()
        let mutable fl = 0uy
        if st.CurKind() = TokKind.KwInline then st.Advance() |> ignore; fl <- fl ||| 1uy
        if st.CurKind() = TokKind.KwMutable then st.Advance() |> ignore; fl <- fl ||| 2uy
        let acc = parseAccess st
        let name =
            if st.CurKind() = TokKind.LParen && isOpPattern (let _ = st.Advance() in st) then
                let op = st.Advance()
                if st.CurKind() = TokKind.RParen then st.Advance() |> ignore
                op
            elif st.CurKind() = TokKind.Ident then st.Advance()
            else st.MarkError(); st.Pos
        if st.CurKind() = TokKind.Colon then st.Advance() |> ignore else st.MarkError()
        let ty = parseType st
        st.Emit(NodeKind.ValDecl, fl ||| (acc <<< 2), name, vTok, ty, attrs)
    | TokKind.KwDo ->
        let doTok = st.Advance()
        let bodyCol = if st.HasNewlineBefore() then st.CurCol() else curCol + 1
        let e = parseSeqExpr st bodyCol true
        st.EmitUnary(NodeKind.DoDecl, doTok, e)
    | TokKind.SemicolonSemi ->
        st.Advance() |> ignore
        st.EmitLeaf(NodeKind.HashDirective, dTok)
    | TokKind.Ident when st.TokEquals(st.Pos, "signature"B) &&
                         (let nk = st.PeekKind(1) in
                          nk = TokKind.KwBegin || nk = TokKind.KwVal || nk = TokKind.KwType ||
                          nk = TokKind.KwOpen || nk = TokKind.KwModule || nk = TokKind.KwEnd ||
                          nk = TokKind.Equals || (nk = TokKind.Ident && st.PeekKind(2) = TokKind.Equals)) ->
        // Inline module signature (`spec/namespace-and-module-signatures.md`):
        //   `signature [Name =] [begin] <sig-elements> [end]`
        let sTok = st.Advance()
        let mutable sigNameTok = -1
        if st.CurKind() = TokKind.Ident && st.PeekKind(1) = TokKind.Equals then
            sigNameTok <- st.Advance()
            st.Advance() |> ignore
        elif st.CurKind() = TokKind.Equals then
            st.Advance() |> ignore
        let hasBegin =
            if st.CurKind() = TokKind.KwBegin then st.Advance() |> ignore; true
            else false
        let sigCol = if st.HasNewlineBefore() then st.CurCol() else curCol + 1
        let mark = st.MarkScratch()
        st.PushScratch(attrs)
        while st.CurKind() <> TokKind.Eof && st.CurKind() <> TokKind.KwEnd &&
              (hasBegin || not (st.HasNewlineBefore()) || st.CurCol() >= sigCol) &&
              not (not hasBegin && st.CurKind() = TokKind.KwModule && st.HasNewlineBefore() && st.CurCol() <= curCol) do
            let before = st.Pos
            st.PushScratch(parseModuleDecl st sigCol)
            if st.Pos = before then st.MarkError(); st.Advance() |> ignore
        if st.CurKind() = TokKind.KwEnd then st.Advance() |> ignore
        st.EmitNary(NodeKind.SignatureDecl, (if hasBegin then 1uy else 0uy), sigNameTok, sTok, mark)
    | _ ->
        if attrs >= 0 && (st.CurKind() = TokKind.Eof || st.HasNewlineBefore()) then
            // Standalone assembly/module attribute `[<assembly: ...>]`
            st.EmitUnary(NodeKind.AttributesDecl, dTok, attrs)
        else
            // Standalone expression declaration (with optional `: Type` annotation, including on a continuation line)
            let mutable e = parseSeqExpr st declCol true
            if st.CurKind() = TokKind.Colon && (not (st.HasNewlineBefore()) || st.CurCol() >= declCol) then
                let cTok = st.Advance()
                let ty = parseType st
                e <- st.EmitBinary(NodeKind.ExprTyped, cTok, e, ty)
            st.EmitUnary(NodeKind.DoDecl, dTok, e)

let private parseTopLevelModuleOrNamespace (st: ParserState) : int =
    let attrs = parseAttributes st
    let tok = st.Pos
    let k = st.CurKind()
    if k = TokKind.KwNamespace then
        st.Advance() |> ignore
        let isRec = if st.CurKind() = TokKind.KwRec then st.Advance() |> ignore; 1uy else 0uy
        let isGlobal =
            if st.CurKind() = TokKind.KwGlobal then st.Advance() |> ignore; true else false
        let nameNode =
            if isGlobal then st.EmitLeaf(NodeKind.ExprIdent, tok)
            else
                let m = parseLongIdentParts st
                st.EmitNary(NodeKind.ExprLongIdent, 0uy, 0, tok, m)
        let declMark = st.MarkScratch()
        st.PushScratch(nameNode); st.PushScratch(attrs)
        while st.CurKind() <> TokKind.Eof && st.CurKind() <> TokKind.KwNamespace do
            let declCol = st.CurCol()
            let errBefore = st.DiagCount
            let posBefore = st.Pos
            st.PushScratch(parseModuleDecl st declCol)
            if st.DiagCount > errBefore && st.CurKind() <> TokKind.Eof && not (st.HasNewlineBefore() && st.CurCol() <= declCol) then
                st.SyncToNextDecl(declCol)
            elif st.Pos = posBefore then
                st.MarkError(); st.Advance() |> ignore
        st.EmitNary(NodeKind.Namespace, isRec ||| (if isGlobal then 2uy else 0uy), 0, tok, declMark)
    elif k = TokKind.KwModule && (
            // Top-level `module A.B.C` (no `=` on the header line) vs nested `module X = ...`
            let mutable i = 1
            if st.PeekKind(i) = TokKind.KwRec then i <- i + 1
            if isAccessMod (st.PeekKind(i)) then i <- i + 1
            while st.PeekKind(i) = TokKind.Ident && st.PeekKind(i + 1) = TokKind.Dot do i <- i + 2
            st.PeekKind(i) = TokKind.Ident && st.PeekKind(i + 1) <> TokKind.Equals) then
        st.Advance() |> ignore
        let isRec = if st.CurKind() = TokKind.KwRec then st.Advance() |> ignore; 1uy else 0uy
        let acc = parseAccess st
        let idMark = parseLongIdentParts st
        let nameNode = st.EmitNary(NodeKind.ExprLongIdent, acc, 0, tok, idMark)
        let declMark = st.MarkScratch()
        st.PushScratch(nameNode); st.PushScratch(attrs)
        while st.CurKind() <> TokKind.Eof && st.CurKind() <> TokKind.KwNamespace do
            let declCol = st.CurCol()
            let errBefore = st.DiagCount
            let posBefore = st.Pos
            st.PushScratch(parseModuleDecl st declCol)
            if st.DiagCount > errBefore && st.CurKind() <> TokKind.Eof && not (st.HasNewlineBefore() && st.CurCol() <= declCol) then
                st.SyncToNextDecl(declCol)
            elif st.Pos = posBefore then
                st.MarkError(); st.Advance() |> ignore
        st.EmitNary(NodeKind.Module, isRec, 0, tok, declMark)
    else
        // Anonymous module (starts directly with declarations/expressions)
        let declMark = st.MarkScratch()
        st.PushScratch(-1); st.PushScratch(attrs)
        while st.CurKind() <> TokKind.Eof && st.CurKind() <> TokKind.KwNamespace do
            let declCol = st.CurCol()
            let errBefore = st.DiagCount
            let posBefore = st.Pos
            st.PushScratch(parseModuleDecl st declCol)
            if st.DiagCount > errBefore && st.CurKind() <> TokKind.Eof && not (st.HasNewlineBefore() && st.CurCol() <= declCol) then
                st.SyncToNextDecl(declCol)
            elif st.Pos = posBefore then
                st.MarkError(); st.Advance() |> ignore
        st.EmitNary(NodeKind.Module, 2uy, 0, tok, declMark)

let private parseImplCore (st: ParserState) : ParseArena =
    let fileMark = st.MarkScratch()
    while st.CurKind() = TokKind.HashDirective do
        st.PushScratch(st.EmitLeaf(NodeKind.HashDirective, st.Advance()))
    if st.CurKind() = TokKind.Eof then
        let root = st.EmitNary(NodeKind.File, 0uy, 0, 0, fileMark)
        st.Build(root)
    else
        while st.CurKind() <> TokKind.Eof do
            let beforePos = st.Pos
            st.PushScratch(parseTopLevelModuleOrNamespace st)
            if st.Pos = beforePos then
                st.MarkError()
                st.Advance() |> ignore
        let root = st.EmitNary(NodeKind.File, 0uy, 0, 0, fileMark)
        st.Build(root)

let private parseSigCore (st: ParserState) : ParseArena =
    let fileMark = st.MarkScratch()
    while st.CurKind() <> TokKind.Eof do
        let beforePos = st.Pos
        st.PushScratch(parseTopLevelModuleOrNamespace st)
        if st.Pos = beforePos then
            st.MarkError()
            st.Advance() |> ignore
    let root = st.EmitNary(NodeKind.SigFile, 0uy, 0, 0, fileMark)
    st.Build(root)

/// Parse a complete Clef implementation file into fresh compact arrays.
let parseImplementationFile (src: byte[]) : ParseArena =
    let lex = Utf8Lexer.tokenize src
    let st = ParserState.CreateFresh(src, lex)
    parseImplCore st

/// Parse a complete Clef implementation file reusing `ws` buffers (0 bytes allocated after warmup!).
let parseImplementationFileWith (ws: ArenaWorkspace) (src: byte[]) : ParseArena =
    let st = ws.Prepare(src)
    parseImplCore st

/// Parse a complete Clef signature file (`.clefi` / `.fsi`) into fresh compact arrays.
let parseSignatureFile (src: byte[]) : ParseArena =
    let lex = Utf8Lexer.tokenize src
    let st = ParserState.CreateFresh(src, lex)
    parseSigCore st

/// Parse a complete Clef implementation file with conditional compilation defines (`#if`/`#elif`/`#else`/`#endif`).
let parseImplementationFileWithDefines (defines: string[]) (src: byte[]) : ParseArena =
    let lex = Utf8Lexer.tokenizeWithDefines defines src
    let st = ParserState.CreateFresh(src, lex)
    parseImplCore st

/// Parse a complete Clef signature file reusing `ws` buffers (0 bytes allocated after warmup!).
let parseSignatureFileWith (ws: ArenaWorkspace) (src: byte[]) : ParseArena =
    let st = ws.Prepare(src)
    parseSigCore st

/// Entry point 3 of 5 (`pars.fsy` `interaction`): parse a REPL/script interaction terminated by optional `;;`.
let parseInteraction (src: byte[]) : ParseArena =
    let lex = Utf8Lexer.tokenize src
    let st = ParserState.CreateFresh(src, lex)
    let mark = st.MarkScratch()
    while st.CurKind() <> TokKind.Eof do
        if st.CurKind() = TokKind.SemicolonSemi then
            st.Advance() |> ignore
        else
            let declCol = st.CurCol()
            let posBefore = st.Pos
            st.PushScratch(parseModuleDecl st declCol)
            if st.Pos = posBefore then
                st.MarkError(); st.Advance() |> ignore
    let modNode = st.EmitNary(NodeKind.Module, 2uy, 0, 0, mark)
    let fMark = st.MarkScratch()
    st.PushScratch(modNode)
    let root = st.EmitNary(NodeKind.File, 0uy, 0, 0, fMark)
    st.Build(root)

/// Entry point 4 of 5 (`pars.fsy` `typedSequentialExprEOF`): parse a single expression (with optional `: Type`) up to EOF.
let parseTypedSequentialExprEOF (src: byte[]) : ParseArena =
    let lex = Utf8Lexer.tokenize src
    let st = ParserState.CreateFresh(src, lex)
    let mutable expr = parseExpr st -1
    if st.CurKind() = TokKind.Colon then
        let cTok = st.Advance()
        let ty = parseType st
        expr <- st.EmitBinary(NodeKind.ExprTyped, cTok, expr, ty)
    if st.CurKind() <> TokKind.Eof then st.MarkError()
    st.Build(expr)

/// Entry point 5 of 5 (`pars.fsy` `typEOF`): parse a standalone Clef type expression up to EOF.
let parseTypEOF (src: byte[]) : ParseArena =
    let lex = Utf8Lexer.tokenize src
    let st = ParserState.CreateFresh(src, lex)
    let ty = parseType st
    if st.CurKind() <> TokKind.Eof then st.MarkError()
    st.Build(ty)

/// Parse a sequence of top-level module declarations from a line-aligned byte slice `[startByte .. endByte)`.
/// Returns the sub-arena (with dummy root = -1), the array of parsed declaration root NodeIds,
/// and the per-declaration `(tokStart, tokEnd, nodeStart, nodeEnd, extraStart, extraEnd, declCol)` metadata.
/// Used by both IncrementalArena splice repair and ParallelParser intra-file declaration-island parallelism.
[<Struct>]
type ParsedDeclSpan =
    val TokStart: int
    val TokEnd: int
    val NodeStart: int
    val NodeEnd: int
    val ExtraStart: int
    val ExtraEnd: int
    val RootNode: int
    val DeclCol: int
    new(tokStart, tokEnd, nodeStart, nodeEnd, extraStart, extraEnd, rootNode, declCol) =
        { TokStart = tokStart
          TokEnd = tokEnd
          NodeStart = nodeStart
          NodeEnd = nodeEnd
          ExtraStart = extraStart
          ExtraEnd = extraEnd
          RootNode = rootNode
          DeclCol = declCol }

let internal parseDeclSliceCore (src: byte[]) (startByte: int) (endByte: int) (ws: ArenaWorkspace option) : ParseArena * ParsedDeclSpan[] * bool =
    let lex =
        match ws with
        | Some _ -> Utf8Lexer.tokenizeSlice src startByte endByte
        | None -> Utf8Lexer.tokenizeSlice src startByte endByte
    let st =
        match ws with
        | Some w ->
            let s = ParserState.CreateFresh(src, lex)
            ignore w
            s
        | None -> ParserState.CreateFresh(src, lex)
    let spans = ResizeArray<ParsedDeclSpan>(4)
    let mutable hitBoundaryHazard = lex.HasError
    while st.CurKind() <> TokKind.Eof && not hitBoundaryHazard do
        let k = st.CurKind()
        if k = TokKind.KwNamespace || k = TokKind.HashDirective then
            hitBoundaryHazard <- true
        elif k = TokKind.KwModule && (
            let mutable i = 1
            if st.PeekKind(i) = TokKind.KwRec then i <- i + 1
            if isAccessMod (st.PeekKind(i)) then i <- i + 1
            while st.PeekKind(i) = TokKind.Ident && st.PeekKind(i + 1) = TokKind.Dot do i <- i + 2
            st.PeekKind(i) = TokKind.Ident && st.PeekKind(i + 1) <> TokKind.Equals) then
            hitBoundaryHazard <- true
        else
            let declCol = st.CurCol()
            let t0 = st.Pos
            let n0 = st.NodeCount
            let e0 = st.ExtraCount
            let errBefore = st.DiagCount
            let rootId = parseModuleDecl st declCol
            if st.DiagCount > errBefore && st.CurKind() <> TokKind.Eof && not (st.HasNewlineBefore() && st.CurCol() <= declCol) then
                st.SyncToNextDecl(declCol)
            elif st.Pos = t0 then
                st.MarkError(); st.Advance() |> ignore
            spans.Add(ParsedDeclSpan(t0, st.Pos, n0, st.NodeCount, e0, st.ExtraCount, rootId, declCol))
    // Also check if any HashDirective appeared inside the slice tokens
    if not hitBoundaryHazard then
        let mutable ti = 0
        while ti < lex.TokenCount - 1 && not hitBoundaryHazard do
            if lex.Tokens.[ti].Kind = TokKind.HashDirective then hitBoundaryHazard <- true
            ti <- ti + 1
    st.Build(-1), spans.ToArray(), hitBoundaryHazard

/// Parse a single-module implementation file while capturing exact per-declaration island boundaries.
let internal parseImplWithDeclSpans (src: byte[]) : ParseArena * ParsedDeclSpan[] * bool * int * int * byte * byte * int * int * int =
    let lex = Utf8Lexer.tokenize src
    let st = ParserState.CreateFresh(src, lex)
    let mutable hasHashDir = lex.HasError
    let mutable ti = 0
    while ti < lex.TokenCount - 1 && not hasHashDir do
        if lex.Tokens.[ti].Kind = TokKind.HashDirective then hasHashDir <- true
        ti <- ti + 1
    if hasHashDir then
        parseImplCore st, Array.empty, false, 0, 0, 0uy, 0uy, 0, -1, -1
    else
        let fileMark = st.MarkScratch()
        if st.CurKind() = TokKind.Eof then
            let root = st.EmitNary(NodeKind.File, 0uy, 0, 0, fileMark)
            st.Build(root), Array.empty, false, 0, 0, 0uy, 0uy, 0, -1, -1
        else
            let attrs = if st.CurKind() = TokKind.LBrackLess then parseAttributes st else -1
            let tok = st.Pos
            let k = st.CurKind()
            let mutable modKind = NodeKind.Module
            let mutable modFlags = 2uy
            let mutable nameNode = -1
            let mutable isSingleMod = true

            if k = TokKind.KwNamespace then
                st.Advance() |> ignore
                let isRec = if st.CurKind() = TokKind.KwRec then st.Advance() |> ignore; 1uy else 0uy
                let isGlobal = if st.CurKind() = TokKind.KwGlobal then st.Advance() |> ignore; true else false
                nameNode <-
                    if isGlobal then st.EmitLeaf(NodeKind.ExprIdent, tok)
                    else
                        let m = parseLongIdentParts st
                        st.EmitNary(NodeKind.ExprLongIdent, 0uy, 0, tok, m)
                modKind <- NodeKind.Namespace
                modFlags <- isRec ||| (if isGlobal then 2uy else 0uy)
            elif k = TokKind.KwModule && (
                    let mutable i = 1
                    if st.PeekKind(i) = TokKind.KwRec then i <- i + 1
                    if isAccessMod (st.PeekKind(i)) then i <- i + 1
                    while st.PeekKind(i) = TokKind.Ident && st.PeekKind(i + 1) = TokKind.Dot do i <- i + 2
                    st.PeekKind(i) = TokKind.Ident && st.PeekKind(i + 1) <> TokKind.Equals) then
                st.Advance() |> ignore
                let isRec = if st.CurKind() = TokKind.KwRec then st.Advance() |> ignore; 1uy else 0uy
                let acc = parseAccess st
                let idMark = parseLongIdentParts st
                nameNode <- st.EmitNary(NodeKind.ExprLongIdent, acc, 0, tok, idMark)
                modKind <- NodeKind.Module
                modFlags <- isRec

            let headerNodeEnd = st.NodeCount
            let headerExtraEnd = st.ExtraCount
            let declMark = st.MarkScratch()
            st.PushScratch(nameNode); st.PushScratch(attrs)
            let spans = ResizeArray<ParsedDeclSpan>(16)
            while st.CurKind() <> TokKind.Eof && st.CurKind() <> TokKind.KwNamespace do
                let declCol = st.CurCol()
                let t0 = st.Pos
                let n0 = st.NodeCount
                let e0 = st.ExtraCount
                let errBefore = st.DiagCount
                let rootId = parseModuleDecl st declCol
                st.PushScratch(rootId)
                if st.DiagCount > errBefore && st.CurKind() <> TokKind.Eof && not (st.HasNewlineBefore() && st.CurCol() <= declCol) then
                    st.SyncToNextDecl(declCol)
                elif st.Pos = t0 then
                    st.MarkError(); st.Advance() |> ignore
                spans.Add(ParsedDeclSpan(t0, st.Pos, n0, st.NodeCount, e0, st.ExtraCount, rootId, declCol))
            let modNode = st.EmitNary(modKind, modFlags, 0, tok, declMark)
            st.PushScratch(modNode)
            if st.CurKind() <> TokKind.Eof then
                isSingleMod <- false
                while st.CurKind() <> TokKind.Eof do
                    let beforePos = st.Pos
                    st.PushScratch(parseTopLevelModuleOrNamespace st)
                    if st.Pos = beforePos then st.MarkError(); st.Advance() |> ignore
            let root = st.EmitNary(NodeKind.File, 0uy, 0, 0, fileMark)
            let arena = st.Build(root)
            arena, spans.ToArray(), (isSingleMod && arena.Ok), headerNodeEnd, headerExtraEnd, modKind, modFlags, tok, nameNode, attrs
