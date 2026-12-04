module ClefArena.Utf8Lexer

open System
open System.Buffers
open System.Runtime.CompilerServices
open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds
open ClefArena.SimdStage1

// Lookup tables (256 bytes each, fits in L1 cache)
let private identContTable : byte[] =
    let t = Array.zeroCreate<byte> 256
    for c = int 'a' to int 'z' do t.[c] <- 1uy
    for c = int 'A' to int 'Z' do t.[c] <- 1uy
    for c = int '0' to int '9' do t.[c] <- 1uy
    t.[int '_'] <- 1uy
    t.[int '\''] <- 1uy
    // UTF-8 multibyte continuation/lead bytes (>= 0x80) treated as identifier chars
    for c = 128 to 255 do t.[c] <- 1uy
    t

let private opCharTable : byte[] =
    let t = Array.zeroCreate<byte> 256
    for ch in "!%&*+-./<=>?@^|~" do t.[int ch] <- 1uy
    t

let private identChars =
    SearchValues.Create(
        [| for c = int 'a' to int 'z' do yield byte c
           for c = int 'A' to int 'Z' do yield byte c
           for c = int '0' to int '9' do yield byte c
           yield byte '_'
           yield byte '\'' |].AsSpan())

let private stringScanChars = SearchValues.Create([| byte '"'; byte '\\'; byte '\n' |].AsSpan())
let private interpScanChars = SearchValues.Create([| byte '"'; byte '\\'; byte '{'; byte '}'; byte '\n' |].AsSpan())

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isIdentStart (b: byte) =
    (b >= 'a'B && b <= 'z'B) || (b >= 'A'B && b <= 'Z'B) || b = '_'B || b >= 128uy

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isIdentCont (b: byte) = identContTable.[int b] <> 0uy

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isDigit (b: byte) = b >= '0'B && b <= '9'B

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isHexDigit (b: byte) =
    (b >= '0'B && b <= '9'B) || (b >= 'a'B && b <= 'f'B) || (b >= 'A'B && b <= 'F'B)

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isOpChar (b: byte) = opCharTable.[int b] <> 0uy

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private eq3 (src: byte[]) (s: int) (b1: byte) (b2: byte) =
    src.[s + 1] = b1 && src.[s + 2] = b2

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private eq4 (src: byte[]) (s: int) (b1: byte) (b2: byte) (b3: byte) =
    src.[s + 1] = b1 && src.[s + 2] = b2 && src.[s + 3] = b3

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private eqBytes (src: byte[]) (s: int) (lit: byte[]) =
    ReadOnlySpan<byte>(src, s, lit.Length).SequenceEqual(ReadOnlySpan<byte>(lit))

/// Zero-allocation Clef keyword classifier over UTF-8 bytes.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private classifyWord (src: byte[]) (s: int) (len: int) : byte =
    let b0 = src.[s]
    match len with
    | 1 ->
        if b0 = '_'B then TokKind.Underscore else TokKind.Ident
    | 2 ->
        let b1 = src.[s + 1]
        match b0 with
        | 'a'B -> if b1 = 's'B then TokKind.KwAs else TokKind.Ident
        | 'd'B -> if b1 = 'o'B then TokKind.KwDo else TokKind.Ident
        | 'i'B ->
            if b1 = 'f'B then TokKind.KwIf
            elif b1 = 'n'B then TokKind.KwIn
            else TokKind.Ident
        | 'o'B ->
            if b1 = 'f'B then TokKind.KwOf
            elif b1 = 'r'B then TokKind.KwOr
            else TokKind.Ident
        | 't'B -> if b1 = 'o'B then TokKind.KwTo else TokKind.Ident
        | _ -> TokKind.Ident
    | 3 ->
        match b0 with
        | 'a'B ->
            if eq3 src s 'n'B 'd'B then TokKind.KwAnd
            elif eq3 src s 's'B 'r'B then TokKind.OpStarStar
            else TokKind.Ident
        | 'd'B -> if eq3 src s 'o'B '!'B then TokKind.KwDoBang else TokKind.Ident
        | 'e'B -> if eq3 src s 'n'B 'd'B then TokKind.KwEnd else TokKind.Ident
        | 'f'B ->
            if eq3 src s 'o'B 'r'B then TokKind.KwFor
            elif eq3 src s 'u'B 'n'B then TokKind.KwFun
            else TokKind.Ident
        | 'l'B ->
            if eq3 src s 'e'B 't'B then TokKind.KwLet
            elif eq3 src s 'o'B 'r'B then TokKind.OpStarDivMod
            elif eq3 src s 's'B 'l'B then TokKind.OpStarStar
            elif eq3 src s 's'B 'r'B then TokKind.OpStarStar
            else TokKind.Ident
        | 'm'B -> if eq3 src s 'o'B 'd'B then TokKind.OpStarDivMod else TokKind.Ident
        | 'n'B -> if eq3 src s 'e'B 'w'B then TokKind.KwNew else TokKind.Ident
        | 'r'B -> if eq3 src s 'e'B 'c'B then TokKind.KwRec else TokKind.Ident
        | 's'B -> if eq3 src s 'i'B 'g'B then TokKind.KwSig else TokKind.Ident
        | 't'B -> if eq3 src s 'r'B 'y'B then TokKind.KwTry else TokKind.Ident
        | 'u'B -> if eq3 src s 's'B 'e'B then TokKind.KwUse else TokKind.Ident
        | 'v'B -> if eq3 src s 'a'B 'l'B then TokKind.KwVal else TokKind.Ident
        | _ -> TokKind.Ident
    | 4 ->
        match b0 with
        | 'a'B -> if eq4 src s 'n'B 'd'B '!'B then TokKind.KwAndBang else TokKind.Ident
        | 'b'B -> if eq4 src s 'a'B 's'B 'e'B then TokKind.KwBase else TokKind.Ident
        | 'd'B -> if eq4 src s 'o'B 'n'B 'e'B then TokKind.KwDone else TokKind.Ident
        | 'e'B ->
            if eq4 src s 'l'B 's'B 'e'B then TokKind.KwElse
            elif eq4 src s 'l'B 'i'B 'f'B then TokKind.KwElif
            else TokKind.Ident
        | 'l'B ->
            if eq4 src s 'e'B 't'B '!'B then TokKind.KwLetBang
            elif eq4 src s 'a'B 'z'B 'y'B then TokKind.KwLazy
            elif eq4 src s 'a'B 'n'B 'd'B then TokKind.OpStarDivMod
            elif eq4 src s 'x'B 'o'B 'r'B then TokKind.OpStarDivMod
            else TokKind.Ident
        | 'n'B -> if eq4 src s 'u'B 'l'B 'l'B then TokKind.KwNull else TokKind.Ident
        | 'o'B -> if eq4 src s 'p'B 'e'B 'n'B then TokKind.KwOpen else TokKind.Ident
        | 't'B ->
            if eq4 src s 'h'B 'e'B 'n'B then TokKind.KwThen
            elif eq4 src s 'r'B 'u'B 'e'B then TokKind.KwTrue
            elif eq4 src s 'y'B 'p'B 'e'B then TokKind.KwType
            else TokKind.Ident
        | 'u'B -> if eq4 src s 's'B 'e'B '!'B then TokKind.KwUseBang else TokKind.Ident
        | 'v'B -> if eq4 src s 'o'B 'i'B 'd'B then TokKind.KwVoid else TokKind.Ident
        | 'w'B ->
            if eq4 src s 'i'B 't'B 'h'B then TokKind.KwWith
            elif eq4 src s 'h'B 'e'B 'n'B then TokKind.KwWhen
            else TokKind.Ident
        | _ -> TokKind.Ident
    | 5 ->
        match b0 with
        | 'b'B -> if eqBytes src s "begin"B then TokKind.KwBegin else TokKind.Ident
        | 'c'B ->
            if eqBytes src s "class"B then TokKind.KwClass
            elif eqBytes src s "const"B then TokKind.KwConst
            else TokKind.Ident
        | 'e'B -> if eqBytes src s "eager"B then TokKind.KwEager else TokKind.Ident
        | 'f'B ->
            if eqBytes src s "false"B then TokKind.KwFalse
            elif eqBytes src s "fixed"B then TokKind.KwFixed
            else TokKind.Ident
        | 'm'B -> if eqBytes src s "match"B then TokKind.KwMatch else TokKind.Ident
        | 'w'B -> if eqBytes src s "while"B then TokKind.KwWhile else TokKind.Ident
        | 'y'B -> if eqBytes src s "yield"B then TokKind.KwYield else TokKind.Ident
        | _ -> TokKind.Ident
    | 6 ->
        match b0 with
        | 'a'B -> if eqBytes src s "assert"B then TokKind.KwAssert else TokKind.Ident
        | 'd'B -> if eqBytes src s "downto"B then TokKind.KwDownto else TokKind.Ident
        | 'e'B -> if eqBytes src s "extern"B then TokKind.KwExtern else TokKind.Ident
        | 'g'B -> if eqBytes src s "global"B then TokKind.KwGlobal else TokKind.Ident
        | 'i'B -> if eqBytes src s "inline"B then TokKind.KwInline else TokKind.Ident
        | 'm'B ->
            if eqBytes src s "module"B then TokKind.KwModule
            elif eqBytes src s "member"B then TokKind.KwMember
            elif eqBytes src s "match!"B then TokKind.KwMatchBang
            else TokKind.Ident
        | 'p'B -> if eqBytes src s "public"B then TokKind.KwPublic else TokKind.Ident
        | 'r'B -> if eqBytes src s "return"B then TokKind.KwReturn else TokKind.Ident
        | 's'B ->
            if eqBytes src s "static"B then TokKind.KwStatic
            elif eqBytes src s "struct"B then TokKind.KwStruct
            else TokKind.Ident
        | 'u'B -> if eqBytes src s "upcast"B then TokKind.KwUpcast else TokKind.Ident
        | 'w'B -> if eqBytes src s "while!"B then TokKind.KwWhileBang else TokKind.Ident
        | 'y'B -> if eqBytes src s "yield!"B then TokKind.KwYieldBang else TokKind.Ident
        | _ -> TokKind.Ident
    | 7 ->
        match b0 with
        | 'd'B -> if eqBytes src s "default"B then TokKind.KwDefault else TokKind.Ident
        | 'f'B -> if eqBytes src s "finally"B then TokKind.KwFinally else TokKind.Ident
        | 'i'B -> if eqBytes src s "inherit"B then TokKind.KwInherit else TokKind.Ident
        | 'm'B -> if eqBytes src s "mutable"B then TokKind.KwMutable else TokKind.Ident
        | 'p'B -> if eqBytes src s "private"B then TokKind.KwPrivate else TokKind.Ident
        | 'r'B -> if eqBytes src s "return!"B then TokKind.KwReturnBang else TokKind.Ident
        | _ -> TokKind.Ident
    | 8 ->
        match b0 with
        | 'a'B -> if eqBytes src s "abstract"B then TokKind.KwAbstract else TokKind.Ident
        | 'd'B ->
            if eqBytes src s "delegate"B then TokKind.KwDelegate
            elif eqBytes src s "downcast"B then TokKind.KwDowncast
            else TokKind.Ident
        | 'f'B -> if eqBytes src s "function"B then TokKind.KwFunction else TokKind.Ident
        | 'i'B -> if eqBytes src s "internal"B then TokKind.KwInternal else TokKind.Ident
        | 'o'B -> if eqBytes src s "override"B then TokKind.KwOverride else TokKind.Ident
        | '_'B -> if eqBytes src s "__LINE__"B then TokKind.KeywordString else TokKind.Ident
        | _ -> TokKind.Ident
    | 9 ->
        match b0 with
        | 'e'B -> if eqBytes src s "exception"B then TokKind.KwException else TokKind.Ident
        | 'i'B -> if eqBytes src s "interface"B then TokKind.KwInterface else TokKind.Ident
        | 'n'B -> if eqBytes src s "namespace"B then TokKind.KwNamespace else TokKind.Ident
        | _ -> TokKind.Ident
    | 10 ->
        if b0 = 'c'B && eqBytes src s "constraint"B then TokKind.KwConstraint else TokKind.Ident
    | 15 ->
        if b0 = '_'B && eqBytes src s "__SOURCE_FILE__"B then TokKind.KeywordString else TokKind.Ident
    | 20 ->
        if b0 = '_'B && eqBytes src s "__SOURCE_DIRECTORY__"B then TokKind.KeywordString else TokKind.Ident
    | _ -> TokKind.Ident

/// Classify multi-character symbolic operator by Clef's exact leading-char rule (after optional leading dots).
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private classifyOp (src: byte[]) (s: int) (len: int) : byte =
    // Exact fixed multi-char operators first
    if len = 1 then
        match src.[s] with
        | '+'B -> TokKind.Plus
        | '-'B -> TokKind.Minus
        | '*'B -> TokKind.Star
        | '='B -> TokKind.Equals
        | '<'B -> TokKind.Less
        | '>'B -> TokKind.Greater
        | '|'B -> TokKind.Bar
        | '&'B -> TokKind.Amp
        | '$'B -> TokKind.Dollar
        | '%'B -> TokKind.Percent
        | '^'B -> TokKind.Caret
        | '?'B -> TokKind.QMark
        | '.'B -> TokKind.Dot
        | '!'B | '~'B -> TokKind.OpPrefix
        | '/'B -> TokKind.OpStarDivMod
        | '@'B -> TokKind.OpAtHat
        | _ -> TokKind.OpCompare
    elif len = 2 then
        let a, b = src.[s], src.[s + 1]
        if a = '-'B && b = '>'B then TokKind.RArrow
        elif a = '<'B && b = '-'B then TokKind.LArrow
        elif a = '|'B && b = '|'B then TokKind.BarBar
        elif a = '&'B && b = '&'B then TokKind.AmpAmp
        elif a = '?'B && b = '?'B then TokKind.QMarkQMark
        elif a = '.'B && b = '.'B then TokKind.DotDot
        elif a = '%'B && b = '%'B then TokKind.PercentPercent
        elif a = '*'B && b = '*'B then TokKind.OpStarStar
        elif a = '!'B && b = '='B then TokKind.OpCompare
        elif a = '<'B && b = '@'B then TokKind.LQuoteTyped
        elif a = '@'B && b = '>'B then TokKind.RQuoteTyped
        else
            let mutable j = s
            while j < s + len && src.[j] = '.'B do j <- j + 1
            if j >= s + len then TokKind.OpCompare
            else
                match src.[j] with
                | '!'B | '~'B -> if j + 1 < s + len && src.[j] = '!'B && src.[j+1] = '='B then TokKind.OpCompare else TokKind.OpPrefix
                | '*'B -> if j + 1 < s + len && src.[j + 1] = '*'B then TokKind.OpStarStar else TokKind.OpStarDivMod
                | '/'B | '%'B -> TokKind.OpStarDivMod
                | '+'B | '-'B -> TokKind.OpPlusMinus
                | '@'B | '^'B -> TokKind.OpAtHat
                | '|'B -> TokKind.OpBar
                | '&'B -> TokKind.OpAmp
                | _ -> TokKind.OpCompare
    else
        if len = 3 && src.[s] = '?'B && src.[s + 1] = '<'B && src.[s + 2] = '-'B then TokKind.OpDynamic
        elif len = 3 && src.[s] = '<'B && src.[s + 1] = '@'B && src.[s + 2] = '@'B then TokKind.LQuoteRaw
        elif len = 3 && src.[s] = '@'B && src.[s + 1] = '@'B && src.[s + 2] = '>'B then TokKind.RQuoteRaw
        else
            let mutable j = s
            while j < s + len && src.[j] = '.'B do j <- j + 1
            if j >= s + len then TokKind.OpCompare
            else
                match src.[j] with
                | '!'B | '~'B ->
                    if src.[j] = '!'B && j + 1 < s + len && src.[j + 1] = '='B then TokKind.OpCompare
                    else TokKind.OpPrefix
                | '*'B ->
                    if j + 1 < s + len && src.[j + 1] = '*'B then TokKind.OpStarStar
                    else TokKind.OpStarDivMod
                | '/'B | '%'B -> TokKind.OpStarDivMod
                | '+'B | '-'B -> TokKind.OpPlusMinus
                | '@'B | '^'B -> TokKind.OpAtHat
                | '|'B -> TokKind.OpBar
                | '&'B -> TokKind.OpAmp
                | _ -> TokKind.OpCompare

[<Struct>]
type private InterpFrame =
    val mutable BraceDepth: int
    val IsTriple: bool
    val IsVerbatim: bool
    val DollarCount: int
    new(isTriple, isVerbatim, dollarCount) =
        { BraceDepth = 0; IsTriple = isTriple; IsVerbatim = isVerbatim; DollarCount = dollarCount }

[<Struct>]
type LexResult =
    val Tokens: Tok[]
    val TokenCount: int
    val LineStarts: int[]
    val LineCount: int
    val HasError: bool
    val ErrorCode: int
    val ErrorTok: int
    new(tokens, tokenCount, lineStarts, lineCount, hasError, errorCode, errorTok) =
        { Tokens = tokens; TokenCount = tokenCount; LineStarts = lineStarts; LineCount = lineCount
          HasError = hasError; ErrorCode = errorCode; ErrorTok = errorTok }

/// Evaluate a Clef preprocessor boolean expression (`pppars.fsy`: IDENT, !, &&, ||, ( ... )) over UTF-8 bytes.
let private evalPpExpr (src: byte[]) (startOff: int) (stopOff: int) (defines: byte[][]) : bool =
    let mutable p = startOff
    let inline skipWs () =
        while p < stopOff && (src.[p] = ' 'B || src.[p] = '\t'B || src.[p] = '\r'B) do p <- p + 1
    let inline atComment () = p + 1 < stopOff && src.[p] = '/'B && src.[p + 1] = '/'B
    let rec parseOr () =
        let mutable v = parseAnd ()
        skipWs ()
        while p + 1 < stopOff && not (atComment ()) && src.[p] = '|'B && src.[p + 1] = '|'B do
            p <- p + 2
            let r = parseAnd ()
            v <- v || r
            skipWs ()
        v
    and parseAnd () =
        let mutable v = parseNot ()
        skipWs ()
        while p + 1 < stopOff && not (atComment ()) && src.[p] = '&'B && src.[p + 1] = '&'B do
            p <- p + 2
            let r = parseNot ()
            v <- v && r
            skipWs ()
        v
    and parseNot () =
        skipWs ()
        if p < stopOff && not (atComment ()) && src.[p] = '!'B then
            p <- p + 1
            not (parseNot ())
        elif p < stopOff && not (atComment ()) && src.[p] = '('B then
            p <- p + 1
            let v = parseOr ()
            skipWs ()
            if p < stopOff && src.[p] = ')'B then p <- p + 1
            v
        elif p < stopOff && not (atComment ()) && isIdentStart src.[p] then
            let s = p
            p <- p + 1
            while p < stopOff && isIdentCont src.[p] do p <- p + 1
            let span = ReadOnlySpan<byte>(src, s, p - s)
            let mutable found = false
            let mutable i = 0
            while i < defines.Length && not found do
                if span.SequenceEqual(ReadOnlySpan<byte>(defines.[i])) then found <- true
                i <- i + 1
            found
        else
            false
    parseOr ()

/// Core UTF-8 lexer over `[startByte .. endByte)` with optional `#if`/`#elif`/`#else`/`#endif` conditional compilation.
/// All emitted Tok.Start and LineStarts[] values are in global `src` byte coordinates!
let tokenizeSliceRangeWithDefines (defines: byte[][]) (src: byte[]) (startByte: int) (endByte: int) (initTokens: Tok[]) (initLines: int[]) : LexResult =
    let len = endByte
    let mutable tokens = initTokens
    let mutable tokCount = 0
    let mutable lineStarts = initLines
    lineStarts.[0] <- startByte
    let mutable lineCount = 1
    let mutable hasError = false
    let mutable errCode = 0
    let mutable errTok = -1
    // Zero-allocation 64-level preprocessor branch stack (bit d = active/taken at nesting depth d)
    let mutable ppDepth = 0
    let mutable ppTakenMask = 0UL

    let inline setLexError (code: int) =
        if not hasError then
            hasError <- true
            errCode <- code
            errTok <- tokCount

    // Interpolation nesting stack (allocated lazily only if interpolated strings appear)
    let mutable interpStack : InterpFrame[] = Unchecked.defaultof<_>
    let mutable interpDepth = 0

    let mutable pos = startByte
    // Skip UTF-8 BOM if present at start of file
    if startByte = 0 && len >= 3 && src.[0] = 0xEFuy && src.[1] = 0xBBuy && src.[2] = 0xBFuy then
        pos <- 3
        lineStarts.[0] <- 3

    let mutable seenNewline = true
    let mutable prevEnd = -1

    let growTokens () =
        let next = GC.AllocateUninitializedArray<Tok>(tokens.Length * 2)
        Array.Copy(tokens, 0, next, 0, tokCount)
        tokens <- next

    let growLines () =
        let next = GC.AllocateUninitializedArray<int>(lineStarts.Length * 2)
        Array.Copy(lineStarts, 0, next, 0, lineCount)
        lineStarts <- next

    let inline addLine (offset: int) =
        if lineCount >= lineStarts.Length then growLines ()
        lineStarts.[lineCount] <- offset
        lineCount <- lineCount + 1

    let inline emit (kind: byte) (start: int) (tokLen: int) (extraFlags: byte) =
        if tokCount >= tokens.Length then growTokens ()
        let mutable flags = extraFlags
        if seenNewline then flags <- flags ||| TokFlags.NewlineBefore
        if start = prevEnd && tokCount > 0 then
            flags <- flags ||| TokFlags.AdjLeft
            // Mark previous token as AdjRight
            let prev = tokens.[tokCount - 1]
            tokens.[tokCount - 1] <- Tok(prev.Start, prev.Pack ||| (uint32 TokFlags.AdjRight <<< 8))
        tokens.[tokCount] <- Tok(start, packTok kind flags tokLen)
        tokCount <- tokCount + 1
        seenNewline <- false
        prevEnd <- start + tokLen

    // Scan string body for interpolated string (either after $" / $""" or after closing '}' of hole)
    let scanInterpBody (tokenStart: int) (isStart: bool) (isTriple: bool) (isVerbatim: bool) (dollars: int) =
        let mutable doneScan = false
        let mutable openedHole = false
        let mutable flags = TokFlags.None
        while pos < len && not doneScan do
            let b = src.[pos]
            if b = '\n'B then
                pos <- pos + 1
                addLine pos
            elif b = '\\'B && not isTriple && not isVerbatim then
                flags <- flags ||| TokFlags.HasEscape
                pos <- pos + 1
                if pos < len then
                    if src.[pos] = '\n'B then pos <- pos + 1; addLine pos
                    elif src.[pos] = '\r'B && pos + 1 < len && src.[pos + 1] = '\n'B then pos <- pos + 2; addLine pos
                    else pos <- pos + 1
            elif b = '"'B then
                if isTriple then
                    if pos + 2 < len && src.[pos + 1] = '"'B && src.[pos + 2] = '"'B then
                        pos <- pos + 3
                        while pos < len && src.[pos] = '"'B do pos <- pos + 1
                        doneScan <- true
                    else
                        pos <- pos + 1
                elif isVerbatim then
                    if pos + 1 < len && src.[pos + 1] = '"'B then
                        flags <- flags ||| TokFlags.HasEscape
                        pos <- pos + 2
                    else
                        pos <- pos + 1
                        doneScan <- true
                else
                    pos <- pos + 1
                    doneScan <- true
            elif b = '{'B then
                let mutable cnt = 1
                while pos + cnt < len && src.[pos + cnt] = '{'B do cnt <- cnt + 1
                if dollars = 1 then
                    if cnt % 2 = 0 then
                        flags <- flags ||| TokFlags.HasEscape
                        pos <- pos + cnt
                    else
                        pos <- pos + cnt
                        openedHole <- true
                        doneScan <- true
                else
                    if cnt >= dollars then
                        pos <- pos + dollars
                        openedHole <- true
                        doneScan <- true
                    else
                        pos <- pos + cnt
            elif b = '}'B then
                pos <- pos + 1
                if dollars = 1 && pos < len && src.[pos] = '}'B then
                    flags <- flags ||| TokFlags.HasEscape
                    pos <- pos + 1
            else
                let rem = src.AsSpan(pos).IndexOfAny(interpScanChars)
                if rem < 0 then pos <- len
                elif rem = 0 then pos <- pos + 1
                else pos <- pos + rem
        if not doneScan then setLexError DiagCode.UnclosedString
        if openedHole then
            if isStart then
                if isNull interpStack then interpStack <- Array.zeroCreate<InterpFrame> 4
                elif interpDepth >= interpStack.Length then
                    let next = Array.zeroCreate<InterpFrame> (interpStack.Length * 2)
                    Array.Copy(interpStack, 0, next, 0, interpDepth)
                    interpStack <- next
                interpStack.[interpDepth] <- InterpFrame(isTriple, isVerbatim, dollars)
                interpDepth <- interpDepth + 1
                emit TokKind.InterpStart tokenStart (pos - tokenStart) flags
            else
                emit TokKind.InterpPart tokenStart (pos - tokenStart) flags
        else
            if isStart then
                emit TokKind.InterpFull tokenStart (pos - tokenStart) flags
            else
                interpDepth <- interpDepth - 1
                emit TokKind.InterpEnd tokenStart (pos - tokenStart) flags

    while pos < len do
        let b = src.[pos]
        // Fast whitespace & newline loop (4-byte inline fast-path, then AVX2 32-byte skip for deep indentation!)
        if b = ' 'B || b = '\t'B then
            pos <- pos + 1
            if pos < len && (src.[pos] = ' 'B || src.[pos] = '\t'B) then
                pos <- pos + 1
                if pos < len && (src.[pos] = ' 'B || src.[pos] = '\t'B) then
                    pos <- pos + 1
                    if pos < len && (src.[pos] = ' 'B || src.[pos] = '\t'B) then
                        pos <- skipSpacesTabsSimd src (pos + 1) len
        elif b = '\r'B then
            pos <- pos + 1
            if pos < len && src.[pos] = '\n'B then pos <- pos + 1
            addLine pos
            seenNewline <- true
        elif b = '\n'B then
            pos <- pos + 1
            addLine pos
            seenNewline <- true
        // Line comment // ...
        elif b = '/'B && pos + 1 < len && src.[pos + 1] = '/'B then
            let nl = src.AsSpan(pos + 2, len - (pos + 2)).IndexOf('\n'B)
            if nl < 0 then pos <- len
            else
                pos <- pos + 2 + nl + 1
                addLine pos
                seenNewline <- true
        // Block comment (* ... *) — note (*) is the multiply operator!
        elif b = '('B && pos + 1 < len && src.[pos + 1] = '*'B && not (pos + 2 < len && src.[pos + 2] = ')'B) then
            pos <- pos + 2
            let mutable depth = 1
            while pos < len && depth > 0 do
                pos <- scanBlockCommentSimd src pos len
                if pos < len then
                    let c = src.[pos]
                    if c = '\n'B then pos <- pos + 1; addLine pos; seenNewline <- true
                    elif c = '('B && pos + 1 < len && src.[pos + 1] = '*'B then
                        depth <- depth + 1; pos <- pos + 2
                    elif c = '*'B && pos + 1 < len && src.[pos + 1] = ')'B then
                        depth <- depth - 1; pos <- pos + 2
                    elif c = '"'B then
                        pos <- pos + 1
                        while pos < len && src.[pos] <> '"'B do
                            if src.[pos] = '\\'B && pos + 1 < len then
                                if src.[pos + 1] = '\n'B then addLine (pos + 2)
                                pos <- pos + 2
                            else
                                if src.[pos] = '\n'B then addLine (pos + 1)
                                pos <- pos + 1
                        if pos < len then pos <- pos + 1
                    else
                        pos <- pos + 1
            if depth > 0 then setLexError DiagCode.UnclosedComment
        // Hash directives at start of line (#if, #elif, #else, #endif, #r, #nowarn, #light, #line...)
        elif b = '#'B && seenNewline && pos + 1 < len && (src.[pos + 1] >= 'a'B && src.[pos + 1] <= 'z'B) then
            let start = pos
            let nl = src.AsSpan(pos, len - pos).IndexOf('\n'B)
            let stop = if nl < 0 then len else pos + nl
            let trimEnd = if stop > start && src.[stop - 1] = '\r'B then stop - 1 else stop
            // Classify #if / #elif / #else / #endif (zero-alloc)
            let dLen = trimEnd - start
            let isKw (lit: byte[]) =
                dLen >= lit.Length &&
                ReadOnlySpan<byte>(src, start, lit.Length).SequenceEqual(ReadOnlySpan<byte>(lit)) &&
                (dLen = lit.Length || not (isIdentCont src.[start + lit.Length]))
            let advanceLine () =
                if nl < 0 then pos <- len
                else
                    pos <- pos + nl + 1
                    addLine pos
                    seenNewline <- true
            let skipInactiveRegion () =
                // Skip inactive lines while keeping LineStarts[] 100% exact until matching #elif/#else/#endif at ppDepth
                let targetDepth = ppDepth
                let mutable curDepth = targetDepth
                let mutable active = false
                while pos < len && not active do
                    let lStart = pos
                    let lnl = src.AsSpan(pos, len - pos).IndexOf('\n'B)
                    let lStop = if lnl < 0 then len else pos + lnl
                    let lTrim = if lStop > lStart && src.[lStop - 1] = '\r'B then lStop - 1 else lStop
                    // Skip leading horizontal whitespace on the line
                    let mutable h = lStart
                    while h < lTrim && (src.[h] = ' 'B || src.[h] = '\t'B) do h <- h + 1
                    // Advance pos to next line first (preserving exact LineStarts!)
                    if lnl < 0 then pos <- len
                    else
                        pos <- pos + lnl + 1
                        addLine pos
                        seenNewline <- true
                    if h < lTrim && src.[h] = '#'B then
                        let remLen = lTrim - h
                        let matchDir (lit: byte[]) =
                            remLen >= lit.Length &&
                            ReadOnlySpan<byte>(src, h, lit.Length).SequenceEqual(ReadOnlySpan<byte>(lit)) &&
                            (remLen = lit.Length || not (isIdentCont src.[h + lit.Length]))
                        if matchDir "#if"B then
                            curDepth <- curDepth + 1
                        elif matchDir "#endif"B then
                            if curDepth = targetDepth then
                                ppDepth <- ppDepth - 1
                                active <- true
                            else
                                curDepth <- curDepth - 1
                        elif curDepth = targetDepth then
                            let alreadyTaken = ((ppTakenMask >>> targetDepth) &&& 1UL) <> 0UL
                            if matchDir "#elif"B then
                                if not alreadyTaken && evalPpExpr src (h + 5) lTrim defines then
                                    ppTakenMask <- ppTakenMask ||| (1UL <<< targetDepth)
                                    active <- true
                            elif matchDir "#else"B then
                                if not alreadyTaken then
                                    ppTakenMask <- ppTakenMask ||| (1UL <<< targetDepth)
                                    active <- true

            if isKw "#if"B then
                let cond = evalPpExpr src (start + 3) trimEnd defines
                advanceLine ()
                if ppDepth < 63 then
                    ppDepth <- ppDepth + 1
                    if cond then
                        ppTakenMask <- ppTakenMask ||| (1UL <<< ppDepth)
                    else
                        ppTakenMask <- ppTakenMask &&& ~~~(1UL <<< ppDepth)
                        skipInactiveRegion ()
            elif isKw "#elif"B then
                advanceLine ()
                if ppDepth > 0 then
                    // We were in an active branch -> all remaining #elif/#else branches are inactive!
                    skipInactiveRegion ()
            elif isKw "#else"B then
                advanceLine ()
                if ppDepth > 0 then
                    // We were in an active branch -> skip the #else branch!
                    skipInactiveRegion ()
            elif isKw "#endif"B then
                advanceLine ()
                if ppDepth > 0 then ppDepth <- ppDepth - 1
            else
                emit TokKind.HashDirective start (trimEnd - start) TokFlags.None
                advanceLine ()
        // Identifiers & Keywords (hybrid: 4-byte inline fast-path, then SIMD SearchValues for long names)
        elif isIdentStart b then
            let start = pos
            pos <- pos + 1
            if pos < len && isIdentCont src.[pos] then
                pos <- pos + 1
                if pos < len && isIdentCont src.[pos] then
                    pos <- pos + 1
                    if pos < len && isIdentCont src.[pos] then
                        pos <- pos + 1
                        if pos < len && isIdentCont src.[pos] then
                            let edge = src.AsSpan(pos).IndexOfAnyExcept(identChars)
                            if edge < 0 then pos <- len
                            else
                                pos <- pos + edge
                                while pos < len && isIdentCont src.[pos] do pos <- pos + 1
            // Check bang keywords: let!, use!, and!, do!, return!, yield!, match!, while!
            let mutable wordLen = pos - start
            if pos < len && src.[pos] = '!'B then
                let bangKind = classifyWord src start (wordLen + 1)
                if bangKind <> TokKind.Ident then
                    pos <- pos + 1
                    emit bangKind start (wordLen + 1) TokFlags.None
                else
                    emit (classifyWord src start wordLen) start wordLen TokFlags.None
            else
                emit (classifyWord src start wordLen) start wordLen TokFlags.None
        // Backtick-quoted identifier ``...``
        elif b = '`'B && pos + 1 < len && src.[pos + 1] = '`'B then
            let start = pos
            pos <- pos + 2
            let mutable closed = false
            while pos + 1 < len && not closed do
                if src.[pos] = '`'B && src.[pos + 1] = '`'B then
                    pos <- pos + 2
                    closed <- true
                elif src.[pos] = '\n'B then
                    setLexError DiagCode.InvalidToken
                    closed <- true
                else
                    pos <- pos + 1
            if not closed then setLexError DiagCode.InvalidToken
            emit TokKind.Ident start (pos - start) TokFlags.None
        // Numeric literals (decimal, 0x, 0o, 0b, float, exponent, suffixes)
        elif isDigit b then
            let start = pos
            let mutable isFloat = false
            if b = '0'B && pos + 1 < len && (src.[pos + 1] = 'x'B || src.[pos + 1] = 'X'B) then
                pos <- pos + 2
                while pos < len && (isHexDigit src.[pos] || src.[pos] = '_'B) do pos <- pos + 1
            elif b = '0'B && pos + 1 < len && (src.[pos + 1] = 'o'B || src.[pos + 1] = 'O'B) then
                pos <- pos + 2
                while pos < len && ((src.[pos] >= '0'B && src.[pos] <= '7'B) || src.[pos] = '_'B) do pos <- pos + 1
            elif b = '0'B && pos + 1 < len && (src.[pos + 1] = 'b'B || src.[pos + 1] = 'B'B) then
                pos <- pos + 2
                while pos < len && (src.[pos] = '0'B || src.[pos] = '1'B || src.[pos] = '_'B) do pos <- pos + 1
            else
                pos <- pos + 1
                while pos < len && (isDigit src.[pos] || src.[pos] = '_'B) do pos <- pos + 1
                // Fractional part (do NOT consume '..' range operator or '.Ident' member access!)
                if pos < len && src.[pos] = '.'B then
                    let nextIsDot = pos + 1 < len && src.[pos + 1] = '.'B
                    let nextIsDigit = pos + 1 < len && isDigit src.[pos + 1]
                    let nextIsIdent = pos + 1 < len && isIdentStart src.[pos + 1]
                    let nextIsFloatSuffix =
                        pos + 1 < len && (src.[pos + 1] = 'e'B || src.[pos + 1] = 'E'B || src.[pos + 1] = 'f'B || src.[pos + 1] = 'F'B || src.[pos + 1] = 'm'B || src.[pos + 1] = 'M'B)
                    if not nextIsDot && (nextIsDigit || not nextIsIdent || nextIsFloatSuffix) then
                        isFloat <- true
                        pos <- pos + 1
                        while pos < len && (isDigit src.[pos] || src.[pos] = '_'B) do pos <- pos + 1
                // Exponent part
                if pos < len && (src.[pos] = 'e'B || src.[pos] = 'E'B) then
                    let save = pos
                    pos <- pos + 1
                    if pos < len && (src.[pos] = '+'B || src.[pos] = '-'B) then pos <- pos + 1
                    if pos < len && isDigit src.[pos] then
                        isFloat <- true
                        while pos < len && (isDigit src.[pos] || src.[pos] = '_'B) do pos <- pos + 1
                    else
                        pos <- save
            // Optional numeric type suffix: y, uy, s, us, l, ul, u, L, UL, n, un, f, F, m, M, I, Q, R, Z, lf, LF
            if pos < len then
                let s0 = src.[pos]
                if s0 = 'u'B || s0 = 'U'B then
                    pos <- pos + 1
                    if pos < len && (src.[pos] = 'y'B || src.[pos] = 's'B || src.[pos] = 'l'B || src.[pos] = 'L'B || src.[pos] = 'n'B) then
                        pos <- pos + 1
                elif s0 = 'l'B || s0 = 'L'B then
                    pos <- pos + 1
                    if pos < len && (src.[pos] = 'f'B || src.[pos] = 'F'B) then
                        isFloat <- true; pos <- pos + 1
                elif s0 = 'f'B || s0 = 'F'B || s0 = 'm'B || s0 = 'M'B then
                    isFloat <- true; pos <- pos + 1
                elif s0 = 'y'B || s0 = 's'B || s0 = 'n'B || s0 = 'I'B || s0 = 'Q'B || s0 = 'R'B || s0 = 'Z'B then
                    pos <- pos + 1
            emit (if isFloat then TokKind.Float else TokKind.Int) start (pos - start) TokFlags.None
        // Regular & triple-quoted strings
        elif b = '"'B then
            let start = pos
            let mutable flags = TokFlags.None
            if pos + 2 < len && src.[pos + 1] = '"'B && src.[pos + 2] = '"'B then
                flags <- TokFlags.HasEscape
                pos <- pos + 3
                let mutable closed = false
                while pos < len && not closed do
                    pos <- scanQuoteOrNewlineSimd src pos len
                    if pos < len then
                        if src.[pos] = '"'B && pos + 2 < len && src.[pos + 1] = '"'B && src.[pos + 2] = '"'B then
                            pos <- pos + 3
                            while pos < len && src.[pos] = '"'B do pos <- pos + 1
                            closed <- true
                        elif src.[pos] = '\n'B then
                            pos <- pos + 1; addLine pos
                        else
                            pos <- pos + 1
                if not closed then setLexError DiagCode.UnclosedString
                emit TokKind.String start (pos - start) flags
            else
                pos <- pos + 1
                let mutable closed = false
                while pos < len && not closed do
                    let hit = src.AsSpan(pos, len - pos).IndexOfAny(stringScanChars)
                    if hit < 0 then
                        pos <- len; setLexError DiagCode.UnclosedString; closed <- true
                    else
                        pos <- pos + hit
                        let c = src.[pos]
                        if c = '"'B then
                            pos <- pos + 1; closed <- true
                        elif c = '\\'B then
                            flags <- TokFlags.HasEscape
                            pos <- pos + 1
                            if pos < len then
                                if src.[pos] = '\n'B then pos <- pos + 1; addLine pos
                                elif src.[pos] = '\r'B && pos + 1 < len && src.[pos + 1] = '\n'B then pos <- pos + 2; addLine pos
                                else pos <- pos + 1
                        else // '\n'
                            pos <- pos + 1; addLine pos
                let kind =
                    if pos < len && src.[pos] = 'B'B then pos <- pos + 1; TokKind.ByteArray
                    else TokKind.String
                emit kind start (pos - start) flags
        // Verbatim string @"..." or @$"..."
        elif b = '@'B && pos + 1 < len && (src.[pos + 1] = '"'B || (src.[pos + 1] = '$'B && pos + 2 < len && src.[pos + 2] = '"'B)) then
            let start = pos
            if src.[pos + 1] = '$'B then
                pos <- pos + 3
                scanInterpBody start true false true 1
            else
                pos <- pos + 2
                let mutable closed = false
                while pos < len && not closed do
                    pos <- scanQuoteOrNewlineSimd src pos len
                    if pos < len then
                        let c = src.[pos]
                        if c = '"'B then
                            if pos + 1 < len && src.[pos + 1] = '"'B then pos <- pos + 2
                            else pos <- pos + 1; closed <- true
                        elif c = '\n'B then pos <- pos + 1; addLine pos
                        else pos <- pos + 1
                if not closed then setLexError DiagCode.UnclosedString
                let kind =
                    if pos < len && src.[pos] = 'B'B then pos <- pos + 1; TokKind.ByteArray
                    else TokKind.String
                emit kind start (pos - start) TokFlags.HasEscape
        // Interpolated strings $"...", $@"...", $"""...""", $$"""..."""
        elif b = '$'B && (
                (pos + 1 < len && src.[pos + 1] = '"'B) ||
                (pos + 2 < len && src.[pos + 1] = '@'B && src.[pos + 2] = '"'B) ||
                (pos + 3 < len && src.[pos + 1] = '$'B)) then
            let start = pos
            let mutable dollars = 0
            while pos < len && src.[pos] = '$'B do dollars <- dollars + 1; pos <- pos + 1
            if dollars = 1 && pos < len && src.[pos] = '@'B && pos + 1 < len && src.[pos + 1] = '"'B then
                pos <- pos + 2
                scanInterpBody start true false true 1
            elif pos + 2 < len && src.[pos] = '"'B && src.[pos + 1] = '"'B && src.[pos + 2] = '"'B then
                pos <- pos + 3
                scanInterpBody start true true false dollars
            elif dollars = 1 && pos < len && src.[pos] = '"'B then
                pos <- pos + 1
                scanInterpBody start true false false 1
            else
                // Not an interpolated string (e.g., $$ operator!) — rewind and fall through to operator
                pos <- start
                while pos < len && isOpChar src.[pos] do pos <- pos + 1
                emit (classifyOp src start (pos - start)) start (pos - start) TokFlags.None
        // Char literal 'a' / '\n' vs Type variable 'a
        elif b = '\''B then
            let start = pos
            if pos + 1 < len && src.[pos + 1] = '\\'B then
                // Escaped char literal
                pos <- pos + 2
                while pos < len && src.[pos] <> '\''B && src.[pos] <> '\n'B do pos <- pos + 1
                if pos < len && src.[pos] = '\''B then
                    pos <- pos + 1
                    if pos < len && src.[pos] = 'B'B then pos <- pos + 1
                    emit TokKind.Char start (pos - start) TokFlags.HasEscape
                else
                    setLexError DiagCode.UnclosedString
                    emit TokKind.Error start (pos - start) TokFlags.None
            elif pos + 2 < len && src.[pos + 1] <> '\n'B && src.[pos + 1] <> '\r'B && src.[pos + 2] = '\''B then
                pos <- pos + 3
                if pos < len && src.[pos] = 'B'B then pos <- pos + 1
                emit TokKind.Char start (pos - start) TokFlags.None
            elif pos + 1 < len && src.[pos + 1] >= 128uy then
                // Check multi-byte UTF-8 char literal (e.g. 'λ') before TypeVar
                let b1 = src.[pos + 1]
                let charBytes =
                    if b1 &&& 0xE0uy = 0xC0uy then 2
                    elif b1 &&& 0xF0uy = 0xE0uy then 3
                    elif b1 &&& 0xF8uy = 0xF0uy then 4
                    else 1
                if pos + 1 + charBytes < len && src.[pos + 1 + charBytes] = '\''B then
                    pos <- pos + 2 + charBytes
                    emit TokKind.Char start (pos - start) TokFlags.None
                else
                    // UTF-8 type variable
                    pos <- pos + 2
                    while pos < len && isIdentCont src.[pos] do pos <- pos + 1
                    emit TokKind.TypeVar start (pos - start) TokFlags.None
            elif pos + 1 < len && isIdentStart src.[pos + 1] then
                // Type variable 'a
                pos <- pos + 2
                while pos < len && isIdentCont src.[pos] do pos <- pos + 1
                emit TokKind.TypeVar start (pos - start) TokFlags.None
            else
                pos <- pos + 1
                emit TokKind.Error start 1 TokFlags.None
        // Brackets & Delimiters
        elif b = '('B then pos <- pos + 1; emit TokKind.LParen (pos - 1) 1 TokFlags.None
        elif b = ')'B then pos <- pos + 1; emit TokKind.RParen (pos - 1) 1 TokFlags.None
        elif b = '['B then
            if pos + 1 < len && src.[pos + 1] = '|'B then pos <- pos + 2; emit TokKind.LBrackBar (pos - 2) 2 TokFlags.None
            elif pos + 1 < len && src.[pos + 1] = '<'B then pos <- pos + 2; emit TokKind.LBrackLess (pos - 2) 2 TokFlags.None
            else pos <- pos + 1; emit TokKind.LBrack (pos - 1) 1 TokFlags.None
        elif b = ']'B then pos <- pos + 1; emit TokKind.RBrack (pos - 1) 1 TokFlags.None
        elif b = '{'B then
            if pos + 1 < len && src.[pos + 1] = '|'B then
                pos <- pos + 2; emit TokKind.LBraceBar (pos - 2) 2 TokFlags.None
            else
                if interpDepth > 0 then interpStack.[interpDepth - 1].BraceDepth <- interpStack.[interpDepth - 1].BraceDepth + 1
                pos <- pos + 1; emit TokKind.LBrace (pos - 1) 1 TokFlags.None
        elif b = '}'B then
            if interpDepth > 0 then
                let topIdx = interpDepth - 1
                if interpStack.[topIdx].BraceDepth > 0 then
                    interpStack.[topIdx].BraceDepth <- interpStack.[topIdx].BraceDepth - 1
                    pos <- pos + 1; emit TokKind.RBrace (pos - 1) 1 TokFlags.None
                else
                    // Closing an interpolation hole!
                    let start = pos
                    let f = interpStack.[topIdx]
                    let mutable cnt = 0
                    while cnt < f.DollarCount && pos < len && src.[pos] = '}'B do cnt <- cnt + 1; pos <- pos + 1
                    scanInterpBody start false f.IsTriple f.IsVerbatim f.DollarCount
            else
                pos <- pos + 1; emit TokKind.RBrace (pos - 1) 1 TokFlags.None
        elif b = ','B then pos <- pos + 1; emit TokKind.Comma (pos - 1) 1 TokFlags.None
        elif b = ';'B then
            if pos + 1 < len && src.[pos + 1] = ';'B then pos <- pos + 2; emit TokKind.SemicolonSemi (pos - 2) 2 TokFlags.None
            else pos <- pos + 1; emit TokKind.Semicolon (pos - 1) 1 TokFlags.None
        elif b = ':'B then
            if pos + 1 < len then
                let b1 = src.[pos + 1]
                if b1 = ':'B then pos <- pos + 2; emit TokKind.ColonColon (pos - 2) 2 TokFlags.None
                elif b1 = '='B then pos <- pos + 2; emit TokKind.ColonEquals (pos - 2) 2 TokFlags.None
                elif b1 = '>'B then pos <- pos + 2; emit TokKind.ColonGreater (pos - 2) 2 TokFlags.None
                elif b1 = '?'B then
                    if pos + 2 < len && src.[pos + 2] = '>'B then pos <- pos + 3; emit TokKind.ColonQMarkGreater (pos - 3) 3 TokFlags.None
                    else pos <- pos + 2; emit TokKind.ColonQMark (pos - 2) 2 TokFlags.None
                else pos <- pos + 1; emit TokKind.Colon (pos - 1) 1 TokFlags.None
            else pos <- pos + 1; emit TokKind.Colon (pos - 1) 1 TokFlags.None
        elif b = '#'B then pos <- pos + 1; emit TokKind.Hash (pos - 1) 1 TokFlags.None
        // Special two-char bracket closers starting with | or >
        elif b = '|'B && pos + 1 < len && src.[pos + 1] = ']'B then
            pos <- pos + 2; emit TokKind.BarRBrack (pos - 2) 2 TokFlags.None
        elif b = '|'B && pos + 1 < len && src.[pos + 1] = '}'B then
            pos <- pos + 2; emit TokKind.BarRBrace (pos - 2) 2 TokFlags.None
        elif b = '>'B && pos + 1 < len && src.[pos + 1] = ']'B then
            pos <- pos + 2; emit TokKind.GreaterRBrack (pos - 2) 2 TokFlags.None
        // SRTP static type variable ^a (only when ^ is immediately followed by ident start and not preceded by ident/number/rparen)
        elif b = '^'B && pos + 1 < len && isIdentStart src.[pos + 1] then
            let start = pos
            pos <- pos + 2
            while pos < len && isIdentCont src.[pos] do pos <- pos + 1
            emit TokKind.TypeVar start (pos - start) TokFlags.None
        // Dot or DotDot (single dot '.' is NOT swallowed into following op except when '.op'!)
        elif b = '.'B then
            if pos + 1 < len && src.[pos + 1] = '.'B then
                pos <- pos + 2; emit TokKind.DotDot (pos - 2) 2 TokFlags.None
            elif pos + 1 < len && isOpChar src.[pos + 1] && src.[pos + 1] <> '.'B then
                let start = pos
                pos <- pos + 1
                while pos < len && isOpChar src.[pos] do pos <- pos + 1
                emit (classifyOp src start (pos - start)) start (pos - start) TokFlags.None
            else
                pos <- pos + 1; emit TokKind.Dot (pos - 1) 1 TokFlags.None
        // Symbolic operators
        elif isOpChar b then
            let start = pos
            // Special: <@ @> <@@ @@>
            if b = '<'B && pos + 1 < len && src.[pos + 1] = '@'B then
                if pos + 2 < len && src.[pos + 2] = '@'B then pos <- pos + 3; emit TokKind.LQuoteRaw start 3 TokFlags.None
                else pos <- pos + 2; emit TokKind.LQuoteTyped start 2 TokFlags.None
            elif b = '@'B && pos + 1 < len && src.[pos + 1] = '>'B then
                pos <- pos + 2; emit TokKind.RQuoteTyped start 2 TokFlags.None
            elif b = '@'B && pos + 2 < len && src.[pos + 1] = '@'B && src.[pos + 2] = '>'B then
                pos <- pos + 3; emit TokKind.RQuoteRaw start 3 TokFlags.None
            // Special: ->, <- stop immediately (don't swallow adjacent '-' in `x->-1` or `x<-1`!)
            elif b = '-'B && pos + 1 < len && src.[pos + 1] = '>'B && (pos + 2 >= len || not (isOpChar src.[pos + 2])) then
                pos <- pos + 2; emit TokKind.RArrow start 2 TokFlags.None
            elif b = '<'B && pos + 1 < len && src.[pos + 1] = '-'B && (pos + 2 >= len || not (isOpChar src.[pos + 2])) then
                pos <- pos + 2; emit TokKind.LArrow start 2 TokFlags.None
            // Special: standalone '-' followed by non-op (or '>' only handled above)
            elif b = '-'B && (pos + 1 >= len || not (isOpChar src.[pos + 1])) then
                pos <- pos + 1; emit TokKind.Minus start 1 TokFlags.None
            // Special: '<' or '>' alone when adjacent to ident/digit/paren/typevar (generics/measures like `float<m/s>`, `Option<int>`)
            // NOTE: multi-char `<`, `<=`, `<>`, `<|`, `>`, `>=`, `>>` etc. still lex normally; parser splits `>>` in type/measure contexts!
            else
                pos <- pos + 1
                let mutable cont = true
                while cont && pos < len && isOpChar src.[pos] do
                    let c = src.[pos]
                    // Stop before `//` line comment, `|]`, `|}`, `>]`, `@>`
                    if c = '/'B && pos + 1 < len && src.[pos + 1] = '/'B then cont <- false
                    elif c = '>'B && pos + 1 < len && src.[pos + 1] = ']'B then cont <- false
                    elif c = '|'B && pos + 1 < len && (src.[pos + 1] = ']'B || src.[pos + 1] = '}'B) then cont <- false
                    elif c = '@'B && pos + 1 < len && src.[pos + 1] = '>'B then cont <- false
                    else pos <- pos + 1
                emit (classifyOp src start (pos - start)) start (pos - start) TokFlags.None
        else
            setLexError DiagCode.InvalidToken
            pos <- pos + 1
            emit TokKind.Error (pos - 1) 1 TokFlags.None

    // Always append sentinel Eof token
    emit TokKind.Eof len 0 TokFlags.None
    LexResult(tokens, tokCount, lineStarts, lineCount, hasError, errCode, errTok)

let private emptyDefines : byte[][] = Array.empty

/// Core UTF-8 lexer over `[startByte .. endByte)` writing into caller-provided buffers.
let tokenizeSliceRange (src: byte[]) (startByte: int) (endByte: int) (initTokens: Tok[]) (initLines: int[]) : LexResult =
    tokenizeSliceRangeWithDefines emptyDefines src startByte endByte initTokens initLines

/// Core UTF-8 lexer over the full source buffer writing into caller-provided buffers.
let tokenizeCore (src: byte[]) (initTokens: Tok[]) (initLines: int[]) : LexResult =
    tokenizeSliceRangeWithDefines emptyDefines src 0 src.Length initTokens initLines

/// Lex a line-aligned UTF-8 byte slice `[startByte .. endByte)` directly in global file byte coordinates.
let tokenizeSlice (src: byte[]) (startByte: int) (endByte: int) : LexResult =
    let sliceLen = max 0 (endByte - startByte)
    let initTokens = GC.AllocateUninitializedArray<Tok>(max 12 (sliceLen / 4 + 8))
    let initLines = GC.AllocateUninitializedArray<int>(max 4 (sliceLen / 40 + 4))
    tokenizeSliceRangeWithDefines emptyDefines src startByte endByte initTokens initLines

/// Lex raw UTF-8 Clef source bytes with conditional compilation symbols (`#if`/`#elif`/`#else`/`#endif`).
let tokenizeWithDefines (defines: string[]) (src: byte[]) : LexResult =
    let defBytes = defines |> Array.map System.Text.Encoding.UTF8.GetBytes
    let len = src.Length
    let initTokens = GC.AllocateUninitializedArray<Tok>(max 12 (len / 4 + 8))
    let initLines = GC.AllocateUninitializedArray<int>(max 4 (len / 40 + 4))
    tokenizeSliceRangeWithDefines defBytes src 0 len initTokens initLines

/// Lex raw UTF-8 Clef source bytes directly into a fresh compact 8-byte Tok[] + LineStarts[] with zero string allocations.
let tokenize (src: byte[]) : LexResult =
    let len = src.Length
    let initTokens = GC.AllocateUninitializedArray<Tok>(max 12 (len / 4 + 8))
    let initLines = GC.AllocateUninitializedArray<int>(max 4 (len / 40 + 4))
    tokenizeSliceRangeWithDefines emptyDefines src 0 len initTokens initLines
