module ClefArena.SyntaxKinds

open System
open System.Runtime.CompilerServices
open System.Runtime.InteropServices
open ClefArena.GeneratedPlan

/// Token flags packed into 4 bits of Tok.Pack (bits 8..11).
module TokFlags =
    let [<Literal>] None          = 0uy
    let [<Literal>] NewlineBefore = 1uy   // Preceded by at least one newline (first token on line)
    let [<Literal>] AdjLeft       = 2uy   // No whitespace/comment immediately before this token
    let [<Literal>] AdjRight      = 4uy   // No whitespace/comment immediately after this token
    let [<Literal>] HasEscape     = 8uy   // String/char has escape sequences or multiline/triple/verbatim

/// Complete Clef terminal kinds (fits cleanly in 1 byte: 0..255).
module TokKind =
    let [<Literal>] Eof = 0uy
    let [<Literal>] Error = 1uy

    // Identifiers & Literals (2..29)
    let [<Literal>] Ident = 2uy
    let [<Literal>] TypeVar = 3uy          // 'a, ^a
    let [<Literal>] Int = 4uy              // 123, 0xFF, 42u, 10L, 1y, ...
    let [<Literal>] Float = 5uy            // 1.0, 1e-5, 1.5f, 1.5m
    let [<Literal>] Char = 6uy             // 'a', '\n', 'a'B
    let [<Literal>] String = 7uy           // "...", @"...", """..."""
    let [<Literal>] ByteArray = 8uy        // "..."B
    let [<Literal>] InterpStart = 9uy      // $"...{   (starts interpolation)
    let [<Literal>] InterpPart = 10uy      // }...{    (middle of interpolation)
    let [<Literal>] InterpEnd = 11uy       // }..."    (ends interpolation)
    let [<Literal>] InterpFull = 12uy      // $"..."   (interpolated string with no holes)
    let [<Literal>] KeywordString = 13uy   // __SOURCE_DIRECTORY__, __SOURCE_FILE__, __LINE__
    let [<Literal>] HashDirective = 14uy   // #if, #else, #endif, #r, #nowarn, ...

    // Delimiters & Punctuation (20..49)
    let [<Literal>] LParen = 20uy          // (
    let [<Literal>] RParen = 21uy          // )
    let [<Literal>] LBrack = 22uy          // [
    let [<Literal>] RBrack = 23uy          // ]
    let [<Literal>] LBrackBar = 24uy       // [|
    let [<Literal>] BarRBrack = 25uy       // |]
    let [<Literal>] LBrackLess = 26uy      // [<
    let [<Literal>] GreaterRBrack = 27uy   // >]
    let [<Literal>] LBrace = 28uy          // {
    let [<Literal>] RBrace = 29uy          // }
    let [<Literal>] LBraceBar = 30uy       // {|
    let [<Literal>] BarRBrace = 31uy       // |}
    let [<Literal>] LQuoteTyped = 32uy     // <@
    let [<Literal>] RQuoteTyped = 33uy     // @>
    let [<Literal>] LQuoteRaw = 34uy       // <@@
    let [<Literal>] RQuoteRaw = 35uy       // @@>
    let [<Literal>] Comma = 36uy           // ,
    let [<Literal>] Semicolon = 37uy       // ;
    let [<Literal>] SemicolonSemi = 38uy   // ;;
    let [<Literal>] Colon = 39uy           // :
    let [<Literal>] ColonColon = 40uy      // ::
    let [<Literal>] ColonEquals = 41uy     // :=
    let [<Literal>] ColonGreater = 42uy    // :>
    let [<Literal>] ColonQMark = 43uy      // :?
    let [<Literal>] ColonQMarkGreater = 44uy // :?>
    let [<Literal>] Dot = 45uy             // .
    let [<Literal>] DotDot = 46uy          // ..
    let [<Literal>] Bar = 47uy             // |
    let [<Literal>] RArrow = 48uy          // ->
    let [<Literal>] LArrow = 49uy          // <-
    let [<Literal>] QMark = 50uy           // ?
    let [<Literal>] QMarkQMark = 51uy      // ??
    let [<Literal>] Underscore = 52uy      // _
    let [<Literal>] Hash = 53uy            // # (type flex constraint #seq<_>)
    let [<Literal>] Amp = 54uy             // &
    let [<Literal>] AmpAmp = 55uy          // &&
    let [<Literal>] BarBar = 56uy          // ||
    let [<Literal>] Equals = 57uy          // =
    let [<Literal>] Less = 58uy            // <
    let [<Literal>] Greater = 59uy         // >
    let [<Literal>] Plus = 60uy            // + (standalone)
    let [<Literal>] Minus = 61uy           // - (standalone)
    let [<Literal>] Star = 62uy            // * (standalone)
    let [<Literal>] Dollar = 63uy          // $
    let [<Literal>] Percent = 64uy         // %
    let [<Literal>] PercentPercent = 65uy  // %%
    let [<Literal>] Caret = 66uy           // ^ (prefix for SRTP type var or infix)

    // Classified Symbolic Operator Tiers (70..79)
    let [<Literal>] OpOr = 70uy            // (reserved for keyword 'or')
    let [<Literal>] OpCompare = 71uy       // =..., <..., >..., |..., &..., $..., !=
    let [<Literal>] OpAtHat = 72uy         // @..., ^...
    let [<Literal>] OpPlusMinus = 73uy     // +..., -...
    let [<Literal>] OpStarDivMod = 74uy    // *..., /..., %..., mod, land, lor, lxor
    let [<Literal>] OpStarStar = 75uy      // **..., lsl, lsr, asr
    let [<Literal>] OpPrefix = 76uy        // !..., ~...
    let [<Literal>] OpBar = 77uy           // |>, ||>, |||>, ...
    let [<Literal>] OpAmp = 78uy           // &&&, ...
    let [<Literal>] OpDynamic = 79uy       // ?<-

    // Clef Keywords (80..179)
    let [<Literal>] KwAbstract = 80uy
    let [<Literal>] KwAnd = 81uy
    let [<Literal>] KwAndBang = 82uy
    let [<Literal>] KwAs = 83uy
    let [<Literal>] KwAssert = 84uy
    let [<Literal>] KwBase = 85uy
    let [<Literal>] KwBegin = 86uy
    let [<Literal>] KwClass = 87uy
    let [<Literal>] KwConst = 88uy
    let [<Literal>] KwDefault = 89uy
    let [<Literal>] KwDelegate = 90uy
    let [<Literal>] KwDo = 91uy
    let [<Literal>] KwDoBang = 92uy
    let [<Literal>] KwDone = 93uy
    let [<Literal>] KwDowncast = 94uy
    let [<Literal>] KwDownto = 95uy
    let [<Literal>] KwEager = 96uy
    let [<Literal>] KwElif = 97uy
    let [<Literal>] KwElse = 98uy
    let [<Literal>] KwEnd = 99uy
    let [<Literal>] KwException = 100uy
    let [<Literal>] KwExtern = 101uy
    let [<Literal>] KwFalse = 102uy
    let [<Literal>] KwFinally = 103uy
    let [<Literal>] KwFixed = 104uy
    let [<Literal>] KwFor = 105uy
    let [<Literal>] KwFun = 106uy
    let [<Literal>] KwFunction = 107uy
    let [<Literal>] KwGlobal = 108uy
    let [<Literal>] KwIf = 109uy
    let [<Literal>] KwIn = 110uy
    let [<Literal>] KwInherit = 111uy
    let [<Literal>] KwInline = 112uy
    let [<Literal>] KwInterface = 113uy
    let [<Literal>] KwInternal = 114uy
    let [<Literal>] KwLazy = 115uy
    let [<Literal>] KwLet = 116uy
    let [<Literal>] KwLetBang = 117uy
    let [<Literal>] KwMatch = 118uy
    let [<Literal>] KwMatchBang = 119uy
    let [<Literal>] KwMember = 120uy
    let [<Literal>] KwModule = 121uy
    let [<Literal>] KwMutable = 122uy
    let [<Literal>] KwNamespace = 123uy
    let [<Literal>] KwNew = 124uy
    let [<Literal>] KwNull = 125uy
    let [<Literal>] KwOf = 126uy
    let [<Literal>] KwOpen = 127uy
    let [<Literal>] KwOr = 128uy
    let [<Literal>] KwOverride = 129uy
    let [<Literal>] KwPrivate = 130uy
    let [<Literal>] KwPublic = 131uy
    let [<Literal>] KwRec = 132uy
    let [<Literal>] KwReturn = 133uy
    let [<Literal>] KwReturnBang = 134uy
    let [<Literal>] KwSig = 135uy
    let [<Literal>] KwStatic = 136uy
    let [<Literal>] KwStruct = 137uy
    let [<Literal>] KwThen = 138uy
    let [<Literal>] KwTo = 139uy
    let [<Literal>] KwTrue = 140uy
    let [<Literal>] KwTry = 141uy
    let [<Literal>] KwType = 142uy
    let [<Literal>] KwUpcast = 143uy
    let [<Literal>] KwUse = 144uy
    let [<Literal>] KwUseBang = 145uy
    let [<Literal>] KwVal = 146uy
    let [<Literal>] KwVoid = 147uy
    let [<Literal>] KwWhen = 148uy
    let [<Literal>] KwWhile = 149uy
    let [<Literal>] KwWhileBang = 150uy
    let [<Literal>] KwWith = 151uy
    let [<Literal>] KwYield = 152uy
    let [<Literal>] KwYieldBang = 153uy
    let [<Literal>] KwConstraint = 154uy
    let [<Literal>] KwRequire = 155uy
    let [<Literal>] KwEnsure = 156uy
    let [<Literal>] KwProve = 157uy
    let [<Literal>] KwCheck = 158uy
    let [<Literal>] KwInvariant = 159uy
    let [<Literal>] KwDecreases = 160uy

/// Complete Clef AST Node kinds (fits cleanly in 1 byte: 0..255).
module NodeKind =
    // File, Module, Declarations (0..19)
    let [<Literal>] File = 0uy
    let [<Literal>] Module = 1uy
    let [<Literal>] Namespace = 2uy
    let [<Literal>] Open = 3uy
    let [<Literal>] LetDecl = 4uy
    let [<Literal>] Binding = 5uy
    let [<Literal>] DoDecl = 6uy
    let [<Literal>] TypesDecl = 7uy
    let [<Literal>] TypeDefn = 8uy
    let [<Literal>] NestedModule = 9uy
    let [<Literal>] ModuleAbbrev = 10uy
    let [<Literal>] ExceptionDecl = 11uy
    let [<Literal>] AttributesDecl = 12uy
    let [<Literal>] HashDirective = 13uy
    let [<Literal>] ValDecl = 14uy
    let [<Literal>] Attribute = 15uy
    let [<Literal>] AttributeList = 16uy
    let [<Literal>] SignatureDecl = 17uy
    let [<Literal>] RequireDecl = 18uy
    let [<Literal>] ProveDecl = 19uy

    // Type Defn Reprs & Members (20..39)
    let [<Literal>] ReprNone = 20uy
    let [<Literal>] ReprAbbrev = 21uy
    let [<Literal>] ReprRecord = 22uy
    let [<Literal>] ReprUnion = 23uy
    let [<Literal>] ReprEnum = 24uy
    let [<Literal>] ReprObjectModel = 25uy
    let [<Literal>] RecordField = 26uy
    let [<Literal>] UnionCase = 27uy
    let [<Literal>] EnumCase = 28uy
    let [<Literal>] MemberDefn = 29uy
    let [<Literal>] MemberLet = 30uy
    let [<Literal>] MemberInterface = 31uy
    let [<Literal>] MemberInherit = 32uy
    let [<Literal>] MemberVal = 33uy
    let [<Literal>] MemberAbstract = 34uy
    let [<Literal>] MemberAutoProp = 35uy
    let [<Literal>] MemberCtor = 36uy
    let [<Literal>] MemberGetSet = 37uy
    let [<Literal>] MemberOpen = 38uy
    let [<Literal>] ReprDelegate = 39uy

    // Expressions (40..105)
    let [<Literal>] ExprIdent = 40uy
    let [<Literal>] ExprLongIdent = 41uy
    let [<Literal>] ExprConst = 42uy
    let [<Literal>] ExprParen = 43uy
    let [<Literal>] ExprApp = 44uy
    let [<Literal>] ExprInfix = 45uy
    let [<Literal>] ExprPrefix = 46uy
    let [<Literal>] ExprTuple = 47uy
    let [<Literal>] ExprLetOrUse = 48uy
    let [<Literal>] ExprSeq = 49uy
    let [<Literal>] ExprIf = 50uy
    let [<Literal>] ExprMatch = 51uy
    let [<Literal>] ExprMatchClause = 52uy
    let [<Literal>] ExprLambda = 53uy
    let [<Literal>] ExprMatchLambda = 54uy
    let [<Literal>] ExprTyped = 55uy
    let [<Literal>] ExprRecord = 56uy
    let [<Literal>] ExprRecordField = 57uy
    let [<Literal>] ExprAnonRecd = 58uy
    let [<Literal>] ExprList = 59uy
    let [<Literal>] ExprArray = 60uy
    let [<Literal>] ExprListComp = 61uy
    let [<Literal>] ExprArrayComp = 62uy
    let [<Literal>] ExprCompExpr = 63uy
    let [<Literal>] ExprFor = 64uy
    let [<Literal>] ExprForEach = 65uy
    let [<Literal>] ExprWhile = 66uy
    let [<Literal>] ExprTryWith = 67uy
    let [<Literal>] ExprTryFinally = 68uy
    let [<Literal>] ExprDotGet = 69uy
    let [<Literal>] ExprDotSet = 70uy
    let [<Literal>] ExprLongIdentSet = 71uy
    let [<Literal>] ExprSet = 72uy
    let [<Literal>] ExprIndexGet = 73uy
    let [<Literal>] ExprIndexSet = 74uy
    let [<Literal>] ExprIndexRange = 75uy
    let [<Literal>] ExprIndexFromEnd = 76uy
    let [<Literal>] ExprTypeApp = 77uy
    let [<Literal>] ExprNew = 78uy
    let [<Literal>] ExprObjExpr = 79uy
    let [<Literal>] ExprDo = 80uy
    let [<Literal>] ExprDoBang = 81uy
    let [<Literal>] ExprAssert = 82uy
    let [<Literal>] ExprLazy = 83uy
    let [<Literal>] ExprEager = 84uy
    let [<Literal>] ExprYieldOrReturn = 85uy
    let [<Literal>] ExprYieldOrReturnFrom = 86uy
    let [<Literal>] ExprQuote = 87uy
    let [<Literal>] ExprUpcast = 88uy
    let [<Literal>] ExprDowncast = 89uy
    let [<Literal>] ExprInferredUpcast = 90uy
    let [<Literal>] ExprInferredDowncast = 91uy
    let [<Literal>] ExprTypeTest = 92uy
    let [<Literal>] ExprAddressOf = 93uy
    let [<Literal>] ExprNull = 94uy
    let [<Literal>] ExprInterpString = 95uy
    let [<Literal>] ExprDotLambda = 96uy
    let [<Literal>] ExprFixed = 97uy
    let [<Literal>] ExprJoinIn = 98uy
    let [<Literal>] ExprLetBang = 99uy
    let [<Literal>] ExprMatchBang = 100uy
    let [<Literal>] ExprWhileBang = 101uy
    let [<Literal>] ExprAndBang = 102uy
    let [<Literal>] ExprUnit = 103uy
    let [<Literal>] ExprBool = 104uy
    let [<Literal>] ExprConstMeasure = 105uy

    // Patterns (110..135)
    let [<Literal>] PatWild = 110uy
    let [<Literal>] PatNamed = 111uy
    let [<Literal>] PatLongIdent = 112uy
    let [<Literal>] PatConst = 113uy
    let [<Literal>] PatParen = 114uy
    let [<Literal>] PatTyped = 115uy
    let [<Literal>] PatTuple = 116uy
    let [<Literal>] PatOr = 117uy
    let [<Literal>] PatAnds = 118uy
    let [<Literal>] PatAs = 119uy
    let [<Literal>] PatCons = 120uy
    let [<Literal>] PatList = 121uy
    let [<Literal>] PatArray = 122uy
    let [<Literal>] PatRecord = 123uy
    let [<Literal>] PatRecordField = 124uy
    let [<Literal>] PatAttrib = 125uy
    let [<Literal>] PatNull = 126uy
    let [<Literal>] PatOptionalVal = 127uy
    let [<Literal>] PatIsInst = 128uy
    let [<Literal>] PatQuoteExpr = 129uy
    let [<Literal>] PatUnit = 130uy

    // Types (140..169)
    let [<Literal>] TypeLongIdent = 140uy
    let [<Literal>] TypeApp = 141uy
    let [<Literal>] TypeLongIdentApp = 142uy
    let [<Literal>] TypeFun = 143uy
    let [<Literal>] TypeTuple = 144uy
    let [<Literal>] TypeArray = 145uy
    let [<Literal>] TypeParen = 146uy
    let [<Literal>] TypeVar = 147uy
    let [<Literal>] TypeAnon = 148uy
    let [<Literal>] TypeAnonRecd = 149uy
    let [<Literal>] TypeMeasurePower = 150uy
    let [<Literal>] TypeMeasureDivide = 151uy
    let [<Literal>] TypeStaticConst = 152uy
    let [<Literal>] TypeWithConstraints = 153uy
    let [<Literal>] TypeHashConstraint = 154uy
    let [<Literal>] TypeWithNull = 155uy
    let [<Literal>] TypeOr = 156uy
    let [<Literal>] TypeIntersection = 157uy
    let [<Literal>] TypeSigParam = 158uy
    let [<Literal>] TypeConstraint = 159uy
    let [<Literal>] TypeMeasureProd = 160uy

    // Signature File Decls (170..179)
    let [<Literal>] SigFile = 170uy
    let [<Literal>] SigModule = 171uy
    let [<Literal>] SigVal = 172uy
    let [<Literal>] SigTypes = 173uy
    let [<Literal>] SigOpen = 174uy
    let [<Literal>] SigNestedModule = 175uy
    let [<Literal>] SigException = 176uy
    let [<Literal>] SigModuleAbbrev = 177uy

    // Erasable Contracts (RFC 0004, 180..189)
    let [<Literal>] ExprRequire = 180uy
    let [<Literal>] ExprEnsure = 181uy
    let [<Literal>] ExprProve = 182uy
    let [<Literal>] ExprCheck = 183uy
    let [<Literal>] ExprInvariant = 184uy
    let [<Literal>] ExprDecreases = 185uy

/// Binary operator precedence table (1..10; 0 = not an infix binary operator).
/// Directly extracted from proved ClefArenaPlan.tok_prec_level and ClefArenaPlan.clef_tier_assocs.
module Precedence =
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline prec (kind: byte) : int = int precTable.[int kind]

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline isRightAssoc (tier: int) : bool = tierRightAssoc.[tier]

/// CCS-aligned syntax diagnostic codes (zero allocation on valid files).
module DiagCode =
    let [<Literal>] UnexpectedToken     = 10   // CCS0010: Unexpected token
    let [<Literal>] OffsideIndentation  = 58   // CCS0058: Possible incorrect indentation / offside
    let [<Literal>] UnclosedComment     = 516  // Unterminated block comment (* ... *)
    let [<Literal>] UnclosedString      = 518  // Unterminated string/char literal
    let [<Literal>] UnmatchedDelimiter  = 583  // Unmatched '(', '[', '{', 'end', etc.
    let [<Literal>] IncompleteConstruct = 588  // Incomplete binding / block / expression
    let [<Literal>] TightApplication    = 597  // CCS0597: Successive arguments should be separated by spaces or tupled
    let [<Literal>] InvalidToken        = 1161 // Unrecognized lexical token

/// Compact 16-byte diagnostic record (4 x int32). Allocated only when errors occur.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type Diag =
    val Code: int
    val StartTok: int
    val EndTok: int
    val ExpectedKind: int
    new(code, startTok, endTok, expectedKind) =
        { Code = code; StartTok = startTok; EndTok = endTok; ExpectedKind = expectedKind }

/// Compact arena parse output. Zero per-node GC allocations.
[<Struct>]
type ParseArena =
    val Source: byte[]
    val Tokens: Tok[]
    val TokenCount: int
    val LineStarts: int[]
    val LineCount: int
    val Nodes: Node[]
    val NodeCount: int
    val Extra: int[]
    val ExtraCount: int
    val Root: int
    val Ok: bool
    val ErrorToken: int
    val Diagnostics: Diag[]
    val DiagCount: int
    new(source, tokens, tokenCount, lineStarts, lineCount, nodes, nodeCount, extra, extraCount, root, ok, errorToken, diagnostics, diagCount) =
        { Source = source
          Tokens = tokens
          TokenCount = tokenCount
          LineStarts = lineStarts
          LineCount = lineCount
          Nodes = nodes
          NodeCount = nodeCount
          Extra = extra
          ExtraCount = extraCount
          Root = root
          Ok = ok
          ErrorToken = errorToken
          Diagnostics = diagnostics
          DiagCount = diagCount }

    /// Total live arena bytes occupied (Tokens + LineStarts + Nodes + Extra).
    member this.LiveBytes : int =
        this.TokenCount * 8 + this.LineCount * 4 + this.NodeCount * 16 + this.ExtraCount * 4

    /// Compute 1-based line and 0-based column for any byte offset via binary search over LineStarts.
    member this.LineCol(byteOffset: int) : struct (int * int) =
        let mutable lo = 0
        let mutable hi = this.LineCount - 1
        while lo < hi do
            let mid = (lo + hi + 1) >>> 1
            if this.LineStarts.[mid] <= byteOffset then lo <- mid else hi <- mid - 1
        struct (lo + 1, byteOffset - this.LineStarts.[lo])

    /// Zero-copy UTF-8 span of token `tokIdx`.
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.TokenSpan(tokIdx: int) : ReadOnlySpan<byte> =
        let t = this.Tokens.[tokIdx]
        ReadOnlySpan<byte>(this.Source, t.Start, t.Length)

    /// Materialize string for a token (only used for verification/diagnostics, never on parse hot path).
    member this.TokenText(tokIdx: int) : string =
        let t = this.Tokens.[tokIdx]
        Text.Encoding.UTF8.GetString(this.Source, t.Start, t.Length)
