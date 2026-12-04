module ClefArena.SimdStage1

open System
open System.Numerics
open System.Runtime.CompilerServices
open System.Runtime.Intrinsics

/// Output of the AVX2 Stage-1 structural pre-scanner.
[<Struct>]
type Stage1Index =
    val LineStarts: int[]
    val LineCount: int
    val SafeDeclStarts: int[]
    val SafeDeclCount: int
    val HasHashDirective: bool
    val CleanEof: bool
    new(lineStarts, lineCount, safeDeclStarts, safeDeclCount, hasHashDirective, cleanEof) =
        { LineStarts = lineStarts
          LineCount = lineCount
          SafeDeclStarts = safeDeclStarts
          SafeDeclCount = safeDeclCount
          HasHashDirective = hasHashDirective
          CleanEof = cleanEof }

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isSpaceOrTab (b: byte) = b = ' 'B || b = '\t'B || b = '\r'B

/// Check if `src[pos..]` begins with a safe column-0 top-level declaration starter keyword
/// (`let `, `type `, `open `, `exception `, `val `, or `[<` attribute before a decl).
/// Excludes `module ` and `namespace ` headers so the first chunk split never cuts across a module header.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private isCol0DeclStarter (src: byte[]) (pos: int) (len: int) : bool =
    if pos + 3 >= len then false
    else
        let b0 = src.[pos]
        match b0 with
        | 'l'B ->
            src.[pos + 1] = 'e'B && src.[pos + 2] = 't'B &&
            (isSpaceOrTab src.[pos + 3] || src.[pos + 3] = '\n'B)
        | 't'B ->
            pos + 4 < len && src.[pos + 1] = 'y'B && src.[pos + 2] = 'p'B && src.[pos + 3] = 'e'B &&
            (isSpaceOrTab src.[pos + 4] || src.[pos + 4] = '\n'B)
        | 'o'B ->
            pos + 4 < len && src.[pos + 1] = 'p'B && src.[pos + 2] = 'e'B && src.[pos + 3] = 'n'B &&
            (isSpaceOrTab src.[pos + 4] || src.[pos + 4] = '\n'B)
        | 'v'B ->
            src.[pos + 1] = 'a'B && src.[pos + 2] = 'l'B &&
            (isSpaceOrTab src.[pos + 3] || src.[pos + 3] = '\n'B)
        | 'e'B ->
            pos + 9 < len &&
            src.[pos + 1] = 'x'B && src.[pos + 2] = 'c'B && src.[pos + 3] = 'e'B &&
            src.[pos + 4] = 'p'B && src.[pos + 5] = 't'B && src.[pos + 6] = 'i'B &&
            src.[pos + 7] = 'o'B && src.[pos + 8] = 'n'B && isSpaceOrTab src.[pos + 9]
        | _ -> false

/// Pure AVX2 Vector256<byte> newline indexer: finds every line-start byte offset at memory bandwidth.
let scanNewlinesSimd (src: byte[]) : int[] * int =
    let len = src.Length
    let mutable lines = GC.AllocateUninitializedArray<int>(max 4 (len / 32 + 4))
    let mutable count = 1
    lines.[0] <- if len >= 3 && src.[0] = 0xEFuy && src.[1] = 0xBBuy && src.[2] = 0xBFuy then 3 else 0

    let mutable i = lines.[0]
    if Vector256.IsHardwareAccelerated && len - i >= 32 then
        let vLf = Vector256.Create(byte '\n')
        let span = ReadOnlySpan<byte>(src)
        let limit = len - 32
        while i <= limit do
            let chunk = Vector256.Create<byte>(span.Slice(i, 32))
            let mutable mask = Vector256.Equals(chunk, vLf).ExtractMostSignificantBits()
            while mask <> 0u do
                let tz = BitOperations.TrailingZeroCount(mask)
                if count >= lines.Length then
                    let next = GC.AllocateUninitializedArray<int>(lines.Length * 2)
                    Array.Copy(lines, 0, next, 0, count)
                    lines <- next
                lines.[count] <- i + tz + 1
                count <- count + 1
                mask <- mask &&& (mask - 1u)
            i <- i + 32

    while i < len do
        if src.[i] = '\n'B then
            if count >= lines.Length then
                let next = GC.AllocateUninitializedArray<int>(lines.Length * 2)
                Array.Copy(lines, 0, next, 0, count)
                lines <- next
            lines.[count] <- i + 1
            count <- count + 1
        i <- i + 1
    lines, count

/// AVX2 Stage-1 structural scanner: finds every line start and every lexer-clean column-0 top-level
/// declaration boundary (`let`, `type`, `open`, `val`, `exception`) outside strings and nested comments.
/// Guarantees that every returned `SafeDeclStarts.[k]` starts at column 0 with `commentDepth = 0`
/// and outside any string/comment/attribute block — safe for parallel chunked parsing!
let scanStructuralIndex (src: byte[]) : Stage1Index =
    let len = src.Length
    let mutable lines = GC.AllocateUninitializedArray<int>(max 4 (len / 32 + 4))
    let mutable lineCount = 1
    let mutable decls = GC.AllocateUninitializedArray<int>(max 8 (len / 256 + 4))
    let mutable declCount = 0

    let bomOff = if len >= 3 && src.[0] = 0xEFuy && src.[1] = 0xBBuy && src.[2] = 0xBFuy then 3 else 0
    lines.[0] <- bomOff

    let mutable commentDepth = 0
    let mutable inLineComment = false
    let mutable inString = false
    let mutable inVerbatim = false
    let mutable inTriple = false
    let mutable inChar = false
    let mutable hasHashDir = false
    let mutable atLineStart = true
    let mutable prevWasAttr = false

    let inline addLine (off: int) =
        if lineCount >= lines.Length then
            let next = GC.AllocateUninitializedArray<int>(lines.Length * 2)
            Array.Copy(lines, 0, next, 0, lineCount)
            lines <- next
        lines.[lineCount] <- off
        lineCount <- lineCount + 1

    let inline addDecl (off: int) =
        if declCount >= decls.Length then
            let next = GC.AllocateUninitializedArray<int>(decls.Length * 2)
            Array.Copy(decls, 0, next, 0, declCount)
            decls <- next
        decls.[declCount] <- off
        declCount <- declCount + 1

    let mutable i = bomOff
    let vLf = Vector256.Create(byte '\n')
    let vQuote = Vector256.Create(byte '"')
    let vApos = Vector256.Create(byte '\'')
    let vLParen = Vector256.Create(byte '(')
    let vStar = Vector256.Create(byte '*')
    let vSlash = Vector256.Create(byte '/')
    let vHash = Vector256.Create(byte '#')
    let vBSlash = Vector256.Create(byte '\\')
    let vAt = Vector256.Create(byte '@')

    let span = ReadOnlySpan<byte>(src)

    while i < len do
        // Fast AVX2 skip when in normal code (or line comment) over 32-byte blocks containing no delimiters
        let mutable advancedBySimd = false
        if Vector256.IsHardwareAccelerated && not inString && not inTriple && not inChar && not atLineStart && i + 32 <= len then
            let chunk = Vector256.Create<byte>(span.Slice(i, 32))
            let hit =
                if inLineComment then
                    Vector256.Equals(chunk, vLf)
                elif commentDepth > 0 then
                    Vector256.Equals(chunk, vLf) ||| Vector256.Equals(chunk, vLParen) ||| Vector256.Equals(chunk, vStar)
                else
                    Vector256.Equals(chunk, vLf) ||| Vector256.Equals(chunk, vQuote) |||
                    Vector256.Equals(chunk, vApos) ||| Vector256.Equals(chunk, vLParen) |||
                    Vector256.Equals(chunk, vSlash) ||| Vector256.Equals(chunk, vHash) |||
                    Vector256.Equals(chunk, vBSlash) ||| Vector256.Equals(chunk, vAt)
            let mask = hit.ExtractMostSignificantBits()
            if mask = 0u then
                i <- i + 32
                advancedBySimd <- true
            else
                let tz = BitOperations.TrailingZeroCount(mask)
                if tz > 0 then
                    i <- i + tz
                    advancedBySimd <- true
        if not advancedBySimd then
            let b = src.[i]
            if b = '\n'B then
                inLineComment <- false
                inChar <- false
                addLine (i + 1)
                atLineStart <- true
                i <- i + 1
            elif atLineStart then
                atLineStart <- false
                if commentDepth = 0 && not inString && not inTriple && not inChar then
                    if b = '#'B then
                        hasHashDir <- true
                        i <- i + 1
                    elif b = '['B && i + 1 < len && src.[i + 1] = '<'B then
                        // Attribute directly preceding next declaration — do not split between `[<...>]` and `let`/`type`!
                        prevWasAttr <- true
                        i <- i + 2
                    elif isCol0DeclStarter src i len then
                        if not prevWasAttr then
                            addDecl i
                        prevWasAttr <- false
                        i <- i + 1
                    else
                        if b <> '/'B && b <> ' 'B && b <> '\t'B && b <> '\r'B then
                            prevWasAttr <- false
                        // Fall through to process this byte normally without advancing twice
                        if b = '/'B && i + 1 < len && src.[i + 1] = '/'B then
                            inLineComment <- true; i <- i + 2
                        elif b = '('B && i + 1 < len && src.[i + 1] = '*'B && (i + 2 >= len || src.[i + 2] <> ')'B) then
                            commentDepth <- commentDepth + 1; i <- i + 2
                        elif b = '"'B then
                            if i + 2 < len && src.[i + 1] = '"'B && src.[i + 2] = '"'B then
                                inTriple <- true; i <- i + 3
                            else
                                inString <- true; inVerbatim <- false; i <- i + 1
                        else
                            i <- i + 1
                else
                    // Inside comment or multiline string at start of line
                    if commentDepth > 0 then
                        if b = '('B && i + 1 < len && src.[i + 1] = '*'B && (i + 2 >= len || src.[i + 2] <> ')'B) then
                            commentDepth <- commentDepth + 1; i <- i + 2
                        elif b = '*'B && i + 1 < len && src.[i + 1] = ')'B then
                            commentDepth <- commentDepth - 1; i <- i + 2
                        else i <- i + 1
                    elif inTriple then
                        if b = '"'B && i + 2 < len && src.[i + 1] = '"'B && src.[i + 2] = '"'B then
                            inTriple <- false; i <- i + 3
                        else i <- i + 1
                    elif inString then
                        if not inVerbatim && b = '\\'B && i + 1 < len then i <- i + 2
                        elif inVerbatim && b = '"'B && i + 1 < len && src.[i + 1] = '"'B then i <- i + 2
                        elif b = '"'B then inString <- false; inVerbatim <- false; i <- i + 1
                        else i <- i + 1
                    else
                        i <- i + 1
            elif inLineComment then
                i <- i + 1
            elif commentDepth > 0 then
                if b = '('B && i + 1 < len && src.[i + 1] = '*'B && (i + 2 >= len || src.[i + 2] <> ')'B) then
                    commentDepth <- commentDepth + 1; i <- i + 2
                elif b = '*'B && i + 1 < len && src.[i + 1] = ')'B then
                    commentDepth <- commentDepth - 1; i <- i + 2
                else
                    i <- i + 1
            elif inTriple then
                if b = '"'B && i + 2 < len && src.[i + 1] = '"'B && src.[i + 2] = '"'B then
                    inTriple <- false; i <- i + 3
                else
                    i <- i + 1
            elif inString then
                if not inVerbatim && b = '\\'B && i + 1 < len then
                    i <- i + 2
                elif inVerbatim && b = '"'B && i + 1 < len && src.[i + 1] = '"'B then
                    i <- i + 2
                elif b = '"'B then
                    inString <- false; inVerbatim <- false; i <- i + 1
                else
                    i <- i + 1
            elif inChar then
                if b = '\\'B && i + 1 < len then i <- i + 2
                elif b = '\''B then inChar <- false; i <- i + 1
                else i <- i + 1
            else
                if b = '/'B && i + 1 < len && src.[i + 1] = '/'B then
                    inLineComment <- true; i <- i + 2
                elif b = '('B && i + 1 < len && src.[i + 1] = '*'B && (i + 2 >= len || src.[i + 2] <> ')'B) then
                    commentDepth <- commentDepth + 1; i <- i + 2
                elif b = '@'B && i + 1 < len && src.[i + 1] = '"'B then
                    inString <- true; inVerbatim <- true; i <- i + 2
                elif b = '"'B then
                    if i + 2 < len && src.[i + 1] = '"'B && src.[i + 2] = '"'B then
                        inTriple <- true; i <- i + 3
                    else
                        inString <- true; inVerbatim <- false; i <- i + 1
                elif b = '\''B then
                    // Distinguish char literal `'a'` / `'\n'` from generic type variable `'a` or identifier suffix `x'`
                    if i + 2 < len && src.[i + 1] <> '\''B && src.[i + 2] = '\''B then
                        i <- i + 3
                    elif i + 3 < len && src.[i + 1] = '\\'B then
                        inChar <- true; i <- i + 2
                    else
                        i <- i + 1
                elif b = '#'B then
                    // Check if preceded only by spaces on the line
                    let mutable p = i - 1
                    while p >= 0 && (src.[p] = ' 'B || src.[p] = '\t'B) do p <- p - 1
                    if p < 0 || src.[p] = '\n'B then hasHashDir <- true
                    i <- i + 1
                else
                    i <- i + 1

    let cleanEof = commentDepth = 0 && not inString && not inTriple && not inChar
    Stage1Index(lines, lineCount, decls, declCount, hasHashDir, cleanEof)

// ============================================================================
// AVX2 Vector256<byte> Lexer Hot-Path Accelerators (32 bytes / instruction)
// ============================================================================

/// Skip contiguous ASCII space (' ') and tab ('\t') runs 32 bytes at a time via AVX2.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let skipSpacesTabsSimd (src: byte[]) (startPos: int) (len: int) : int =
    let mutable p = startPos
    if Vector256.IsHardwareAccelerated && len - p >= 32 then
        let vSp = Vector256.Create(byte ' ')
        let vTb = Vector256.Create(byte '\t')
        let span = ReadOnlySpan<byte>(src)
        let limit = len - 32
        let mutable cont = true
        while cont && p <= limit do
            let chunk = Vector256.Create<byte>(span.Slice(p, 32))
            let isWs = Vector256.Equals(chunk, vSp) ||| Vector256.Equals(chunk, vTb)
            let mask = isWs.ExtractMostSignificantBits()
            if mask = 0xFFFFFFFFu then
                p <- p + 32
            else
                p <- p + BitOperations.TrailingZeroCount(~~~mask)
                cont <- false
    while p < len && (src.[p] = ' 'B || src.[p] = '\t'B) do
        p <- p + 1
    p

/// Scan forward inside a `(* ... *)` block comment 32 bytes at a time, stopping at the first '\n', '(', '*', or '"'.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let scanBlockCommentSimd (src: byte[]) (startPos: int) (len: int) : int =
    let mutable p = startPos
    if Vector256.IsHardwareAccelerated && len - p >= 32 then
        let vLf = Vector256.Create(byte '\n')
        let vLP = Vector256.Create(byte '(')
        let vSt = Vector256.Create(byte '*')
        let vQt = Vector256.Create(byte '"')
        let span = ReadOnlySpan<byte>(src)
        let limit = len - 32
        let mutable cont = true
        while cont && p <= limit do
            let chunk = Vector256.Create<byte>(span.Slice(p, 32))
            let hit =
                Vector256.Equals(chunk, vLf) ||| Vector256.Equals(chunk, vLP) |||
                Vector256.Equals(chunk, vSt) ||| Vector256.Equals(chunk, vQt)
            let mask = hit.ExtractMostSignificantBits()
            if mask = 0u then
                p <- p + 32
            else
                p <- p + BitOperations.TrailingZeroCount(mask)
                cont <- false
    p

/// Scan forward inside triple-quoted `"""..."""` or verbatim `@"..."` strings 32 bytes at a time, stopping at '"' or '\n'.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let scanQuoteOrNewlineSimd (src: byte[]) (startPos: int) (len: int) : int =
    let mutable p = startPos
    if Vector256.IsHardwareAccelerated && len - p >= 32 then
        let vLf = Vector256.Create(byte '\n')
        let vQt = Vector256.Create(byte '"')
        let span = ReadOnlySpan<byte>(src)
        let limit = len - 32
        let mutable cont = true
        while cont && p <= limit do
            let chunk = Vector256.Create<byte>(span.Slice(p, 32))
            let hit = Vector256.Equals(chunk, vQt) ||| Vector256.Equals(chunk, vLf)
            let mask = hit.ExtractMostSignificantBits()
            if mask = 0u then
                p <- p + 32
            else
                p <- p + BitOperations.TrailingZeroCount(mask)
                cont <- false
    p
