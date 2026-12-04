module ClefArena.ArenaCursor

open System
open System.Runtime.CompilerServices
open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds

/// Source span computed lazily on demand from a ParseArena (1-based line, 0-based column — matching Clef/CCS).
[<Struct>]
type ArenaSpan =
    val StartLine: int
    val StartCol: int
    val EndLine: int
    val EndCol: int
    new(startLine, startCol, endLine, endCol) =
        { StartLine = startLine; StartCol = startCol; EndLine = endLine; EndCol = endCol }

/// Zero-allocation struct enumerator over the direct child NodeIds of any NodeCursor.
/// Uses the Rocq-extracted `childLayoutTable` so every NodeKind enumerates its exact structural children.
[<Struct>]
type ChildEnumerator =
    val private Arena: ParseArena
    val private Layout: byte
    val private Left: int
    val private Right: int
    val private Index: int
    val private CurrentId: int
    new(arena, layout, left, right) =
        { Arena = arena; Layout = layout; Left = left; Right = right; Index = -1; CurrentId = -1 }
    member inline this.Current : int = this.CurrentId

/// Zero-allocation mutable struct cursor enumerator (C#/F# `for` / `while` loop compatible, 0 bytes allocated!).
[<Struct>]
type ChildrenCursor =
    val private arena: ParseArena
    val private mode: byte // 0=none, 1=left, 2=right, 3=both, 4=slice
    val private a0: int
    val private a1: int
    val mutable private pos: int
    val mutable private cur: int
    internal new(arena: ParseArena, mode: byte, a0: int, a1: int) =
        { arena = arena; mode = mode; a0 = a0; a1 = a1; pos = 0; cur = -1 }

    member inline this.Current : int = this.cur

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.MoveNext() : bool =
        match this.mode with
        | 0uy -> false
        | 1uy ->
            if this.pos = 0 && this.a0 >= 0 then
                this.pos <- 1
                this.cur <- this.a0
                true
            else false
        | 2uy ->
            if this.pos = 0 && this.a1 >= 0 then
                this.pos <- 1
                this.cur <- this.a1
                true
            else false
        | 3uy ->
            if this.pos = 0 then
                if this.a0 >= 0 then
                    this.pos <- 1
                    this.cur <- this.a0
                    true
                elif this.a1 >= 0 then
                    this.pos <- 2
                    this.cur <- this.a1
                    true
                else
                    this.pos <- 2
                    false
            elif this.pos = 1 then
                this.pos <- 2
                if this.a1 >= 0 then
                    this.cur <- this.a1
                    true
                else false
            else false
        | _ ->
            // Slice mode: a0 = start in Extra[], a1 = endExclusive in Extra[]
            let mutable found = false
            while not found && this.a0 + this.pos < this.a1 do
                let v = this.arena.Extra.[this.a0 + this.pos]
                this.pos <- this.pos + 1
                if v >= 0 then
                    this.cur <- v
                    found <- true
            found

/// Zero-allocation struct cursor over a single node in a ParseArena.
/// Used by Fidelity.PHG consumers, custom front-ends, formatters, and the optional ClefArena.CcsAdapter.
[<Struct>]
type NodeCursor =
    val Arena: ParseArena
    val NodeId: int
    new(arena: ParseArena, nodeId: int) =
        { Arena = arena; NodeId = nodeId }

    member inline this.IsValid : bool =
        this.NodeId >= 0 && this.NodeId < this.Arena.NodeCount

    member inline this.RawNode : Node = this.Arena.Nodes.[this.NodeId]

    member inline this.Kind : byte =
        byte (this.Arena.Nodes.[this.NodeId].Header &&& 0xFF)

    member inline this.Flags : byte =
        byte ((this.Arena.Nodes.[this.NodeId].Header >>> 8) &&& 0xFF)

    member inline this.Aux : int =
        this.Arena.Nodes.[this.NodeId].Header >>> 16

    member inline this.TokenIdx : int =
        this.Arena.Nodes.[this.NodeId].Token

    member inline this.Left : int =
        this.Arena.Nodes.[this.NodeId].Left

    member inline this.Right : int =
        this.Arena.Nodes.[this.NodeId].Right

    /// Zero-copy UTF-8 span of this node's primary token.
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.TokenSpan() : ReadOnlySpan<byte> =
        let t = this.Arena.Nodes.[this.NodeId].Token
        if t >= 0 && t < this.Arena.TokenCount then this.Arena.TokenSpan(t)
        else ReadOnlySpan<byte>.Empty

    /// Materialize primary token text as a string (allocates only when explicitly called).
    member this.TokenText() : string =
        let t = this.Arena.Nodes.[this.NodeId].Token
        if t >= 0 && t < this.Arena.TokenCount then this.Arena.TokenText(t)
        else ""

    /// Direct child NodeCursor for Left / Right fields.
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.LeftCursor() : NodeCursor =
        NodeCursor(this.Arena, this.Arena.Nodes.[this.NodeId].Left)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.RightCursor() : NodeCursor =
        NodeCursor(this.Arena, this.Arena.Nodes.[this.NodeId].Right)

    /// Direct Extra[] element access for N-ary nodes.
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.ExtraAt(index: int) : int =
        this.Arena.Extra.[this.Arena.Nodes.[this.NodeId].Left + index]

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.ExtraCursorAt(index: int) : NodeCursor =
        NodeCursor(this.Arena, this.Arena.Extra.[this.Arena.Nodes.[this.NodeId].Left + index])

    /// Zero-allocation struct enumerator over all structural child NodeIds (Rocq childLayoutTable driven).
    member this.Children() : ChildrenCursor =
        let n = this.Arena.Nodes.[this.NodeId]
        let k = byte (n.Header &&& 0xFF)
        let fl = byte ((n.Header >>> 8) &&& 0xFF)
        match childLayoutTable.[int k] with
        | 0uy -> ChildrenCursor(this.Arena, 0uy, 0, 0)
        | 1uy -> ChildrenCursor(this.Arena, 1uy, n.Left, -1)
        | 2uy -> ChildrenCursor(this.Arena, 2uy, -1, n.Right)
        | 3uy ->
            if k = NodeKind.ExprIndexRange && fl = 1uy && n.Left >= 0 then
                ChildrenCursor(this.Arena, 4uy, n.Left, n.Left + n.Right)
            else
                ChildrenCursor(this.Arena, 3uy, n.Left, n.Right)
        | 4uy ->
            if n.Left >= 0 then ChildrenCursor(this.Arena, 4uy, n.Left, n.Left + n.Right)
            else ChildrenCursor(this.Arena, 0uy, 0, 0)
        | 5uy ->
            if n.Left >= 0 && n.Right > 1 then ChildrenCursor(this.Arena, 4uy, n.Left + 1, n.Left + n.Right)
            else ChildrenCursor(this.Arena, 0uy, 0, 0)
        | _ ->
            if k = NodeKind.PatLongIdent then
                if (fl = 1uy || fl = 2uy) && n.Left >= 0 then ChildrenCursor(this.Arena, 4uy, n.Left, n.Left + n.Right)
                else ChildrenCursor(this.Arena, 0uy, 0, 0)
            elif k = NodeKind.TypeParen then
                if fl = 1uy && n.Left >= 0 then ChildrenCursor(this.Arena, 4uy, n.Left, n.Left + n.Right)
                else ChildrenCursor(this.Arena, 1uy, n.Left, -1)
            elif k = NodeKind.ValDecl then
                if (fl &&& 128uy) <> 0uy && n.Left >= 0 then ChildrenCursor(this.Arena, 4uy, n.Left, n.Left + n.Right)
                else ChildrenCursor(this.Arena, 3uy, n.Left, n.Right)
            elif k = NodeKind.PatConst then
                if fl = 0uy && n.Right >= 0 then ChildrenCursor(this.Arena, 2uy, -1, n.Right)
                else ChildrenCursor(this.Arena, 0uy, 0, 0)
            else
                ChildrenCursor(this.Arena, 0uy, 0, 0)

    /// Compute exact `(StartByte, EndByte)` covering this node and its entire subtree iteratively (zero stack-overflow risk).
    member this.ByteExtent() : struct (int * int) =
        let a = this.Arena
        let mutable minByte = Int32.MaxValue
        let mutable maxByte = 0

        let inline includeTok (tIdx: int) =
            if tIdx >= 0 && tIdx < a.TokenCount then
                let tok = a.Tokens.[tIdx]
                if tok.Start < minByte then minByte <- tok.Start
                let e = tok.End
                if e > maxByte then maxByte <- e

        let stack = ResizeArray<int>(32)
        if this.NodeId >= 0 && this.NodeId < a.NodeCount then
            stack.Add(this.NodeId)
        while stack.Count > 0 do
            let nid = stack.[stack.Count - 1]
            stack.RemoveAt(stack.Count - 1)
            let n = a.Nodes.[nid]
            includeTok n.Token
            let k = byte (n.Header &&& 0xFF)
            let fl = byte ((n.Header >>> 8) &&& 0xFF)
            if k = NodeKind.ExprLongIdent || k = NodeKind.TypeLongIdent || k = NodeKind.Open ||
               k = NodeKind.MemberOpen || k = NodeKind.SigOpen || (k = NodeKind.PatLongIdent && fl = 0uy) then
                if n.Left >= 0 then
                    for j = 0 to n.Right - 1 do
                        includeTok a.Extra.[n.Left + j]
            elif k = NodeKind.ExprDotGet then
                includeTok n.Right
            let mutable ch = NodeCursor(a, nid).Children()
            while ch.MoveNext() do
                stack.Add(ch.Current)

        if minByte = Int32.MaxValue then struct (0, 0)
        else struct (minByte, maxByte)

    /// Compute exact 1-based line, 0-based column span for this node's full subtree.
    member this.Span() : ArenaSpan =
        let struct (sByte, eByte) = this.ByteExtent()
        let struct (sl, sc) = this.Arena.LineCol(sByte)
        let struct (el, ec) = this.Arena.LineCol(eByte)
        ArenaSpan(sl, sc, el, ec)

/// Create a NodeCursor pointing at the root of `arena`.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let rootCursor (arena: ParseArena) : NodeCursor =
    NodeCursor(arena, arena.Root)

/// Count total reachable AST nodes via iterative zero-stack-overflow NodeCursor traversal (zero heap alloc with TLS stack).
[<AbstractClass; Sealed>]
type private CursorStackTls =
    [<ThreadStatic; DefaultValue>]
    static val mutable private buf : int[]
    static member Rent() : int[] =
        let b = CursorStackTls.buf
        if not (Object.ReferenceEquals(b, null)) then b
        else
            let arr = GC.AllocateUninitializedArray<int> 512
            CursorStackTls.buf <- arr
            arr
    static member Update(arr: int[]) = CursorStackTls.buf <- arr

let countSubtreeNodes (cursor: NodeCursor) : int =
    if not cursor.IsValid then 0
    else
        let a = cursor.Arena
        let mutable stack = CursorStackTls.Rent()
        let mutable sp = 1
        stack.[0] <- cursor.NodeId
        let mutable total = 0
        while sp > 0 do
            sp <- sp - 1
            let nid = stack.[sp]
            total <- total + 1
            let mutable ch = NodeCursor(a, nid).Children()
            while ch.MoveNext() do
                if sp >= stack.Length then
                    let next = GC.AllocateUninitializedArray<int>(stack.Length * 2)
                    Array.Copy(stack, 0, next, 0, sp)
                    stack <- next
                    CursorStackTls.Update(next)
                stack.[sp] <- ch.Current
                sp <- sp + 1
        total
