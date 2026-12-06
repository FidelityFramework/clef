module ClefCompilerService.SaturationPasses

open System
open System.Runtime.CompilerServices
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgCsrGraph
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker

/// Zero-allocation UTF-8 integer literal parser (supports decimal, 0x hex, 0b binary, '_' separators, Clef suffixes).
let private tryParseInt64Utf8 (src: byte[]) (start: int) (len: int) (value: outref<int64>) : bool =
    if len <= 0 || start < 0 || start + len > src.Length then
        value <- 0L
        false
    else
        // Strip Clef integer type suffixes (y, uy, s, us, u, l, ul, L, UL, n, un, I)
        let mutable endIdx = start + len
        while endIdx > start && (
            let c = src.[endIdx - 1]
            c = 'y'B || c = 'u'B || c = 'U'B || c = 's'B || c = 'l'B || c = 'L'B || c = 'n'B || c = 'I'B) do
            endIdx <- endIdx - 1
        if endIdx <= start then
            value <- 0L
            false
        else
            let mutable i = start
            let mutable rad = 10L
            if endIdx - i >= 2 && src.[i] = '0'B then
                let c1 = src.[i + 1]
                if c1 = 'x'B || c1 = 'X'B then rad <- 16L; i <- i + 2
                elif c1 = 'b'B || c1 = 'B'B then rad <- 2L; i <- i + 2
                elif c1 = 'o'B || c1 = 'O'B then rad <- 8L; i <- i + 2
            let mutable acc = 0L
            let mutable ok = i < endIdx
            let mutable anyDigit = false
            while i < endIdx && ok do
                let c = src.[i]
                if c = '_'B then
                    i <- i + 1
                else
                    let d =
                        if c >= '0'B && c <= '9'B then int64 (c - '0'B)
                        elif rad = 16L && c >= 'a'B && c <= 'f'B then int64 (c - 'a'B + 10uy)
                        elif rad = 16L && c >= 'A'B && c <= 'F'B then int64 (c - 'A'B + 10uy)
                        else -1L
                    if d < 0L || d >= rad then
                        ok <- false
                    else
                        anyDigit <- true
                        if acc > (Int64.MaxValue - d) / rad then
                            ok <- false
                        else
                            acc <- acc * rad + d
                            i <- i + 1
            if ok && anyDigit then
                value <- acc
                true
            else
                value <- 0L
                false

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

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isBindingNamedMain (a: inref<ParseArena>) (localId: int) : bool =
    let bn = a.Nodes.[localId]
    if bn.Right >= 1 then
        let headPat = a.Extra.[bn.Left]
        if headPat >= 0 && headPat < a.NodeCount then
            let pn = a.Nodes.[headPat]
            let tokIdx =
                match byte (pn.Header &&& 0xFF) with
                | NodeKind.PatNamed -> pn.Token
                | NodeKind.PatLongIdent ->
                    let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                    if fl = 0uy && pn.Right >= 1 then a.Extra.[pn.Left + pn.Right - 1]
                    elif (fl = 1uy || fl = 2uy) && pn.Right >= 1 then
                        let h = a.Extra.[pn.Left]
                        if h >= 0 && h < a.NodeCount then a.Nodes.[h].Token else -1
                    else pn.Token
                | _ -> -1
            if tokIdx >= 0 && tokIdx < a.TokenCount then
                let sp = a.TokenSpan(tokIdx)
                sp.Length = 4 && sp.[0] = 'm'B && sp.[1] = 'a'B && sp.[2] = 'i'B && sp.[3] = 'n'B
            else false
        else false
    else false

/// Decode `(isNumeric, bitWidth, isSigned, isFloat)` for a PhgTypeKind using target platform widths.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private numericSpec (regBits: int) (ptrBits: int) (tk: byte) : struct (bool * int * bool * bool) =
    match tk with
    | PhgTypeKind.Int8       -> struct (true, 8, true, false)
    | PhgTypeKind.UInt8      -> struct (true, 8, false, false)
    | PhgTypeKind.Int16      -> struct (true, 16, true, false)
    | PhgTypeKind.UInt16     -> struct (true, 16, false, false)
    | PhgTypeKind.Int32      -> struct (true, 32, true, false)
    | PhgTypeKind.UInt32     -> struct (true, 32, false, false)
    | PhgTypeKind.Int64      -> struct (true, 64, true, false)
    | PhgTypeKind.UInt64     -> struct (true, 64, false, false)
    | PhgTypeKind.Int        -> struct (true, regBits, true, false)
    | PhgTypeKind.UInt       -> struct (true, regBits, false, false)
    | PhgTypeKind.NativeInt  -> struct (true, ptrBits, true, false)
    | PhgTypeKind.UNativeInt -> struct (true, ptrBits, false, false)
    | PhgTypeKind.Float32    -> struct (true, 32, true, true)
    | PhgTypeKind.Float64    -> struct (true, 64, true, true)
    | _                      -> struct (false, 0, false, false)

/// Determine `PhgMeetKind` between two numeric types.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private classifyMeetKind (fromBits: int) (fromSigned: bool) (fromFloat: bool) (toBits: int) (toFloat: bool) : byte =
    if fromFloat && toFloat then
        if toBits > fromBits then PhgMeetKind.ExtendFloat
        elif toBits < fromBits then PhgMeetKind.TruncateFloat
        else PhgMeetKind.None
    elif not fromFloat && not toFloat then
        if toBits > fromBits then
            if fromSigned then PhgMeetKind.ExtendSigned else PhgMeetKind.ExtendUnsigned
        elif toBits < fromBits then PhgMeetKind.Truncate
        else PhgMeetKind.None
    elif toFloat then PhgMeetKind.ExtendFloat
    else PhgMeetKind.Truncate

/// Check whether a statically proved integer interval `[lo, hi]` fits inside target bounded integer type `tk`.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private intIntervalFits (tk: byte) (lo: int64) (hi: int64) : bool =
    match tk with
    | PhgTypeKind.Int8   -> lo >= -128L && hi <= 127L
    | PhgTypeKind.UInt8  -> lo >= 0L && hi <= 255L
    | PhgTypeKind.Int16  -> lo >= -32768L && hi <= 32767L
    | PhgTypeKind.UInt16 -> lo >= 0L && hi <= 65535L
    | PhgTypeKind.Int32  -> lo >= int64 Int32.MinValue && hi <= int64 Int32.MaxValue
    | PhgTypeKind.UInt32 -> lo >= 0L && hi <= int64 UInt32.MaxValue
    | PhgTypeKind.UInt64 -> lo >= 0L
    | _ -> true

/// Execute all 8 vectorized & bit-parallel SoA hypergraph saturation, layout, and Baker passes directly over `PhgRevision`:
///   S0: Flat O(N+E) CSR Adjacency Build (`PhgCsrWorkspace`)
///   S1: AVX2 Lane-Filtered Entry Points & Bit-Parallel Reachability (`Reachable` bitset)
///   S2: Vectorized Capture & Escape Analysis (`EscapeClass[]` + `Boundary/Capture` edges)
///   S3: AVX2 Lane-Filtered Demand & Evaluation Classification (`DemandClass[]`)
///   S4: 64-Bit Integer Interval / Range Analysis (`RangeMin[]`, `RangeMax[]`, `RangeValid` bitset)
///   S5: Memory Placement & SSA Versioning (`Placement[]`, `SsaVersion[]`)
///   S6: Monotone Baker Enrichment Append (`ClosureEnv`, `EntryWrapper` with `Provenance` edges) + Final CSR
///   S7: Target-Parameterized Physical Layout (`PhgLayoutStore`) & Numeric Meet Settlement + `CCS8011` Range Overflow
///   S8: Exact Aligned Closure Environment Physical Slot Layout (`PhgClosureEnvLayout` + `PhgCaptureSlot[]`)
let saturate (ws: CompilerWorkspace) (arenas: ParseArena[]) (platform: PlatformProfile) (rev: PhgRevision) : struct (PhgRevision * int) =
    let sn = rev.SyntaxNodeCount
    if sn = 0 then
        if platform.IsValid then
            ws.RevWs.Layouts.Prepare(platform.RegisterBits, platform.PointerBits, rev.Types.Count) |> ignore
        struct (rev, 0)
    else
        let revWs = ws.RevWs
        let nk = rev.NodeKind
        let nf = rev.NodeFile
        let so = rev.SyntaxOrigin
        let par = rev.Parent
        let sc = rev.ScopeOwner
        let refT = rev.RefTarget
        let nodeTy = rev.NodeType
        let esc = rev.EscapeClass
        let dem = rev.DemandClass
        let plc = rev.Placement
        let ssa = rev.SsaVersion
        let rMin = rev.RangeMin
        let rMax = rev.RangeMax
        let rVal = rev.RangeValid
        let rch = rev.Reachable
        let ts = rev.Types

        let mutable edgeCount = rev.EdgeCount
        let mutable semanticEdgeCount = rev.SemanticEdgeCount
        let mutable totalNodes = sn

        let inline addSemEdge (edgeClass: byte) (role: byte) (targetNode: int) (srcNode: int) =
            if edgeCount >= revWs.Edges.Length then
                revWs.EnsureEdgeCapacity(edgeCount + 1, edgeCount)
            revWs.Edges.[edgeCount] <- PhgEdge(edgeClass, role, 0, targetNode, srcNode, 1)
            edgeCount <- edgeCount + 1
            semanticEdgeCount <- semanticEdgeCount + 1

        // Reusable pooled scratch buffers (zero heap allocation after warmup!)
        ws.EnsureWorkQueue(max 64 (sn >>> 1))
        ws.EnsureSimdScratch(sn)
        ws.EnsureCapSeenBits(sn)
        let simdIdx = ws.SimdScratch
        let capSeen = ws.CapSeenBits
        let mutable entryPointCount = 0
        let mutable captureLambdaStart = 0
        let mutable captureLambdaCount = 0

        // --------------------------------------------------------------------
        // Pass S1: AVX2 Lane-Filtered Entry Points & Bit-Parallel Reachability
        // --------------------------------------------------------------------
        let mutable seeded = false
        let rootCandCount = SimdScan.collectKind2 nk sn NodeKind.Binding NodeKind.DoDecl simdIdx
        for ci = 0 to rootCandCount - 1 do
            let i = simdIdx.[ci]
            let k = nk.[i]
            if k = NodeKind.Binding then
                let f = int nf.[i]
                let loc = so.[i]
                let a = arenas.[f]
                let bn = a.Nodes.[loc]
                let attrsId = if bn.Right >= 4 then a.Extra.[bn.Left + 3] else -1
                let isEp = hasAttributeName &arenas.[f] attrsId "EntryPoint"B
                if isEp then
                    Bitset.set rch i
                    dem.[i] <- PhgDemandClass.Boundary
                    esc.[i] <- PhgEscapeClass.GlobalRoot
                    seeded <- true
                    if entryPointCount >= ws.WorkQueue.Length then ws.EnsureWorkQueue(entryPointCount + 1)
                    ws.WorkQueue.[entryPointCount] <- i
                    entryPointCount <- entryPointCount + 1
                elif isBindingNamedMain &arenas.[f] loc then
                    Bitset.set rch i
                    esc.[i] <- PhgEscapeClass.GlobalRoot
                    seeded <- true
            else
                Bitset.set rch i
                seeded <- true

        // Library / module mode: if no EntryPoint / main / DoDecl exists, seed all top-level module roots
        if not seeded then
            for f = 0 to rev.FileCount - 1 do
                let root = rev.RootNodes.[f]
                if root >= 0 && root < sn then
                    Bitset.set rch root
        else
            // Mark ancestor chains of explicit EntryPoint / main / DoDecl seeds reachable
            for i = 0 to sn - 1 do
                if Bitset.test rch i then
                    let mutable p = par.[i]
                    let mutable steps = 0
                    while p >= 0 && steps < 64 && not (Bitset.test rch p) do
                        Bitset.set rch p
                        p <- par.[p]
                        steps <- steps + 1

        // Cache-linear fixed-point reachability propagation over Parent[] and RefTarget[]
        let mutable changed = true
        let mutable iter = 0
        while changed && iter < 8 do
            changed <- false
            for i = sn - 1 downto 0 do
                let p = par.[i]
                if p >= 0 && Bitset.test rch p && not (Bitset.test rch i) then
                    let k = nk.[i]
                    if not seeded || (k <> NodeKind.LetDecl && k <> NodeKind.ValDecl && not (k = NodeKind.Binding && nk.[p] = NodeKind.LetDecl)) then
                        Bitset.set rch i
                if Bitset.test rch i then
                    let rt = refT.[i]
                    if rt >= 0 && rt < sn && not (Bitset.test rch rt) then
                        Bitset.set rch rt
                        changed <- true
            iter <- iter + 1

        // --------------------------------------------------------------------
        // Pass S2: Vectorized Capture & Escape Analysis (`EscapeClass[]` + Boundary edges)
        // --------------------------------------------------------------------
        captureLambdaStart <- entryPointCount
        let mutable capturedDefs = 0
        let escCandCount = SimdScan.collectKind2 nk sn NodeKind.Binding NodeKind.ExprLambda simdIdx
        for ci = 0 to escCandCount - 1 do
            let i = simdIdx.[ci]
            if nk.[i] = NodeKind.Binding then
                let p = par.[i]
                if p >= 0 && nk.[p] = NodeKind.LetDecl then
                    esc.[i] <- PhgEscapeClass.GlobalRoot
                else
                    let f = int nf.[i]
                    let bn = arenas.[f].Nodes.[so.[i]]
                    if bn.Right >= 2 then
                        let rhsG = rev.FileNodeBases.[f] + arenas.[f].Extra.[bn.Left + 1]
                        if rhsG >= 0 && rhsG < sn && esc.[rhsG] = PhgEscapeClass.LocalStack then
                            esc.[rhsG] <- PhgEscapeClass.Returned
            else
                let f = int nf.[i]
                let ln = arenas.[f].Nodes.[so.[i]]
                if ln.Right >= 1 then
                    let bodyG = rev.FileNodeBases.[f] + arenas.[f].Extra.[ln.Left + ln.Right - 1]
                    if bodyG >= 0 && bodyG < sn && esc.[bodyG] = PhgEscapeClass.LocalStack then
                        esc.[bodyG] <- PhgEscapeClass.Returned

        for i = 0 to sn - 1 do
            let def = refT.[i]
            if def >= 0 && def < sn && sc.[i] <> sc.[def] && esc.[def] <> PhgEscapeClass.GlobalRoot then
                let defScope = sc.[def]
                let mutable s = sc.[i]
                let mutable capSite = -1
                let mutable hops = 0
                while s >= 0 && s <> defScope && hops < 32 do
                    let sk = nk.[s]
                    if sk = NodeKind.ExprLambda || sk = NodeKind.ExprMatchLambda || sk = NodeKind.Binding then
                        if capSite < 0 then capSite <- s
                    let nextS = sc.[s]
                    if nextS < 0 || nextS = s then s <- -1
                    else s <- nextS
                    hops <- hops + 1
                if capSite >= 0 then
                    if esc.[def] <> PhgEscapeClass.CapturedByClosure then
                        esc.[def] <- PhgEscapeClass.CapturedByClosure
                        capturedDefs <- capturedDefs + 1
                    addSemEdge PhgEdgeClass.Boundary PhgEdgeRole.Capture capSite def
                    if not (Bitset.test capSeen capSite) then
                        Bitset.set capSeen capSite
                        let pos = captureLambdaStart + captureLambdaCount
                        if pos >= ws.WorkQueue.Length then ws.EnsureWorkQueue(pos + 1)
                        ws.WorkQueue.[pos] <- capSite
                        captureLambdaCount <- captureLambdaCount + 1

        // --------------------------------------------------------------------
        // Pass S3: AVX2 Lane-Filtered Demand & Evaluation Classification
        // --------------------------------------------------------------------
        // Seed Eager & Deferred sites in 32-node AVX2 vectors
        let edCount = SimdScan.collectKind4 nk sn NodeKind.ExprEager NodeKind.ExprLazy NodeKind.ExprLambda NodeKind.ExprMatchLambda simdIdx
        for ci = 0 to edCount - 1 do
            let i = simdIdx.[ci]
            if nk.[i] = NodeKind.ExprEager then
                if dem.[i] < PhgDemandClass.Eager then dem.[i] <- PhgDemandClass.Eager
            else
                dem.[i] <- PhgDemandClass.Deferred

        // Seed Effectful mutation & loop/do sites in 32-node AVX2 vectors
        let eff1 = SimdScan.collectKind4 nk sn NodeKind.ExprLongIdentSet NodeKind.ExprDotSet NodeKind.ExprIndexSet NodeKind.ExprSet simdIdx
        for ci = 0 to eff1 - 1 do
            let i = simdIdx.[ci]
            if dem.[i] < PhgDemandClass.Effectful then dem.[i] <- PhgDemandClass.Effectful

        let eff2 = SimdScan.collectKind4 nk sn NodeKind.ExprWhile NodeKind.ExprWhileBang NodeKind.ExprFor NodeKind.DoDecl simdIdx
        for ci = 0 to eff2 - 1 do
            let i = simdIdx.[ci]
            if dem.[i] < PhgDemandClass.Effectful then dem.[i] <- PhgDemandClass.Effectful

        let eff3 = SimdScan.collectKind4 nk sn NodeKind.ExprDo NodeKind.ExprDoBang NodeKind.ValDecl NodeKind.ValDecl simdIdx
        for ci = 0 to eff3 - 1 do
            let i = simdIdx.[ci]
            if nk.[i] = NodeKind.ValDecl then
                let f = int nf.[i]
                let fl = byte ((arenas.[f].Nodes.[so.[i]].Header >>> 8) &&& 0xFF)
                if (fl &&& 192uy) <> 0uy then dem.[i] <- PhgDemandClass.Boundary
            elif dem.[i] < PhgDemandClass.Effectful then
                dem.[i] <- PhgDemandClass.Effectful

        // Propagate Eager / Effectful bottom-up in one linear sweep (stopped by Deferred boundaries!)
        for i = 0 to sn - 1 do
            let d = dem.[i]
            if d = PhgDemandClass.Eager || d = PhgDemandClass.Effectful then
                let p = par.[i]
                if p >= 0 && p < sn then
                    let pk = nk.[p]
                    if pk <> NodeKind.ExprLambda && pk <> NodeKind.ExprMatchLambda && pk <> NodeKind.ExprLazy then
                        if d = PhgDemandClass.Effectful && dem.[p] < PhgDemandClass.Effectful then
                            dem.[p] <- PhgDemandClass.Effectful
                        elif d = PhgDemandClass.Eager && dem.[p] = PhgDemandClass.Pure then
                            dem.[p] <- PhgDemandClass.Eager

        // --------------------------------------------------------------------
        // Pass S4: 64-Bit Integer Interval / Range Analysis (Bottom-Up 0 .. sn-1)
        // --------------------------------------------------------------------
        for i = 0 to sn - 1 do
            let k = nk.[i]
            match k with
            | NodeKind.ExprConst ->
                let f = int nf.[i]
                let a = arenas.[f]
                let tIdx = a.Nodes.[so.[i]].Token
                if tIdx >= 0 && tIdx < a.TokenCount && a.Tokens.[tIdx].Kind = TokKind.Int then
                    let t = a.Tokens.[tIdx]
                    let mutable v = 0L
                    if tryParseInt64Utf8 a.Source t.Start t.Length &v then
                        rMin.[i] <- v
                        rMax.[i] <- v
                        Bitset.set rVal i
            | NodeKind.ExprParen | NodeKind.ExprTyped | NodeKind.ExprEager ->
                let f = int nf.[i]
                let ch = arenas.[f].Nodes.[so.[i]].Left
                if ch >= 0 then
                    let cg = rev.FileNodeBases.[f] + ch
                    if cg >= 0 && cg < i && Bitset.test rVal cg then
                        rMin.[i] <- rMin.[cg]
                        rMax.[i] <- rMax.[cg]
                        Bitset.set rVal i
            | NodeKind.ExprPrefix ->
                let f = int nf.[i]
                let a = arenas.[f]
                let n = a.Nodes.[so.[i]]
                if n.Left >= 0 then
                    let cg = rev.FileNodeBases.[f] + n.Left
                    if cg >= 0 && cg < i && Bitset.test rVal cg then
                        let opK = a.Tokens.[n.Token].Kind
                        if opK = TokKind.Minus && rMin.[cg] > Int64.MinValue && rMax.[cg] > Int64.MinValue then
                            rMin.[i] <- -rMax.[cg]
                            rMax.[i] <- -rMin.[cg]
                            Bitset.set rVal i
                        elif opK = TokKind.Plus then
                            rMin.[i] <- rMin.[cg]
                            rMax.[i] <- rMax.[cg]
                            Bitset.set rVal i
            | NodeKind.ExprInfix ->
                let f = int nf.[i]
                let a = arenas.[f]
                let n = a.Nodes.[so.[i]]
                if n.Left >= 0 && n.Right >= 0 then
                    let lg = rev.FileNodeBases.[f] + n.Left
                    let rg = rev.FileNodeBases.[f] + n.Right
                    if lg >= 0 && lg < i && rg >= 0 && rg < i && Bitset.test rVal lg && Bitset.test rVal rg then
                        let opK = a.Tokens.[n.Token].Kind
                        let mutable lo = 0L
                        let mutable hi = 0L
                        if opK = TokKind.Plus then
                            if checkedAdd rMin.[lg] rMin.[rg] &lo && checkedAdd rMax.[lg] rMax.[rg] &hi then
                                rMin.[i] <- lo; rMax.[i] <- hi; Bitset.set rVal i
                        elif opK = TokKind.Minus then
                            if checkedSub rMin.[lg] rMax.[rg] &lo && checkedSub rMax.[lg] rMin.[rg] &hi then
                                rMin.[i] <- lo; rMax.[i] <- hi; Bitset.set rVal i
                        elif opK = TokKind.Star then
                            let mutable p1 = 0L
                            let mutable p2 = 0L
                            let mutable p3 = 0L
                            let mutable p4 = 0L
                            if checkedMul rMin.[lg] rMin.[rg] &p1 && checkedMul rMin.[lg] rMax.[rg] &p2 &&
                               checkedMul rMax.[lg] rMin.[rg] &p3 && checkedMul rMax.[lg] rMax.[rg] &p4 then
                                rMin.[i] <- min (min p1 p2) (min p3 p4)
                                rMax.[i] <- max (max p1 p2) (max p3 p4)
                                Bitset.set rVal i
                        elif opK = TokKind.OpStarDivMod && a.Tokens.[n.Token].Length = 1 && a.Source.[a.Tokens.[n.Token].Start] = '/'B then
                            // Safe division interval when 0 is strictly outside divisor range [rMin[rg], rMax[rg]]
                            if (rMin.[rg] > 0L || rMax.[rg] < 0L) && not (rMin.[lg] = Int64.MinValue && rMin.[rg] = -1L) then
                                let q1 = rMin.[lg] / rMin.[rg]
                                let q2 = rMin.[lg] / rMax.[rg]
                                let q3 = rMax.[lg] / rMin.[rg]
                                let q4 = rMax.[lg] / rMax.[rg]
                                rMin.[i] <- min (min q1 q2) (min q3 q4)
                                rMax.[i] <- max (max q1 q2) (max q3 q4)
                                Bitset.set rVal i
                        elif opK = TokKind.Percent then
                            if rMin.[rg] > 0L then
                                if rMin.[lg] >= 0L then
                                    rMin.[i] <- 0L
                                    rMax.[i] <- min rMax.[lg] (rMax.[rg] - 1L)
                                else
                                    rMin.[i] <- -(rMax.[rg] - 1L)
                                    rMax.[i] <- rMax.[rg] - 1L
                                Bitset.set rVal i
                        elif opK = TokKind.OpAmp && a.Tokens.[n.Token].Length = 3 && rMin.[lg] >= 0L && rMin.[rg] >= 0L then
                            rMin.[i] <- 0L
                            rMax.[i] <- min rMax.[lg] rMax.[rg]
                            Bitset.set rVal i
                        elif opK = TokKind.OpCompare && a.Tokens.[n.Token].Length = 3 && a.Source.[a.Tokens.[n.Token].Start] = '>'B &&
                             rMin.[lg] >= 0L && rMin.[rg] >= 0L && rMax.[rg] <= 63L then
                            rMin.[i] <- rMin.[lg] >>> int rMax.[rg]
                            rMax.[i] <- rMax.[lg] >>> int rMin.[rg]
                            Bitset.set rVal i
                    elif lg >= 0 && lg < i && rg >= 0 && rg < i && Bitset.test rVal rg then
                        // Even when LHS is symbolic:
                        //   `x % c` (c > 0) bounds result to [-(c-1), c-1]
                        //   `x &&& m` (m >= 0) clears the sign bit and all bits above m -> [0, m]
                        let opK = a.Tokens.[n.Token].Kind
                        if opK = TokKind.Percent && rMin.[rg] > 0L && rMax.[rg] > 0L then
                            rMin.[i] <- -(rMax.[rg] - 1L)
                            rMax.[i] <- rMax.[rg] - 1L
                            Bitset.set rVal i
                        elif opK = TokKind.OpAmp && a.Tokens.[n.Token].Length = 3 && rMin.[rg] >= 0L then
                            rMin.[i] <- 0L
                            rMax.[i] <- rMax.[rg]
                            Bitset.set rVal i
                    elif lg >= 0 && lg < i && rg >= 0 && rg < i && Bitset.test rVal lg then
                        let opK = a.Tokens.[n.Token].Kind
                        if opK = TokKind.OpAmp && a.Tokens.[n.Token].Length = 3 && rMin.[lg] >= 0L then
                            rMin.[i] <- 0L
                            rMax.[i] <- rMax.[lg]
                            Bitset.set rVal i
            | NodeKind.ExprApp ->
                // Tier 1 range tightening for `abs x` and `clamp lo hi x`
                let f = int nf.[i]
                let a = arenas.[f]
                let n = a.Nodes.[so.[i]]
                let baseId = rev.FileNodeBases.[f]
                if n.Left >= 0 && n.Left < a.NodeCount && n.Right >= 0 && n.Right < a.NodeCount then
                    let fn = a.Nodes.[n.Left]
                    if byte (fn.Header &&& 0xFF) = NodeKind.ExprIdent && fn.Token >= 0 && fn.Token < a.TokenCount then
                        let sp = a.TokenSpan(fn.Token)
                        if sp.Length = 3 && sp.[0] = 'a'B && sp.[1] = 'b'B && sp.[2] = 's'B then
                            let ag = baseId + n.Right
                            if ag >= 0 && ag < i && Bitset.test rVal ag && rMin.[ag] > Int64.MinValue then
                                let loA = if rMin.[ag] <= 0L && rMax.[ag] >= 0L then 0L else min (abs rMin.[ag]) (abs rMax.[ag])
                                let hiA = max (abs rMin.[ag]) (abs rMax.[ag])
                                rMin.[i] <- loA; rMax.[i] <- hiA; Bitset.set rVal i
                    elif byte (fn.Header &&& 0xFF) = NodeKind.ExprLongIdent && fn.Right >= 2 then
                        let opTok = a.Extra.[fn.Left + fn.Right - 1]
                        if opTok >= 0 && opTok < a.TokenCount then
                            let sp = a.TokenSpan(opTok)
                            if sp.Length = 6 && sp.[0] = 'l'B && sp.[1] = 'e'B && sp.[2] = 'n'B && sp.[3] = 'g'B && sp.[4] = 't'B && sp.[5] = 'h'B then
                                rMin.[i] <- 0L; rMax.[i] <- Int64.MaxValue; Bitset.set rVal i
                    elif byte (fn.Header &&& 0xFF) = NodeKind.ExprApp && fn.Left >= 0 && fn.Left < a.NodeCount then
                        // `clamp lo hi x` = App(App(App(clamp, lo), hi), x) and `ReadOnlyView.get v idx` = App(App(ReadOnlyView.get, v), idx)
                        let fn2 = a.Nodes.[fn.Left]
                        if byte (fn2.Header &&& 0xFF) = NodeKind.ExprLongIdent && fn2.Right >= 2 then
                            let modTok = a.Extra.[fn2.Left + fn2.Right - 2]
                            let opTok = a.Extra.[fn2.Left + fn2.Right - 1]
                            if modTok >= 0 && modTok < a.TokenCount && opTok >= 0 && opTok < a.TokenCount then
                                let msp = a.TokenSpan(modTok)
                                let osp = a.TokenSpan(opTok)
                                if msp.Length = 12 && msp.[0] = 'R'B && msp.[8] = 'V'B &&
                                   ((osp.Length = 3 && osp.[0] = 'g'B && osp.[1] = 'e'B && osp.[2] = 't'B) ||
                                    (osp.Length = 4 && osp.[0] = 'i'B && osp.[1] = 't'B && osp.[2] = 'e'B && osp.[3] = 'm'B)) then
                                    rMin.[i] <- 0L; rMax.[i] <- 255L; Bitset.set rVal i
                        elif byte (fn2.Header &&& 0xFF) = NodeKind.ExprApp && fn2.Left >= 0 && fn2.Left < a.NodeCount then
                            let head = a.Nodes.[fn2.Left]
                            if byte (head.Header &&& 0xFF) = NodeKind.ExprIdent && head.Token >= 0 && head.Token < a.TokenCount then
                                let sp = a.TokenSpan(head.Token)
                                if sp.Length = 5 && sp.[0] = 'c'B && sp.[1] = 'l'B && sp.[2] = 'a'B && sp.[3] = 'm'B && sp.[4] = 'p'B then
                                    let loG = baseId + fn2.Right
                                    let hiG = baseId + fn.Right
                                    if loG >= 0 && loG < i && hiG >= 0 && hiG < i && Bitset.test rVal loG && Bitset.test rVal hiG && rMin.[loG] <= rMax.[hiG] then
                                        rMin.[i] <- rMin.[loG]; rMax.[i] <- rMax.[hiG]; Bitset.set rVal i
            | NodeKind.ExprIf ->
                let f = int nf.[i]
                let a = arenas.[f]
                let n = a.Nodes.[so.[i]]
                if n.Right >= 3 then
                    let tg = rev.FileNodeBases.[f] + a.Extra.[n.Left + 1]
                    let eg = rev.FileNodeBases.[f] + a.Extra.[n.Left + 2]
                    if tg >= 0 && tg < i && eg >= 0 && eg < i && Bitset.test rVal tg && Bitset.test rVal eg then
                        rMin.[i] <- min rMin.[tg] rMin.[eg]
                        rMax.[i] <- max rMax.[tg] rMax.[eg]
                        Bitset.set rVal i
            | NodeKind.ExprFor ->
                let f = int nf.[i]
                let a = arenas.[f]
                let n = a.Nodes.[so.[i]]
                if n.Right >= 3 then
                    let sg = rev.FileNodeBases.[f] + a.Extra.[n.Left + 1]
                    let eg = rev.FileNodeBases.[f] + a.Extra.[n.Left + 2]
                    if sg >= 0 && sg < i && eg >= 0 && eg < i && Bitset.test rVal sg && Bitset.test rVal eg then
                        rMin.[i] <- min rMin.[sg] rMin.[eg]
                        rMax.[i] <- max rMax.[sg] rMax.[eg]
                        Bitset.set rVal i
            | NodeKind.Binding ->
                let f = int nf.[i]
                let a = arenas.[f]
                let n = a.Nodes.[so.[i]]
                let isMut = (byte ((n.Header >>> 8) &&& 0xFF) &&& 2uy) <> 0uy
                if not isMut && n.Right >= 2 then
                    let rhsG = rev.FileNodeBases.[f] + a.Extra.[n.Left + 1]
                    if rhsG >= 0 && rhsG < i && Bitset.test rVal rhsG then
                        rMin.[i] <- rMin.[rhsG]
                        rMax.[i] <- rMax.[rhsG]
                        Bitset.set rVal i
            | NodeKind.ExprIdent ->
                let def = refT.[i]
                if def >= 0 && def < i && Bitset.test rVal def then
                    rMin.[i] <- rMin.[def]
                    rMax.[i] <- rMax.[def]
                    Bitset.set rVal i
                else
                    match ts.KindOf(rev.NodeType.[i]) with
                    | PhgTypeKind.UInt8  -> rMin.[i] <- 0L; rMax.[i] <- 255L; Bitset.set rVal i
                    | PhgTypeKind.Int8   -> rMin.[i] <- -128L; rMax.[i] <- 127L; Bitset.set rVal i
                    | PhgTypeKind.UInt16 -> rMin.[i] <- 0L; rMax.[i] <- 65535L; Bitset.set rVal i
                    | PhgTypeKind.Int16  -> rMin.[i] <- -32768L; rMax.[i] <- 32767L; Bitset.set rVal i
                    | PhgTypeKind.UInt32 -> rMin.[i] <- 0L; rMax.[i] <- int64 UInt32.MaxValue; Bitset.set rVal i
                    | _ -> ()
            | _ -> ()

        // --------------------------------------------------------------------
        // Pass S5: Memory Placement & SSA Versioning (Linear 0 .. sn-1)
        // --------------------------------------------------------------------
        let mutable nextSsa = 1
        for i = 0 to sn - 1 do
            let e = esc.[i]
            let tk = ts.KindOf(nodeTy.[i])
            plc.[i] <-
                if e = PhgEscapeClass.GlobalRoot || tk = PhgTypeKind.String || tk = PhgTypeKind.ByteArray then
                    PhgPlacement.StaticData
                elif e = PhgEscapeClass.CapturedByClosure then
                    PhgPlacement.Arena
                elif isNumericKind tk || tk = PhgTypeKind.Bool || tk = PhgTypeKind.Char || tk = PhgTypeKind.Unit then
                    PhgPlacement.Register
                else
                    PhgPlacement.Stack
            let k = nk.[i]
            if k = NodeKind.Binding || k = NodeKind.PatNamed || k = NodeKind.ExprFor ||
               k = NodeKind.ExprLongIdentSet || k = NodeKind.ExprDotSet || k = NodeKind.ExprIndexSet || k = NodeKind.ExprSet then
                ssa.[i] <- nextSsa
                nextSsa <- nextSsa + 1

        // --------------------------------------------------------------------
        // Pass S6: Monotone Baker Enrichment Append (`ClosureEnv`, `EntryWrapper`)
        // Verified by `PhgInvariants.monotone_baker_append_wf`!
        // --------------------------------------------------------------------
        let enrichNeeded = entryPointCount + captureLambdaCount
        if enrichNeeded > 0 then
            let oldWc = Bitset.wordCount sn
            revWs.EnsureNodeCapacity(sn + enrichNeeded, sn)
            let newWc = Bitset.wordCount (sn + enrichNeeded)
            if newWc > oldWc then
                Array.Clear(revWs.RangeValid, oldWc, newWc - oldWc)
                Array.Clear(revWs.RealRangeValid, oldWc, newWc - oldWc)
                Array.Clear(revWs.Reachable, oldWc, newWc - oldWc)
            Array.Clear(revWs.SelectedWidth, sn, enrichNeeded)
            Array.Clear(revWs.SelectedFlags, sn, enrichNeeded)
            Array.Clear(revWs.ElemSelectedWidth, sn, enrichNeeded)
            // Clear any bits >= sn inside the last shared word for deterministic pooled reuse
            let remBits = sn &&& 63
            if remBits <> 0 then
                let mask = (1UL <<< remBits) - 1UL
                revWs.RangeValid.[oldWc - 1] <- revWs.RangeValid.[oldWc - 1] &&& mask
                revWs.RealRangeValid.[oldWc - 1] <- revWs.RealRangeValid.[oldWc - 1] &&& mask
                revWs.Reachable.[oldWc - 1] <- revWs.Reachable.[oldWc - 1] &&& mask
            let nk2 = revWs.NodeKind
            let nf2 = revWs.NodeFile
            let so2 = revWs.SyntaxOrigin
            let par2 = revWs.Parent
            let sc2 = revWs.ScopeOwner
            let refT2 = revWs.RefTarget
            let nt2 = revWs.NodeType
            let esc2 = revWs.EscapeClass
            let dem2 = revWs.DemandClass
            let plc2 = revWs.Placement
            let ssa2 = revWs.SsaVersion
            let rch2 = revWs.Reachable
            let itag2 = revWs.IntrinsicTag
            let sp2 = revWs.StringPoolId
            let nm2 = revWs.NumericMeet

            for ei = 0 to entryPointCount - 1 do
                let orig = ws.WorkQueue.[ei]
                let id = totalNodes
                totalNodes <- id + 1
                nk2.[id] <- PhgEnrichmentKind.EntryWrapper
                nf2.[id] <- nf2.[orig]
                so2.[id] <- so2.[orig]
                par2.[id] <- orig
                sc2.[id] <- sc2.[orig]
                refT2.[id] <- orig
                nt2.[id] <- PrimType.Int
                esc2.[id] <- PhgEscapeClass.GlobalRoot
                dem2.[id] <- PhgDemandClass.Boundary
                plc2.[id] <- PhgPlacement.StaticData
                ssa2.[id] <- 0
                itag2.[id] <- 0us
                sp2.[id] <- -1
                nm2.[id] <- PhgNumericMeet.Empty
                Bitset.set rch2 id
                addSemEdge PhgEdgeClass.Provenance PhgEdgeRole.BakerOrigin orig id

            for ci = 0 to captureLambdaCount - 1 do
                let orig = ws.WorkQueue.[captureLambdaStart + ci]
                let id = totalNodes
                totalNodes <- id + 1
                nk2.[id] <- PhgEnrichmentKind.ClosureEnv
                nf2.[id] <- nf2.[orig]
                so2.[id] <- so2.[orig]
                par2.[id] <- orig
                sc2.[id] <- orig
                refT2.[id] <- orig
                nt2.[id] <- nt2.[orig]
                esc2.[id] <- PhgEscapeClass.CapturedByClosure
                dem2.[id] <- PhgDemandClass.Deferred
                plc2.[id] <- PhgPlacement.Arena
                ssa2.[id] <- 0
                itag2.[id] <- 0us
                sp2.[id] <- -1
                nm2.[id] <- PhgNumericMeet.Empty
                if Bitset.test rch2 orig then Bitset.set rch2 id
                addSemEdge PhgEdgeClass.Provenance PhgEdgeRole.BakerOrigin orig id

        // Build CSR now only if Pass S8 needs capture adjacency; BehavioralLowering guarantees final CSR!
        let finalCsr =
            if captureLambdaCount > 0 then revWs.CsrWs.Build(totalNodes, revWs.Edges, edgeCount)
            else PhgCsrIndex.Empty

        // --------------------------------------------------------------------
        // Pass S7: Target-Parameterized Physical Layout & Numeric Meet Settlement
        // --------------------------------------------------------------------
        let nkF = revWs.NodeKind
        let nfF = revWs.NodeFile
        let soF = revWs.SyntaxOrigin
        let ntF = revWs.NodeType
        let parF = revWs.Parent
        let rMinF = revWs.RangeMin
        let rMaxF = revWs.RangeMax
        let rValF = revWs.RangeValid
        let itagF = revWs.IntrinsicTag
        let nmF = revWs.NumericMeet

        let layouts = revWs.Layouts
        let layoutReady =
            match layouts.Prepare(platform.RegisterBits, platform.PointerBits, ts.Count) with
            | Ok () -> true
            | Error _ -> false

        if layoutReady then
            // First lay out explicit Record & Discriminated Union TypeDefns via AVX2 NodeKind scan
            let tdCount = SimdScan.collectKind nkF sn NodeKind.TypeDefn simdIdx
            for ti = 0 to tdCount - 1 do
                let g = simdIdx.[ti]
                let f = int nfF.[g]
                let a = arenas.[f]
                let td = a.Nodes.[soF.[g]]
                if td.Right >= 2 then
                    let reprLocal = a.Extra.[td.Left + 1]
                    if reprLocal >= 0 && reprLocal < a.NodeCount then
                        let rn = a.Nodes.[reprLocal]
                        let rk = byte (rn.Header &&& 0xFF)
                        let baseId = rev.FileNodeBases.[f]
                        let tyId = ntF.[g]
                        if rk = NodeKind.ReprRecord && rn.Right > 0 then
                            ws.EnsureScratch(rn.Right, 0)
                            let mutable fc = 0
                            for j = 0 to rn.Right - 1 do
                                let rfLocal = a.Extra.[rn.Left + j]
                                if rfLocal >= 0 && rfLocal < a.NodeCount then
                                    ws.ScratchInts.[fc] <- ntF.[baseId + rfLocal]
                                    fc <- fc + 1
                            if fc > 0 then
                                layouts.SetRecordLayout(ts, tyId, ReadOnlySpan<int>(ws.ScratchInts, 0, fc))
                        elif rk = NodeKind.ReprUnion && rn.Right > 0 then
                            ws.EnsureScratch(rn.Right, 0)
                            let mutable cc = 0
                            for j = 0 to rn.Right - 1 do
                                let ucLocal = a.Extra.[rn.Left + j]
                                if ucLocal >= 0 && ucLocal < a.NodeCount then
                                    let uc = a.Nodes.[ucLocal]
                                    let hasPay = byte ((uc.Header >>> 8) &&& 0xFF) <> 0uy
                                    if hasPay then
                                        let rCtor = ts.Find(ntF.[baseId + ucLocal])
                                        let payTy = if ts.Kinds.[rCtor] = PhgTypeKind.Fun then ts.Data0.[rCtor] else -1
                                        ws.ScratchInts.[cc] <- payTy
                                    else
                                        ws.ScratchInts.[cc] <- -1
                                    cc <- cc + 1
                            if cc > 0 then
                                layouts.SetUnionLayout(ts, tyId, ReadOnlySpan<int>(ws.ScratchInts, 0, cc))

            // Compute ABI size & alignment for every remaining concrete TypeId in PhgTypeStore
            let szArr = layouts.SizeBytes
            for tyId = 0 to ts.Count - 1 do
                if szArr.[tyId] < 0 then
                    layouts.ComputeTypeLayout(ts, tyId, 0) |> ignore

        // Settle NumericMeet[] & check CCS8011 RangeOverflow on conversion apps, typed exprs, and typed bindings
        let regBits = if platform.IsValid then platform.RegisterBits else 64
        let ptrBits = if platform.IsValid then platform.PointerBits else 64

        let convArr = ws.ConvertApps
        let convCnt = ws.ConvertAppCount
        for ci = 0 to convCnt - 1 do
            let g = convArr.[ci]
            let tag = itagF.[g]
            let op = PhgIntrinsicTag.opOf tag
            if op = PhgIntrinsicOp.CastInt || op = PhgIntrinsicOp.CastFloat then
                let f = int nfF.[g]
                let a = arenas.[f]
                let n = a.Nodes.[soF.[g]]
                if n.Right >= 0 && n.Right < a.NodeCount then
                    let argG = rev.FileNodeBases.[f] + n.Right
                    let fromTk = ts.KindOf(ntF.[argG])
                    let toTk = ts.KindOf(ntF.[g])
                    let struct (fNum, fBits, fSign, fFlt) = numericSpec regBits ptrBits fromTk
                    let struct (tNum, tBits, _tSign, tFlt) = numericSpec regBits ptrBits toTk
                    if fNum && tNum then
                        let mk = classifyMeetKind fBits fSign fFlt tBits tFlt
                        if mk <> PhgMeetKind.None then
                            nmF.[g] <- PhgNumericMeet(mk, byte fBits, byte tBits, fSign)
                    if tNum && not tFlt && Bitset.test rValF argG then
                        if not (intIntervalFits toTk rMinF.[argG] rMaxF.[argG]) then
                            ws.AddDiag(CompilerDiagCode.RangeOverflow, CompilerSeverity.Warning, f, soF.[g], 0)

        let typedCands = SimdScan.collectKind nkF sn NodeKind.ExprTyped simdIdx
        for ci = 0 to typedCands - 1 do
            let g = simdIdx.[ci]
            let f = int nfF.[g]
            let a = arenas.[f]
            let n = a.Nodes.[soF.[g]]
            if n.Left >= 0 && n.Left < a.NodeCount then
                let exprG = rev.FileNodeBases.[f] + n.Left
                let fromTk = ts.KindOf(ntF.[exprG])
                let toTk = ts.KindOf(ntF.[g])
                let struct (fNum, fBits, fSign, fFlt) = numericSpec regBits ptrBits fromTk
                let struct (tNum, tBits, _tSign, tFlt) = numericSpec regBits ptrBits toTk
                if fNum && tNum then
                    let mk = classifyMeetKind fBits fSign fFlt tBits tFlt
                    if mk <> PhgMeetKind.None then
                        nmF.[g] <- PhgNumericMeet(mk, byte fBits, byte tBits, fSign)
                if tNum && not tFlt && Bitset.test rValF exprG then
                    if not (intIntervalFits toTk rMinF.[exprG] rMaxF.[exprG]) then
                        ws.AddDiag(CompilerDiagCode.RangeOverflow, CompilerSeverity.Warning, f, soF.[g], 0)

        let bindCands = SimdScan.collectKind nkF sn NodeKind.Binding simdIdx
        for ci = 0 to bindCands - 1 do
            let g = simdIdx.[ci]
            let f = int nfF.[g]
            let a = arenas.[f]
            let bn = a.Nodes.[soF.[g]]
            if bn.Right >= 3 && a.Extra.[bn.Left + 2] >= 0 then
                let rhsLocal = a.Extra.[bn.Left + 1]
                if rhsLocal >= 0 && rhsLocal < a.NodeCount then
                    let rhsG = rev.FileNodeBases.[f] + rhsLocal
                    let fromTk = ts.KindOf(ntF.[rhsG])
                    let toTk = ts.KindOf(ntF.[g])
                    let struct (fNum, fBits, fSign, fFlt) = numericSpec regBits ptrBits fromTk
                    let struct (tNum, tBits, _tSign, tFlt) = numericSpec regBits ptrBits toTk
                    if fNum && tNum then
                        let mk = classifyMeetKind fBits fSign fFlt tBits tFlt
                        if mk <> PhgMeetKind.None then
                            nmF.[g] <- PhgNumericMeet(mk, byte fBits, byte tBits, fSign)
                    if tNum && not tFlt && Bitset.test rValF rhsG then
                        if not (intIntervalFits toTk rMinF.[rhsG] rMaxF.[rhsG]) then
                            ws.AddDiag(CompilerDiagCode.RangeOverflow, CompilerSeverity.Warning, f, soF.[g], 0)

        // --------------------------------------------------------------------
        // Pass S8: Exact Closure Environment Physical Slot Layout
        // --------------------------------------------------------------------
        if layoutReady && totalNodes > sn then
            for id = sn to totalNodes - 1 do
                if nkF.[id] = PhgEnrichmentKind.ClosureEnv then
                    let lambdaGid = parF.[id]
                    if lambdaGid >= 0 && lambdaGid < finalCsr.NodeCount then
                        let rowStart = finalCsr.RowOffsets.[lambdaGid]
                        let rowEnd = finalCsr.RowOffsets.[lambdaGid + 1]
                        let maxCaps = rowEnd - rowStart
                        if maxCaps > 0 then
                            ws.EnsureCapScratch(maxCaps)
                            let capNodes = ws.CapNodesScratch
                            let capTypes = ws.CapTypesScratch
                            let capMut = ws.CapMutScratch
                            let mutable capCnt = 0
                            for ei = rowStart to rowEnd - 1 do
                                if finalCsr.ColClasses.[ei] = PhgEdgeClass.Boundary &&
                                   finalCsr.ColRoles.[ei] = PhgEdgeRole.Capture then
                                    let defG = finalCsr.ColSources.[ei]
                                    // Deduplicate repeated references to the same captured binding
                                    let mutable dup = false
                                    let mutable k = 0
                                    while k < capCnt && not dup do
                                        if capNodes.[k] = defG then dup <- true
                                        k <- k + 1
                                    if not dup && defG >= 0 && defG < sn then
                                        let isMut =
                                            let dk = nkF.[defG]
                                            if dk = NodeKind.Binding then
                                                let df = int nfF.[defG]
                                                let fl = byte ((arenas.[df].Nodes.[soF.[defG]].Header >>> 8) &&& 0xFF)
                                                (fl &&& 2uy) <> 0uy
                                            else false
                                        capNodes.[capCnt] <- defG
                                        capTypes.[capCnt] <- ntF.[defG]
                                        capMut.[capCnt] <- if isMut then 1uy else 0uy
                                        capCnt <- capCnt + 1
                            layouts.AddClosureLayout(
                                id,
                                lambdaGid,
                                ts,
                                ReadOnlySpan<int>(capNodes, 0, capCnt),
                                ReadOnlySpan<int>(capTypes, 0, capCnt),
                                ReadOnlySpan<byte>(capMut, 0, capCnt)) |> ignore

        let finalRev =
            PhgRevision(
                rev.RevisionId,
                rev.FileCount,
                rev.FileNodeBases,
                rev.FileNodeCounts,
                sn,
                totalNodes,
                rev.RootNodes,
                revWs.NodeKind,
                revWs.NodeFile,
                revWs.SyntaxOrigin,
                revWs.Parent,
                revWs.ScopeOwner,
                revWs.RefTarget,
                revWs.NodeType,
                revWs.EscapeClass,
                revWs.DemandClass,
                revWs.Placement,
                revWs.SsaVersion,
                revWs.RangeMin,
                revWs.RangeMax,
                revWs.RangeValid,
                revWs.SelectedWidth,
                revWs.SelectedFlags,
                revWs.ElemSelectedWidth,
                revWs.RealRangeMin,
                revWs.RealRangeMax,
                revWs.RealRangeValid,
                revWs.Reachable,
                revWs.IntrinsicTag,
                revWs.StringPoolId,
                revWs.NumericMeet,
                revWs.Edges,
                edgeCount,
                rev.StructuralEdgeCount,
                rev.ReferenceEdgeCount,
                semanticEdgeCount,
                finalCsr,
                ts,
                revWs.Measures,
                revWs.Layouts,
                revWs.Strings,
                revWs.SrtpWitnesses,
                revWs.SrtpWitnessCount,
                revWs.Callables,
                revWs.Continuations,
                revWs.Decisions,
                revWs.Regions,
                revWs.Obligations,
                revWs.Boundaries,
                revWs.Grades,
                revWs.AccessRegions,
                rev.Reactive,
                revWs.Substrates,
                rev.SourceFingerprint
            )
        struct (finalRev, capturedDefs)
