module ClefCompilerService.ContractChecker

open System
open System.Collections.Generic
open System.Runtime.CompilerServices
open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgCsrGraph
open Fidelity.PHG.PhgBehavioralStores
open Fidelity.PHG.GeneratedBoundaryPlan
open Fidelity.PHG.PhgBoundaryStore
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker

// ============================================================================
// RFC 0004 Erasable Contracts Checker (Phase 1 & Phase 2)
// Spec: `spec/erasable-contracts.md`
// Proofs: `ClefSpec.Semantics.ErasableContracts` (Pillar 18, 0 axioms)
// Diagnostics: CCS8480..CCS8487, CCS8460
// ============================================================================

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private spanEq (s: ReadOnlySpan<byte>) (lit: byte[]) : bool =
    s.Length = lit.Length && s.SequenceEqual(ReadOnlySpan<byte>(lit))

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private tokSpanAt (arenas: ParseArena[]) (f: int) (tokIdx: int) : ReadOnlySpan<byte> =
    let a = &arenas.[f]
    if tokIdx >= 0 && tokIdx < a.TokenCount then a.TokenSpan(tokIdx) else ReadOnlySpan<byte>.Empty

[<Struct>]
type private CheckOutcome =
    | Proved
    | Refuted
    | Unsettled

/// Exact linear integer expression over Z: Const + sum(coeff_i * var_i).
/// Var IDs:
///   >= 0: canonical PHG node ID of binding / parameter
///   < 0:  synthetic property ID (e.g., length of collection `-(baseId + 1000000)`,
///         pre-state `Contract.old` `-(baseId + 2000000)`, or uninterpreted expr `-(g + 3000000)`)
[<Struct>]
type private LinExpr =
    val Const: int64
    val Terms: (int * int64)[]
    new(c: int64, terms: (int * int64)[]) = { Const = c; Terms = terms }

module private Lin =
    let constant (c: int64) = LinExpr(c, Array.empty)
    let var (v: int) = LinExpr(0L, [| (v, 1L) |])

    let combine (a: LinExpr) (scaleB: int64) (b: LinExpr) : LinExpr =
        let c = a.Const + scaleB * b.Const
        if a.Terms.Length = 0 && b.Terms.Length = 0 then LinExpr(c, Array.empty)
        else
            let acc = Dictionary<int, int64>(a.Terms.Length + b.Terms.Length)
            for (v, k) in a.Terms do acc.[v] <- k
            for (v, k) in b.Terms do
                let mutable prev = 0L
                if acc.TryGetValue(v, &prev) then
                    let s = prev + scaleB * k
                    if s = 0L then acc.Remove(v) |> ignore else acc.[v] <- s
                else
                    let s = scaleB * k
                    if s <> 0L then acc.[v] <- s
            if acc.Count = 0 then LinExpr(c, Array.empty)
            else
                let arr = Array.zeroCreate<int * int64> acc.Count
                let mutable i = 0
                for kv in acc do
                    arr.[i] <- (kv.Key, kv.Value)
                    i <- i + 1
                Array.sortInPlaceBy fst arr
                LinExpr(c, arr)

    let add a b = combine a 1L b
    let sub a b = combine a -1L b

    let scale (k: int64) (a: LinExpr) : LinExpr =
        if k = 0L then constant 0L
        elif k = 1L then a
        else
            let arr = Array.init a.Terms.Length (fun i -> let (v, c) = a.Terms.[i] in (v, c * k))
            LinExpr(a.Const * k, arr)

    let isConst (a: LinExpr) = a.Terms.Length = 0

    let key (a: LinExpr) : string =
        if a.Terms.Length = 0 then string a.Const
        else
            let sb = System.Text.StringBuilder(32)
            for (v, c) in a.Terms do
                sb.Append(v).Append('*').Append(c).Append('+') |> ignore
            sb.Append(a.Const).ToString()

    /// Normalized linear key ignoring constant offset (for comparing `e <= k1` vs `e <= k2`).
    let termsKey (a: LinExpr) : string =
        if a.Terms.Length = 0 then ""
        else
            let sb = System.Text.StringBuilder(24)
            for (v, c) in a.Terms do
                sb.Append(v).Append('*').Append(c).Append(';') |> ignore
            sb.ToString()

/// Exact relational/interval/predicate fact environment over Z.
type private FactEnv() =
    /// Lower bound per var: v >= lo
    let loMap = Dictionary<int, int64>()
    /// Upper bound per var: v <= hi
    let hiMap = Dictionary<int, int64>()
    /// Linear upper bounds: terms(e) <= k  (i.e. e.Terms <= k)
    let linLe = Dictionary<string, int64>()
    /// Linear disequalities: terms(e) <> k (i.e. e.Terms <> k)
    let linNeq = Dictionary<string, HashSet<int64>>()
    /// Symbolic variable equalities: var -> LinExpr
    let symEq = Dictionary<int, LinExpr>()
    /// Exact structural/named predicate keys known to hold
    let knownPreds = HashSet<string>()
    /// Exact structural/named predicate keys known to be false
    let refutedPreds = HashSet<string>()
    /// Quantified collection facts: collection var ID -> ResizeArray of predicate PHG node IDs
    let collForall = Dictionary<int, ResizeArray<int>>()

    member _.LoMap = loMap
    member _.HiMap = hiMap
    member _.LinLe = linLe
    member _.LinNeq = linNeq
    member _.SymEq = symEq
    member _.KnownPreds = knownPreds
    member _.RefutedPreds = refutedPreds
    member _.CollForall = collForall

    member _.Clone() : FactEnv =
        let c = FactEnv()
        for kv in loMap do c.LoMap.[kv.Key] <- kv.Value
        for kv in hiMap do c.HiMap.[kv.Key] <- kv.Value
        for kv in linLe do c.LinLe.[kv.Key] <- kv.Value
        for kv in linNeq do c.LinNeq.[kv.Key] <- HashSet<int64>(kv.Value)
        for kv in symEq do c.SymEq.[kv.Key] <- kv.Value
        for s in knownPreds do c.KnownPreds.Add(s) |> ignore
        for s in refutedPreds do c.RefutedPreds.Add(s) |> ignore
        for kv in collForall do c.CollForall.[kv.Key] <- ResizeArray<int>(kv.Value)
        c

    member private _.TightenBounds(v: int) =
        if linNeq.Count = 0 then ()
        else
            let kPos = string v + "*1;"
            let mutable hs : HashSet<int64> = null
            if linNeq.TryGetValue(kPos, &hs) && hs.Count > 0 then
                let mutable lo = 0L
                if loMap.TryGetValue(v, &lo) then
                    let mutable steps = 0
                    while steps < 8 && lo < Int64.MaxValue && hs.Contains(lo) do
                        lo <- lo + 1L
                        steps <- steps + 1
                    loMap.[v] <- lo
                    if lo <> Int64.MinValue then
                        let kNeg = string v + "*-1;"
                        let mutable prev = 0L
                        if not (linLe.TryGetValue(kNeg, &prev)) || -lo < prev then linLe.[kNeg] <- -lo
                let mutable hi = 0L
                if hiMap.TryGetValue(v, &hi) then
                    let mutable steps = 0
                    while steps < 8 && hi > Int64.MinValue && hs.Contains(hi) do
                        hi <- hi - 1L
                        steps <- steps + 1
                    hiMap.[v] <- hi
                    let mutable prev = 0L
                    if not (linLe.TryGetValue(kPos, &prev)) || hi < prev then linLe.[kPos] <- hi

    member this.AddVarLo(v: int, lo: int64) =
        let mutable cur = 0L
        if loMap.TryGetValue(v, &cur) then
            if lo > cur then loMap.[v] <- lo
        else loMap.[v] <- lo
        this.TightenBounds(v)

    member this.AddVarHi(v: int, hi: int64) =
        let mutable cur = 0L
        if hiMap.TryGetValue(v, &cur) then
            if hi < cur then hiMap.[v] <- hi
        else hiMap.[v] <- hi
        this.TightenBounds(v)

    member this.AddLinLe(e: LinExpr) =
        // e <= 0  <=>  e.Terms <= -e.Const
        if e.Const = Int64.MinValue then ()
        else
            if e.Terms.Length = 1 then
                let (v, coeff) = e.Terms.[0]
                let rhs = -e.Const
                if coeff = 1L then this.AddVarHi(v, rhs)
                elif coeff = -1L then this.AddVarLo(v, -rhs)
                elif coeff > 0L then
                    let q = if rhs >= 0L then rhs / coeff else -((-rhs + coeff - 1L) / coeff)
                    this.AddVarHi(v, q)
                elif coeff < 0L then
                    let ac = -coeff
                    let negR = -rhs
                    let q = if negR >= 0L then (negR + ac - 1L) / ac else -((-negR) / ac)
                    this.AddVarLo(v, q)
            if e.Terms.Length > 0 then
                let k = Lin.termsKey e
                let bound = -e.Const
                let mutable prev = 0L
                if linLe.TryGetValue(k, &prev) then
                    if bound < prev then linLe.[k] <- bound
                else linLe.[k] <- bound

    member this.AddLinEq(e: LinExpr) =
        // e = 0  <=>  e <= 0 && -e <= 0
        let r = this.Resolve(e)
        if r.Const = Int64.MinValue then ()
        else
            this.AddLinLe(r)
            this.AddLinLe(Lin.scale -1L r)
            if r.Terms.Length = 1 && (snd r.Terms.[0] = 1L || snd r.Terms.[0] = -1L) then
                let (v, c) = r.Terms.[0]
                let valC = if c = 1L then -r.Const else r.Const
                symEq.[v] <- Lin.constant valC
            elif r.Terms.Length = 2 then
                let (v0, c0) = r.Terms.[0]
                let (v1, c1) = r.Terms.[1]
                // Acyclic canonical orientation: larger var ID -> smaller var ID (terms are sorted by var ID!)
                if (c0 = 1L && c1 = -1L) || (c0 = -1L && c1 = 1L) then
                    // r = c0*v0 + c1*v1 + Const = 0  =>  v1 = v0 + (if c1 = -1 then Const else -Const)
                    let delta = if c1 = -1L then r.Const else -r.Const
                    symEq.[v1] <- Lin.add (Lin.var v0) (Lin.constant delta)
                    // Also propagate existing bounds between v0 and v1 immediately!
                    let mutable b = 0L
                    if loMap.TryGetValue(v1, &b) then this.AddVarLo(v0, b - delta)
                    if hiMap.TryGetValue(v1, &b) then this.AddVarHi(v0, b - delta)
                    if loMap.TryGetValue(v0, &b) then this.AddVarLo(v1, b + delta)
                    if hiMap.TryGetValue(v0, &b) then this.AddVarHi(v1, b + delta)

    member this.AddLinNeq(e: LinExpr) =
        // e <> 0  <=>  e.Terms <> -e.Const  and  (-e).Terms <> e.Const
        let r = this.Resolve(e)
        if r.Terms.Length > 0 && r.Const <> Int64.MinValue then
            let addOne (expr: LinExpr) =
                let k = Lin.termsKey expr
                let mutable hs : HashSet<int64> = null
                if not (linNeq.TryGetValue(k, &hs)) then
                    hs <- HashSet<int64>()
                    linNeq.[k] <- hs
                hs.Add(-expr.Const) |> ignore
            addOne r
            addOne (Lin.scale -1L r)
            // Integer tightening: if `v <> k`, tighten `loMap.[v]`/`hiMap.[v]`!
            if r.Terms.Length = 1 && (snd r.Terms.[0] = 1L || snd r.Terms.[0] = -1L) then
                this.TightenBounds(fst r.Terms.[0])

    member _.AddSymEq(v: int, rhs: LinExpr) =
        // Avoid self-referential cycle
        let mutable selfRef = false
        for (tv, _) in rhs.Terms do if tv = v then selfRef <- true
        if not selfRef then symEq.[v] <- rhs

    member _.AddCollectionForall(collVar: int, predNode: int) =
        let mutable lst : ResizeArray<int> = null
        if not (collForall.TryGetValue(collVar, &lst)) then
            lst <- ResizeArray<int>(2)
            collForall.[collVar] <- lst
        if not (lst.Contains(predNode)) then lst.Add(predNode)

    member _.DropMutated(mutVars: HashSet<int>) =
        for v in mutVars do
            loMap.Remove(v) |> ignore
            hiMap.Remove(v) |> ignore
            symEq.Remove(v) |> ignore
        // Drop any linear/predicate facts mentioning a mutated variable
        let dropKeys (keys: seq<string>) =
            let toRemove = ResizeArray<string>()
            for k in keys do
                let mutable hit = false
                for v in mutVars do
                    if k.Contains(string v + "*") || k.Contains("#" + string v + ";") then hit <- true
                if hit then toRemove.Add(k)
            toRemove
        for k in dropKeys linLe.Keys do linLe.Remove(k) |> ignore
        for k in dropKeys linNeq.Keys do linNeq.Remove(k) |> ignore
        for k in dropKeys knownPreds do knownPreds.Remove(k) |> ignore
        for k in dropKeys refutedPreds do refutedPreds.Remove(k) |> ignore

    /// Resolve symbolic variable substitutions in `e` up to bounded depth 6.
    member _.Resolve(e: LinExpr) : LinExpr =
        let mutable cur = e
        let mutable step = 0
        let mutable changed = true
        while changed && step < 6 do
            changed <- false
            step <- step + 1
            let mutable next = Lin.constant cur.Const
            for (v, coeff) in cur.Terms do
                let mutable sub : LinExpr = Unchecked.defaultof<LinExpr>
                if symEq.TryGetValue(v, &sub) then
                    next <- Lin.combine next coeff sub
                    changed <- true
                else
                    next <- Lin.combine next coeff (Lin.var v)
            cur <- next
        cur

    /// Compute interval [lo, hi] of a resolved linear expression if all terms have bounds.
    member this.TryInterval(e: LinExpr) : struct (bool * int64 * int64) =
        let r = this.Resolve(e)
        let mutable lo = r.Const
        let mutable hi = r.Const
        let mutable ok = true
        let mutable i = 0
        while ok && i < r.Terms.Length do
            let (v, coeff) = r.Terms.[i]
            let mutable vlo = 0L
            let mutable vhi = 0L
            let hasLo = loMap.TryGetValue(v, &vlo)
            let hasHi = hiMap.TryGetValue(v, &vhi)
            let safeMul = (abs coeff <= 1L) || (abs vlo < 1_000_000_000_000L && abs vhi < 1_000_000_000_000L && abs coeff < 1_000_000L)
            if hasLo && hasHi && safeMul then
                if coeff > 0L then
                    lo <- lo + coeff * vlo
                    hi <- hi + coeff * vhi
                else
                    lo <- lo + coeff * vhi
                    hi <- hi + coeff * vlo
            else ok <- false
            i <- i + 1
        struct (ok, lo, hi)

    /// Try upper bound `e <= hi` even when only one-sided bounds exist.
    member this.TryUpperBound(e: LinExpr) : struct (bool * int64) =
        let r = this.Resolve(e)
        if r.Terms.Length = 0 then struct (true, r.Const)
        else
            let k = Lin.termsKey r
            let mutable bestOk = false
            let mutable bestHi = Int64.MaxValue
            let mutable stored = 0L
            if linLe.TryGetValue(k, &stored) then
                bestOk <- true
                bestHi <- r.Const + stored
            // Always also check one-sided term bounds (with 1-hop closure) and take the TIGHTER bound!
            let trySingleTermUpper (v: int) (coeff: int64) : struct (bool * int64) =
                let mutable b = 0L
                if coeff > 0L then
                    if hiMap.TryGetValue(v, &b) && (coeff = 1L || (abs b < 1_000_000_000_000L && coeff < 1_000_000L)) then
                        struct (true, coeff * b)
                    else
                        let mutable bOk = false
                        let mutable bVal = Int64.MaxValue
                        let patPos = string v + "*1"
                        for kv in linLe do
                            let parts = kv.Key.Split(';', StringSplitOptions.RemoveEmptyEntries)
                            if parts.Length = 2 && (parts.[0] = patPos || parts.[1] = patPos) then
                                let other = if parts.[0] = patPos then parts.[1] else parts.[0]
                                if other.EndsWith("*-1") then
                                    let mutable pivot = 0
                                    let mutable pHi = 0L
                                    if Int32.TryParse(other.Substring(0, other.Length - 3), &pivot) && hiMap.TryGetValue(pivot, &pHi) then
                                        let cand = pHi + kv.Value
                                        if not bOk || cand < bVal then bOk <- true; bVal <- cand
                        if bOk && (coeff = 1L || (abs bVal < 1_000_000_000_000L && coeff < 1_000_000L)) then
                            struct (true, coeff * bVal)
                        else struct (false, 0L)
                else
                    let ac = -coeff
                    if loMap.TryGetValue(v, &b) && (ac = 1L || (abs b < 1_000_000_000_000L && ac < 1_000_000L)) then
                        struct (true, coeff * b)
                    else
                        let mutable bOk = false
                        let mutable bVal = Int64.MinValue
                        let patNeg = string v + "*-1"
                        for kv in linLe do
                            let parts = kv.Key.Split(';', StringSplitOptions.RemoveEmptyEntries)
                            if parts.Length = 2 && (parts.[0] = patNeg || parts.[1] = patNeg) then
                                let other = if parts.[0] = patNeg then parts.[1] else parts.[0]
                                if other.EndsWith("*1") then
                                    let mutable pivot = 0
                                    let mutable pLo = 0L
                                    if Int32.TryParse(other.Substring(0, other.Length - 2), &pivot) && loMap.TryGetValue(pivot, &pLo) then
                                        let cand = pLo - kv.Value
                                        if not bOk || cand > bVal then bOk <- true; bVal <- cand
                        if bOk && (ac = 1L || (abs bVal < 1_000_000_000_000L && ac < 1_000_000L)) then
                            struct (true, coeff * bVal)
                        else struct (false, 0L)
            let mutable hi = r.Const
            let mutable ok = true
            let mutable i = 0
            while ok && i < r.Terms.Length do
                let (v, coeff) = r.Terms.[i]
                let struct (tok, tb) = trySingleTermUpper v coeff
                if tok then hi <- hi + tb else ok <- false
                i <- i + 1
            if ok && (not bestOk || hi < bestHi) then
                bestOk <- true
                bestHi <- hi
            if bestOk then struct (true, bestHi)
            else
                    // 2-hop difference transitivity: for `a - b`, look for pivot `p` with `a - p <= k1` and `p - b <= k2`
                    if r.Terms.Length = 2 then
                        let (v0, c0) = r.Terms.[0]
                        let (v1, c1) = r.Terms.[1]
                        if (c0 = 1L && c1 = -1L) || (c0 = -1L && c1 = 1L) then
                            let posV = if c0 = 1L then v0 else v1
                            let negV = if c0 = 1L then v1 else v0
                            let mutable bestFound = false
                            let mutable best = Int64.MaxValue
                            for kv in linLe do
                                // Match `posV*1;p*-1;` or `p*-1;posV*1;`
                                let keyStr = kv.Key
                                let p1 = string posV + "*1;"
                                if keyStr.Contains(p1) then
                                    let parts = keyStr.Split(';', StringSplitOptions.RemoveEmptyEntries)
                                    if parts.Length = 2 then
                                        let other = if parts.[0] = string posV + "*1" then parts.[1] else parts.[0]
                                        if other.EndsWith("*-1") then
                                            let pivotStr = other.Substring(0, other.Length - 3)
                                            let mutable pivot = 0
                                            if Int32.TryParse(pivotStr, &pivot) then
                                                let secondExpr = Lin.sub (Lin.var pivot) (Lin.var negV)
                                                let mutable k2 = 0L
                                                if linLe.TryGetValue(Lin.termsKey secondExpr, &k2) then
                                                    let cand = r.Const + kv.Value + k2
                                                    if not bestFound || cand < best then
                                                        bestFound <- true
                                                        best <- cand
                            if bestFound then struct (true, best) else struct (false, 0L)
                        else struct (false, 0L)
                    else struct (false, 0L)

    /// Check `e <= 0` in exact Z.
    member this.CheckLeZero(e: LinExpr) : CheckOutcome =
        let r = this.Resolve(e)
        if r.Terms.Length = 0 then
            if r.Const <= 0L then Proved else Refuted
        else
            let struct (hasHi, hi) = this.TryUpperBound(r)
            if hasHi && hi <= 0L then Proved
            else
                // Check negation: `-r <= -1` <=> `r >= 1`
                let negR = Lin.combine (Lin.scale -1L r) 1L (Lin.constant 0L)
                let struct (hasNegHi, negHi) = this.TryUpperBound(Lin.add negR (Lin.constant 1L))
                if hasNegHi && negHi <= 0L then Refuted
                else Unsettled

    /// Check `e = 0` in exact Z.
    member this.CheckEqZero(e: LinExpr) : CheckOutcome =
        let r = this.Resolve(e)
        if r.Terms.Length = 0 then
            if r.Const = 0L then Proved else Refuted
        else
            let le = this.CheckLeZero(r)
            let ge = this.CheckLeZero(Lin.scale -1L r)
            if le = Proved && ge = Proved then Proved
            elif le = Refuted || ge = Refuted then Refuted
            else
                // Check explicit disequality `r.Terms <> -r.Const`
                let k = Lin.termsKey r
                let mutable hs : HashSet<int64> = null
                if linNeq.TryGetValue(k, &hs) && hs.Contains(-r.Const) then Refuted
                else
                    // Check strict `< 0` or `> 0`
                    if this.CheckLeZero(Lin.add r (Lin.constant 1L)) = Proved ||
                       this.CheckLeZero(Lin.add (Lin.scale -1L r) (Lin.constant 1L)) = Proved then Refuted
                    else Unsettled

    /// Check `e <> 0` in exact Z.
    member this.CheckNeqZero(e: LinExpr) : CheckOutcome =
        match this.CheckEqZero(e) with
        | Proved -> Refuted
        | Refuted -> Proved
        | Unsettled -> Unsettled

/// Extracted contract summary for a function `Binding`, `ValDecl`, `RequireDecl`, or `ProveDecl`.
type private FnContractSummary =
    { OwnerNodeG: int
      DeclKind: byte        // LetDecl, ValDecl, RequireDecl, ProveDecl
      IsRec: bool
      IsExternVal: bool
      Params: int[]         // PHG node IDs of parameter PatNamed/PatTyped bindings
      ParamNames: string[]
      Requires: int[]       // PHG node IDs of ExprRequire clauses
      Ensures: (int * int * int)[] // (clauseG, retPatG or -1, predG)
      Decreases: int[]      // PHG node IDs of ExprDecreases clauses
      BodyRootG: int }      // Executable body PHG node ID (after leading preamble), or -1

/// Execute RFC 0004 Phase 1 & Phase 2 contract verification on `rev`.
let check (ws: CompilerWorkspace) (arenas: ParseArena[]) (rev: PhgRevision) : unit =
    let sn = rev.SyntaxNodeCount
    let revWs = ws.RevWs
    let contracts = revWs.Contracts
    contracts.Reset()
    if sn = 0 then ()
    else
        let nk = rev.NodeKind
        let nf = rev.NodeFile
        let so = rev.SyntaxOrigin
        let par = rev.Parent
        let refT = rev.RefTarget
        let intr = rev.IntrinsicTag
        let obligations = revWs.Obligations

        // AVX2 vectorized zero-allocation fast-path scan: exit immediately if compilation unit has no contracts at all!
        let hasAnyContract =
            SimdScan.anyKindRangeOr2 nk sn NodeKind.ExprRequire NodeKind.ExprDecreases NodeKind.RequireDecl NodeKind.ProveDecl ||
            SimdScan.anyIntrinsicMod2 intr sn PhgIntrinsicModule.Contract PhgIntrinsicModule.Contract
        if not hasAnyContract then ()
        else
            ws.EnsurePassScratch(sn)
            let simdIdx = ws.SimdScratch
            // Track which files & top-level decls contain any contract node so multi-file projects with 0 `fnContracts` skip contract-free decls!
            let hasContractInFile = Array.zeroCreate<bool> arenas.Length
            let hasContractInDecl = HashSet<int>()
            let markContractOrigin (g: int) =
                hasContractInFile.[int nf.[g]] <- true
                let mutable p = g
                let mutable steps = 0
                while p >= 0 && p < sn && steps < 64 do
                    let pk = nk.[p]
                    if pk = NodeKind.LetDecl || pk = NodeKind.DoDecl || pk = NodeKind.RequireDecl || pk = NodeKind.ProveDecl || pk = NodeKind.ValDecl then
                        hasContractInDecl.Add(p) |> ignore
                    p <- par.[p]
                    steps <- steps + 1
            let ccCnt = SimdScan.collectKindRange nk sn NodeKind.ExprRequire NodeKind.ExprDecreases simdIdx
            for ci = 0 to ccCnt - 1 do markContractOrigin simdIdx.[ci]
            let rpCnt = SimdScan.collectKind2 nk sn NodeKind.RequireDecl NodeKind.ProveDecl simdIdx
            for ri = 0 to rpCnt - 1 do markContractOrigin simdIdx.[ri]
            let ciCnt = SimdScan.collectIntrinsicMod2 intr sn PhgIntrinsicModule.Contract PhgIntrinsicModule.Contract simdIdx
            for ci = 0 to ciCnt - 1 do markContractOrigin simdIdx.[ci]

            // Pre-extract array refs once so hot recursive walkers NEVER copy 88-byte `ParseArena` structs onto the stack!
            let arenaNodes = Array.init arenas.Length (fun i -> arenas.[i].Nodes)
            let arenaExtra = Array.init arenas.Length (fun i -> arenas.[i].Extra)
            let arenaTokens = Array.init arenas.Length (fun i -> arenas.[i].Tokens)

            // ----------------------------------------------------------------
            // Helpers to inspect arena nodes & spans from global PHG node IDs
            // ----------------------------------------------------------------
            let addDiag (code: int) (g: int) =
                if g >= 0 && g < sn then
                    ws.AddDiag(code, CompilerSeverity.Error, int nf.[g], so.[g], 0)

            let getNode (g: int) : Node =
                let f = int nf.[g]
                arenaNodes.[f].[so.[g]]

            let toGlobal (f: int) (loc: int) : int =
                if loc < 0 then -1 else rev.FileNodeBases.[f] + loc

            let tokText (f: int) (tokIdx: int) : string =
                let a = &arenas.[f]
                if tokIdx >= 0 && tokIdx < a.TokenCount then a.TokenText(tokIdx) else ""

            let unwrapParen (g: int) : int =
                let mutable cur = g
                while cur >= 0 && cur < sn && nk.[cur] = NodeKind.ExprParen do
                    let f = int nf.[cur]
                    cur <- toGlobal f (arenaNodes.[f].[so.[cur]].Left)
                cur

            let isContractOldCall (g: int) : bool =
                if g < 0 || g >= sn || nk.[g] <> NodeKind.ExprApp then false
                else
                    let f = int nf.[g]
                    let fnG = toGlobal f (arenaNodes.[f].[so.[g]].Left)
                    if fnG >= 0 && fnG < sn && PhgIntrinsicTag.moduleOf intr.[fnG] = PhgIntrinsicModule.Contract then
                        let fnN = arenas.[int nf.[fnG]].Nodes.[so.[fnG]]
                        if nk.[fnG] = NodeKind.ExprLongIdent && fnN.Right >= 2 then
                            let mTok = arenas.[int nf.[fnG]].Extra.[fnN.Left + fnN.Right - 1]
                            spanEq (tokSpanAt arenas (int nf.[fnG]) mTok) "old"B
                        else false
                    else false

            let getPatParamVar (patG: int) : struct (int * string) =
                let mutable cur = patG
                let mutable steps = 0
                while cur >= 0 && cur < sn && steps < 4 && (nk.[cur] = NodeKind.PatParen || nk.[cur] = NodeKind.PatTyped) do
                    let f = int nf.[cur]
                    cur <- toGlobal f (arenaNodes.[f].[so.[cur]].Left)
                    steps <- steps + 1
                if cur >= 0 && cur < sn && nk.[cur] = NodeKind.PatNamed then
                    let f = int nf.[cur]
                    struct (cur, tokText f (arenaNodes.[f].[so.[cur]].Token))
                else struct (-1, "")

            let extractBindingParams (bG: int) : struct (int[] * string[]) =
                let f = int nf.[bG]
                let a = &arenas.[f]
                let bn = a.Nodes.[so.[bG]]
                if bn.Right < 1 then struct (Array.empty, Array.empty)
                else
                    let headLoc = a.Extra.[bn.Left]
                    if headLoc < 0 || headLoc >= a.NodeCount then struct (Array.empty, Array.empty)
                    else
                        let hn = a.Nodes.[headLoc]
                        let hfl = byte ((hn.Header >>> 8) &&& 0xFF)
                        if byte (hn.Header &&& 0xFF) = NodeKind.PatLongIdent && (hfl = 1uy || hfl = 2uy) && hn.Right >= 2 then
                            let pc = hn.Right - 1
                            let ids = Array.zeroCreate<int> pc
                            let names = Array.zeroCreate<string> pc
                            for i = 0 to pc - 1 do
                                let pG = toGlobal f (a.Extra.[hn.Left + 1 + i])
                                let struct (vid, nm) = getPatParamVar pG
                                ids.[i] <- vid
                                names.[i] <- nm
                            struct (ids, names)
                        else struct (Array.empty, Array.empty)

            let getBindingName (bG: int) : string =
                if bG < 0 || bG >= sn then ""
                else
                    let f = int nf.[bG]
                    let a = &arenas.[f]
                    let n = a.Nodes.[so.[bG]]
                    if nk.[bG] = NodeKind.ValDecl then
                        tokText f (n.Header >>> 16)
                    elif nk.[bG] = NodeKind.Binding && n.Right >= 1 then
                        let hp = a.Extra.[n.Left]
                        if hp >= 0 && hp < a.NodeCount then
                            let hn = a.Nodes.[hp]
                            let hk = byte (hn.Header &&& 0xFF)
                            let hfl = byte ((hn.Header >>> 8) &&& 0xFF)
                            if hk = NodeKind.PatLongIdent && (hfl = 1uy || hfl = 2uy) && hn.Right >= 1 then
                                let fnP = a.Extra.[hn.Left]
                                if fnP >= 0 && fnP < a.NodeCount then tokText f a.Nodes.[fnP].Token else ""
                            elif hk = NodeKind.PatNamed then tokText f hn.Token
                            else tokText f hn.Token
                        else ""
                    else ""

            // ----------------------------------------------------------------
            // Pass 1: Register Named `require` / `prove` declarations,
            //         compute function purity, extract function contract summaries,
            //         and validate placement rules (CCS8484) & erased-runtime gate (CCS8485)!
            // ----------------------------------------------------------------
            let fnContracts = Dictionary<int, FnContractSummary>()
            let impureBindings = HashSet<int>()
            let externValNodes = HashSet<int>()
            let validClauseNodes = HashSet<int>()
            let loopInvariantMap = Dictionary<int, ResizeArray<int>>()
            let loopDecreasesMap = Dictionary<int, ResizeArray<int>>()
            let loopBodyRootMap = Dictionary<int, int>()

            // Register all `RequireDecl` and `ProveDecl` bindings + detect extern `ValDecl`s (AVX2 SimdScan!)
            let declCnt = SimdScan.collectKind3 nk sn NodeKind.RequireDecl NodeKind.ProveDecl NodeKind.ValDecl simdIdx
            for di = 0 to declCnt - 1 do
                let g = simdIdx.[di]
                let k = nk.[g]
                if k = NodeKind.RequireDecl || k = NodeKind.ProveDecl then
                    let f = int nf.[g]
                    let a = &arenas.[f]
                    let n = a.Nodes.[so.[g]]
                    for j = 0 to n.Right - 1 do
                        let bG = toGlobal f (a.Extra.[n.Left + j])
                        if bG >= 0 && bG < sn then
                            if k = NodeKind.RequireDecl then contracts.AddNamedRequire(bG)
                            else contracts.AddNamedProve(bG)
                else
                    // Any module-level ValDecl outside SignatureDecl is an extern ValDecl
                    let p = par.[g]
                    if p < 0 || nk.[p] <> NodeKind.SignatureDecl then
                        externValNodes.Add(g) |> ignore

            // Extract leading contract preamble from a Binding body or Loop body
            let extractLeadingClauses (rootG: int) (isLoop: bool) (reqs: ResizeArray<int>) (enss: ResizeArray<int * int * int>) (invs: ResizeArray<int>) (decs: ResizeArray<int>) : int =
                let mutable cur = rootG
                let mutable cont = true
                while cont && cur >= 0 && cur < sn do
                    let k = nk.[cur]
                    if k = NodeKind.ExprSeq then
                        let f = int nf.[cur]
                        let n = arenaNodes.[f].[so.[cur]]
                        let lhs = toGlobal f n.Left
                        let rhs = toGlobal f n.Right
                        if lhs >= 0 && lhs < sn then
                            let lk = nk.[lhs]
                            if not isLoop && lk = NodeKind.ExprRequire then
                                validClauseNodes.Add(lhs) |> ignore
                                reqs.Add(lhs)
                                cur <- rhs
                            elif not isLoop && lk = NodeKind.ExprEnsure then
                                validClauseNodes.Add(lhs) |> ignore
                                let lf = int nf.[lhs]
                                let predG = toGlobal lf (arenaNodes.[lf].[so.[lhs]].Left)
                                if predG >= 0 && predG < sn && nk.[predG] = NodeKind.ExprLambda then
                                    let pf = int nf.[predG]
                                    let pn = arenaNodes.[pf].[so.[predG]]
                                    let rPat = if pn.Right >= 2 then toGlobal pf (arenaExtra.[pf].[pn.Left]) else -1
                                    let rBody = if pn.Right >= 1 then toGlobal pf (arenaExtra.[pf].[pn.Left + pn.Right - 1]) else -1
                                    enss.Add((lhs, rPat, rBody))
                                else
                                    enss.Add((lhs, -1, predG))
                                cur <- rhs
                            elif isLoop && lk = NodeKind.ExprInvariant then
                                validClauseNodes.Add(lhs) |> ignore
                                invs.Add(lhs)
                                cur <- rhs
                            elif lk = NodeKind.ExprDecreases then
                                validClauseNodes.Add(lhs) |> ignore
                                decs.Add(lhs)
                                cur <- rhs
                            else
                                cont <- false
                        else cont <- false
                    elif not isLoop && k = NodeKind.ExprRequire then
                        validClauseNodes.Add(cur) |> ignore
                        reqs.Add(cur)
                        cur <- -1; cont <- false
                    elif not isLoop && k = NodeKind.ExprEnsure then
                        validClauseNodes.Add(cur) |> ignore
                        let f = int nf.[cur]
                        let predG = toGlobal f (arenaNodes.[f].[so.[cur]].Left)
                        if predG >= 0 && predG < sn && nk.[predG] = NodeKind.ExprLambda then
                            let pf = int nf.[predG]
                            let pn = arenaNodes.[pf].[so.[predG]]
                            let rPat = if pn.Right >= 2 then toGlobal pf (arenaExtra.[pf].[pn.Left]) else -1
                            let rBody = if pn.Right >= 1 then toGlobal pf (arenaExtra.[pf].[pn.Left + pn.Right - 1]) else -1
                            enss.Add((cur, rPat, rBody))
                        else
                            enss.Add((cur, -1, predG))
                        cur <- -1; cont <- false
                    elif isLoop && k = NodeKind.ExprInvariant then
                        validClauseNodes.Add(cur) |> ignore
                        invs.Add(cur)
                        cur <- -1; cont <- false
                    elif k = NodeKind.ExprDecreases then
                        validClauseNodes.Add(cur) |> ignore
                        decs.Add(cur)
                        cur <- -1; cont <- false
                    else
                        cont <- false
                cur

            // Collect summaries for `Binding`, `ValDecl`, and loops (AVX2 SimdScan + scoped to contract-containing files + reused scratch lists!)
            let tmpReqs = ResizeArray<int>(4)
            let tmpEnss = ResizeArray<int * int * int>(4)
            let tmpInvs = ResizeArray<int>(4)
            let tmpDecs = ResizeArray<int>(4)
            let bvCnt = SimdScan.collectKind2 nk sn NodeKind.Binding NodeKind.ValDecl simdIdx
            for bvi = 0 to bvCnt - 1 do
                let g = simdIdx.[bvi]
                if hasContractInFile.[int nf.[g]] then
                    let k = nk.[g]
                    if k = NodeKind.Binding then
                        let p = par.[g]
                        let declKind = if p >= 0 && p < sn then nk.[p] else NodeKind.LetDecl
                        let f = int nf.[g]
                        let bn = arenaNodes.[f].[so.[g]]
                        if bn.Right >= 2 then
                            let rhsG = toGlobal f (arenaExtra.[f].[bn.Left + 1])
                            tmpReqs.Clear(); tmpEnss.Clear(); tmpInvs.Clear(); tmpDecs.Clear()
                            let bodyRoot = extractLeadingClauses rhsG false tmpReqs tmpEnss tmpInvs tmpDecs
                            if tmpReqs.Count > 0 || tmpEnss.Count > 0 || tmpDecs.Count > 0 ||
                               declKind = NodeKind.RequireDecl || declKind = NodeKind.ProveDecl then
                                let isRec =
                                    if p >= 0 && p < sn && (nk.[p] = NodeKind.LetDecl || nk.[p] = NodeKind.ProveDecl || nk.[p] = NodeKind.ExprLetOrUse) then
                                        let pf = int nf.[p]
                                        (byte ((arenaNodes.[pf].[so.[p]].Header >>> 8) &&& 0xFF) &&& 1uy) <> 0uy
                                    else false
                                let struct (pIds, pNames) = extractBindingParams g
                                fnContracts.[g] <-
                                    { OwnerNodeG = g
                                      DeclKind = declKind
                                      IsRec = isRec
                                      IsExternVal = false
                                      Params = pIds
                                      ParamNames = pNames
                                      Requires = tmpReqs.ToArray()
                                      Ensures = tmpEnss.ToArray()
                                      Decreases = tmpDecs.ToArray()
                                      BodyRootG = bodyRoot }
                                // Phase 2 rule: `prove rec` MUST have a `decreases` clause (CCS8486)!
                                if declKind = NodeKind.ProveDecl && isRec && tmpDecs.Count = 0 then
                                    addDiag CompilerDiagCode.LemmaMissingDecreases g
                                // Soundness (`T6`): non-function 0-param value bindings (`let x = require false; 1`) cannot declare `require`/`decreases` (`CCS8484`)!
                                if (declKind = NodeKind.LetDecl || declKind = NodeKind.ExprLetOrUse) && pIds.Length = 0 then
                                    for rc in tmpReqs do addDiag CompilerDiagCode.ContractInvalidPlacement rc
                                    for dc in tmpDecs do addDiag CompilerDiagCode.ContractInvalidPlacement dc
                    else
                        let f = int nf.[g]
                        let a = &arenas.[f]
                        let vn = a.Nodes.[so.[g]]
                        let fl = byte ((vn.Header >>> 8) &&& 0xFF)
                        if (fl &&& 64uy) <> 0uy && vn.Right >= 5 then
                            tmpReqs.Clear(); tmpEnss.Clear()
                            for cj = 4 to vn.Right - 1 do
                                let cG = toGlobal f (a.Extra.[vn.Left + cj])
                                if cG >= 0 && cG < sn then
                                    if nk.[cG] = NodeKind.ExprRequire then
                                        validClauseNodes.Add(cG) |> ignore
                                        tmpReqs.Add(cG)
                                    elif nk.[cG] = NodeKind.ExprEnsure then
                                        validClauseNodes.Add(cG) |> ignore
                                        let cf = int nf.[cG]
                                        let predG = toGlobal cf (arenaNodes.[cf].[so.[cG]].Left)
                                        if predG >= 0 && predG < sn && nk.[predG] = NodeKind.ExprLambda then
                                            let pf = int nf.[predG]
                                            let pn = arenaNodes.[pf].[so.[predG]]
                                            let rPat = if pn.Right >= 2 then toGlobal pf (arenaExtra.[pf].[pn.Left]) else -1
                                            let rBody = if pn.Right >= 1 then toGlobal pf (arenaExtra.[pf].[pn.Left + pn.Right - 1]) else -1
                                            tmpEnss.Add((cG, rPat, rBody))
                                        else
                                            tmpEnss.Add((cG, -1, predG))
                            let headLoc = a.Extra.[vn.Left]
                            let struct (pIds, pNames) =
                                if headLoc >= 0 && headLoc < a.NodeCount then
                                    let hn = a.Nodes.[headLoc]
                                    let hfl = byte ((hn.Header >>> 8) &&& 0xFF)
                                    if byte (hn.Header &&& 0xFF) = NodeKind.PatLongIdent && (hfl = 1uy || hfl = 2uy) && hn.Right >= 2 then
                                        let pc = hn.Right - 1
                                        let ids = Array.zeroCreate<int> pc
                                        let names = Array.zeroCreate<string> pc
                                        for i = 0 to pc - 1 do
                                            let pG = toGlobal f (a.Extra.[hn.Left + 1 + i])
                                            let struct (vid, nm) = getPatParamVar pG
                                            ids.[i] <- vid
                                            names.[i] <- nm
                                        struct (ids, names)
                                    else struct (Array.empty, Array.empty)
                                else struct (Array.empty, Array.empty)
                            let isExt = externValNodes.Contains(g)
                            fnContracts.[g] <-
                                { OwnerNodeG = g
                                  DeclKind = NodeKind.ValDecl
                                  IsRec = false
                                  IsExternVal = isExt
                                  Params = pIds
                                  ParamNames = pNames
                                  Requires = tmpReqs.ToArray()
                                  Ensures = tmpEnss.ToArray()
                                  Decreases = Array.empty
                                  BodyRootG = -1 }
                            if isExt then
                                for (cG, rPat, predG) in tmpEnss do
                                    contracts.AddClause(g, cG, predG, -1, PhgContractClauseKind.Ensure, PhgContractDischarge.AssumedBoundary, (if rPat >= 0 then 1uy else 0uy), rPat) |> ignore

            let loopCnt = SimdScan.collectKind4 nk sn NodeKind.ExprWhile NodeKind.ExprWhileBang NodeKind.ExprFor NodeKind.ExprForEach simdIdx
            for li = 0 to loopCnt - 1 do
                let g = simdIdx.[li]
                if hasContractInFile.[int nf.[g]] then
                    let k = nk.[g]
                    let f = int nf.[g]
                    let a = &arenas.[f]
                    let ln = a.Nodes.[so.[g]]
                    let rawBodyG =
                        if k = NodeKind.ExprWhile || k = NodeKind.ExprWhileBang then toGlobal f ln.Right
                        elif k = NodeKind.ExprFor && ln.Right >= 4 then toGlobal f (a.Extra.[ln.Left + 3])
                        elif k = NodeKind.ExprForEach && ln.Right >= 3 then toGlobal f (a.Extra.[ln.Left + 2])
                        else -1
                    if rawBodyG >= 0 && rawBodyG < sn then
                        tmpReqs.Clear(); tmpEnss.Clear(); tmpInvs.Clear(); tmpDecs.Clear()
                        let bodyRoot = extractLeadingClauses rawBodyG true tmpReqs tmpEnss tmpInvs tmpDecs
                        if tmpInvs.Count > 0 || tmpDecs.Count > 0 then
                            loopInvariantMap.[g] <- ResizeArray<int>(tmpInvs)
                            loopDecreasesMap.[g] <- ResizeArray<int>(tmpDecs)
                            loopBodyRootMap.[g] <- bodyRoot

            // Validate placement rules (`CCS8484`):
            //   - Any ExprRequire/ExprEnsure/ExprInvariant/ExprDecreases NOT in validClauseNodes -> CCS8484
            //   - Any ExprCheck with `else` (`Right >= 0`) that is NOT the Left child of an ExprSeq -> CCS8484
            //   - Any `Contract.old` NOT inside an ExprEnsure -> CCS8484
            let isInsideNodeKind (g: int) (targetKind: byte) : bool =
                let mutable cur = par.[g]
                let mutable found = false
                let mutable steps = 0
                while cur >= 0 && cur < sn && steps < 64 && not found do
                    if nk.[cur] = targetKind then found <- true
                    cur <- par.[cur]
                    steps <- steps + 1
                found

            let classifyContractContext (g: int) : int =
                // Returns:
                //   3 = inside ExprProve or ProveDecl
                //   2 = inside ExprCheck.Left (predicate)
                //   1 = inside ExprRequire/ExprEnsure/ExprInvariant/ExprDecreases/RequireDecl
                //   0 = ordinary runtime code (including ExprCheck.Right!)
                let mutable cur = g
                let mutable prev = -1
                let mutable res = 0
                let mutable steps = 0
                while cur >= 0 && cur < sn && steps < 64 && res = 0 do
                    let ck = nk.[cur]
                    if ck = NodeKind.ExprProve || ck = NodeKind.ProveDecl then res <- 3
                    elif ck = NodeKind.ExprRequire || ck = NodeKind.ExprEnsure ||
                         ck = NodeKind.ExprInvariant || ck = NodeKind.ExprDecreases ||
                         ck = NodeKind.RequireDecl then res <- 1
                    elif ck = NodeKind.ExprCheck then
                        let f = int nf.[cur]
                        let leftG = toGlobal f (arenaNodes.[f].[so.[cur]].Left)
                        if prev = leftG then res <- 2
                        else steps <- 64 // Inside `else` branch -> runtime code!
                    prev <- cur
                    cur <- par.[cur]
                    steps <- steps + 1
                res

            // Validate placement rules (`CCS8484`) & erased-runtime gate (`CCS8485`) via AVX2 SimdScan!
            let clauseCnt = SimdScan.collectKindRange nk sn NodeKind.ExprRequire NodeKind.ExprDecreases simdIdx
            for ci = 0 to clauseCnt - 1 do
                let g = simdIdx.[ci]
                let k = nk.[g]
                if (k = NodeKind.ExprRequire || k = NodeKind.ExprEnsure ||
                    k = NodeKind.ExprInvariant || k = NodeKind.ExprDecreases) && not (validClauseNodes.Contains(g)) then
                    addDiag CompilerDiagCode.ContractInvalidPlacement g
                elif k = NodeKind.ExprCheck then
                    // Soundness: dynamic `check` is FORBIDDEN inside erased `ProveDecl` / `RequireDecl` (would never run at runtime!)
                    if isInsideNodeKind g NodeKind.ProveDecl || isInsideNodeKind g NodeKind.RequireDecl then
                        addDiag CompilerDiagCode.ContractInvalidPlacement g
                    let f = int nf.[g]
                    let elseLoc = arenaNodes.[f].[so.[g]].Right
                    if elseLoc >= 0 then
                        let p = par.[g]
                        let hasContinuation =
                            if p >= 0 && p < sn && nk.[p] = NodeKind.ExprSeq then
                                let pf = int nf.[p]
                                toGlobal pf (arenaNodes.[pf].[so.[p]].Left) = g
                            else false
                        if not hasContinuation then
                            addDiag CompilerDiagCode.ContractInvalidPlacement g
            let cOldCnt = SimdScan.collectIntrinsicMod2 intr sn PhgIntrinsicModule.Contract PhgIntrinsicModule.Contract simdIdx
            for coi = 0 to cOldCnt - 1 do
                let g = simdIdx.[coi]
                if not (isInsideNodeKind g NodeKind.ExprEnsure) then
                    addDiag CompilerDiagCode.ContractInvalidPlacement g
            if rpCnt > 0 then
                let idGateCnt = SimdScan.collectKind2 nk sn NodeKind.ExprIdent NodeKind.ExprLongIdent simdIdx
                for igi = 0 to idGateCnt - 1 do
                    let g = simdIdx.[igi]
                    let rt = refT.[g]
                    if rt >= 0 && rt < sn then
                        if contracts.IsNamedRequire(rt) then
                            let ctx = classifyContractContext g
                            if ctx = 0 then
                                addDiag CompilerDiagCode.ErasedContractAtRuntime g
                        elif contracts.IsNamedProve(rt) then
                            let ctx = classifyContractContext g
                            if ctx <> 3 then
                                addDiag CompilerDiagCode.ErasedContractAtRuntime g

            // ----------------------------------------------------------------
            // Pass 2: Purity analysis (`CCS8480`)
            // ----------------------------------------------------------------
            let isImpureIntrinsicMod (m: byte) : bool =
                m = PhgIntrinsicModule.Sys || m = PhgIntrinsicModule.Mmio ||
                m = PhgIntrinsicModule.Atomic || m = PhgIntrinsicModule.Actor ||
                m = PhgIntrinsicModule.Ariel || m = PhgIntrinsicModule.Mbs ||
                m = PhgIntrinsicModule.Nss || m = PhgIntrinsicModule.CredAuth ||
                m = PhgIntrinsicModule.Js || m = PhgIntrinsicModule.Gpu ||
                m = PhgIntrinsicModule.Hw || m = PhgIntrinsicModule.Reactive

            let isDirectlyImpureNode (g: int) : bool =
                let k = nk.[g]
                if k = NodeKind.ExprSet || k = NodeKind.ExprLongIdentSet ||
                   k = NodeKind.ExprDotSet || k = NodeKind.ExprIndexSet then true
                elif isImpureIntrinsicMod (PhgIntrinsicTag.moduleOf intr.[g]) then true
                else
                    let mutable impure = false
                    if k = NodeKind.ExprLongIdent then
                        let f = int nf.[g]
                        let a = &arenas.[f]
                        let n = a.Nodes.[so.[g]]
                        if n.Right >= 2 then
                            let mSpan = tokSpanAt arenas f (a.Extra.[n.Left])
                            let opSpan = tokSpanAt arenas f (a.Extra.[n.Left + n.Right - 1])
                            if spanEq mSpan "Console"B || spanEq mSpan "IO"B || spanEq mSpan "File"B then
                                impure <- true
                            elif (spanEq mSpan "Array"B || spanEq mSpan "View"B || spanEq mSpan "BorrowedView"B) &&
                                 (spanEq opSpan "set"B || spanEq opSpan "fill"B || spanEq opSpan "blit"B || spanEq opSpan "sortInPlace"B) then
                                impure <- true
                    if not impure && (k = NodeKind.ExprIdent || k = NodeKind.ExprLongIdent) then
                        let rt = refT.[g]
                        if rt >= 0 && externValNodes.Contains(rt) then impure <- true
                    impure

            // Mark directly impure FUNCTION bindings (not already-evaluated local `let r = impureCall ()` value bindings!)
            let isFunctionBinding (bG: int) : bool =
                if bG < 0 || bG >= sn || nk.[bG] <> NodeKind.Binding then false
                else
                    let bf = int nf.[bG]
                    let ba = &arenas.[bf]
                    let bn = ba.Nodes.[so.[bG]]
                    if bn.Right < 2 then false
                    else
                        let hp = ba.Extra.[bn.Left]
                        let rhs = ba.Extra.[bn.Left + 1]
                        let hasParams =
                            hp >= 0 && hp < ba.NodeCount &&
                            byte (ba.Nodes.[hp].Header &&& 0xFF) = NodeKind.PatLongIdent &&
                            (let hfl = byte ((ba.Nodes.[hp].Header >>> 8) &&& 0xFF) in hfl = 1uy || hfl = 2uy) &&
                            ba.Nodes.[hp].Right >= 2
                        let rhsIsLam =
                            rhs >= 0 && rhs < ba.NodeCount &&
                            (let rk = byte (ba.Nodes.[rhs].Header &&& 0xFF) in rk = NodeKind.ExprLambda || rk = NodeKind.ExprMatchLambda)
                        hasParams || rhsIsLam

            let findEnclosingFnBinding (g: int) : int =
                let mutable cur = par.[g]
                let mutable found = -1
                let mutable steps = 0
                while cur >= 0 && cur < sn && steps < 64 && found < 0 do
                    if nk.[cur] = NodeKind.Binding && isFunctionBinding cur then found <- cur
                    cur <- par.[cur]
                    steps <- steps + 1
                found

            let findEnclosingBinding (g: int) : int =
                let mutable cur = par.[g]
                let mutable found = -1
                let mutable steps = 0
                while cur >= 0 && cur < sn && steps < 64 && found < 0 do
                    if nk.[cur] = NodeKind.Binding then found <- cur
                    cur <- par.[cur]
                    steps <- steps + 1
                found

            // Collect all `let mutable` bindings & non-total `let rec` bindings in ONE AVX2 SimdScan over `Binding`s!
            let mutableBindings = HashSet<int>()
            let bindCnt = SimdScan.collectKind nk sn NodeKind.Binding simdIdx
            for bi = 0 to bindCnt - 1 do
                let g = simdIdx.[bi]
                let bf = int nf.[g]
                let bn = arenaNodes.[bf].[so.[g]]
                let isMut = (byte ((bn.Header >>> 8) &&& 0xFF) &&& 2uy) <> 0uy
                if isMut then
                    mutableBindings.Add(g) |> ignore
                    if bn.Right >= 1 then
                        let headPatG = toGlobal bf (arenaExtra.[bf].[bn.Left])
                        let struct (pVid, _) = getPatParamVar headPatG
                        if pVid >= 0 then mutableBindings.Add(pVid) |> ignore
                let p = par.[g]
                if p >= 0 && p < sn && (nk.[p] = NodeKind.LetDecl || nk.[p] = NodeKind.ExprLetOrUse) then
                    let pf = int nf.[p]
                    let isRec = (byte ((arenaNodes.[pf].[so.[p]].Header >>> 8) &&& 0xFF) &&& 1uy) <> 0uy
                    if isRec then
                        let mutable sum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                        let hasDec = fnContracts.TryGetValue(g, &sum) && sum.Decreases.Length > 0
                        if not hasDec then impureBindings.Add(g) |> ignore

            // AVX2 SimdScan for `while` / `while!` loops without `decreases`
            let whileCnt = SimdScan.collectKind2 nk sn NodeKind.ExprWhile NodeKind.ExprWhileBang simdIdx
            for wi = 0 to whileCnt - 1 do
                let g = simdIdx.[wi]
                let mutable decs : ResizeArray<int> = null
                let hasDec = loopDecreasesMap.TryGetValue(g, &decs) && decs.Count > 0
                if not hasDec then
                    let eb = findEnclosingFnBinding g
                    if eb >= 0 then impureBindings.Add(eb) |> ignore
                    if isInsideNodeKind g NodeKind.ProveDecl then
                        addDiag CompilerDiagCode.LemmaMissingDecreases g

            // AVX2 SimdScan for directly impure nodes (mutations + non-zero intrinsics + extern val refs)
            let mutSetCnt = SimdScan.collectKind4 nk sn NodeKind.ExprSet NodeKind.ExprLongIdentSet NodeKind.ExprDotSet NodeKind.ExprIndexSet simdIdx
            for mi = 0 to mutSetCnt - 1 do
                let g = simdIdx.[mi]
                if classifyContractContext g = 0 then
                    let eb = findEnclosingFnBinding g
                    if eb >= 0 then impureBindings.Add(eb) |> ignore
            let intrCnt = SimdScan.collectNonZeroIntrinsics intr sn simdIdx
            for ii = 0 to intrCnt - 1 do
                let g = simdIdx.[ii]
                if isDirectlyImpureNode g && classifyContractContext g = 0 then
                    let eb = findEnclosingFnBinding g
                    if eb >= 0 then impureBindings.Add(eb) |> ignore

            let idCnt = SimdScan.collectKind2 nk sn NodeKind.ExprIdent NodeKind.ExprLongIdent simdIdx
            for idi = 0 to idCnt - 1 do
                let g = simdIdx.[idi]
                let rt = refT.[g]
                if ((rt >= 0 && externValNodes.Contains(rt)) || isDirectlyImpureNode g) && classifyContractContext g = 0 then
                    let eb = findEnclosingFnBinding g
                    if eb >= 0 then impureBindings.Add(eb) |> ignore

            let mutable purityChanged = impureBindings.Count > 0
            let mutable purityRound = 0
            while purityChanged && purityRound < 16 do
                purityChanged <- false
                purityRound <- purityRound + 1
                for idi = 0 to idCnt - 1 do
                    let g = simdIdx.[idi]
                    let rt = refT.[g]
                    if rt >= 0 && impureBindings.Contains(rt) && classifyContractContext g = 0 then
                        let eb = findEnclosingFnBinding g
                        if eb >= 0 && impureBindings.Add(eb) then purityChanged <- true

            // Check nodes inside a contract context for impurity (`CCS8480`) — scoped to contract-containing files via AVX2 SimdScan!
            let impureFlagged = HashSet<int>()
            let checkImpureInContract (g: int) =
                if hasContractInFile.[int nf.[g]] && not (impureFlagged.Contains(g)) && classifyContractContext g > 0 then
                    impureFlagged.Add(g) |> ignore
                    addDiag CompilerDiagCode.ContractImpureExpr g
            for idi = 0 to idCnt - 1 do
                let g = simdIdx.[idi]
                if hasContractInFile.[int nf.[g]] then
                    let rt = refT.[g]
                    if (rt >= 0 && impureBindings.Contains(rt)) || isDirectlyImpureNode g then
                        checkImpureInContract g
            let mutSetCnt2 = SimdScan.collectKind4 nk sn NodeKind.ExprSet NodeKind.ExprLongIdentSet NodeKind.ExprDotSet NodeKind.ExprIndexSet simdIdx
            for mi = 0 to mutSetCnt2 - 1 do
                checkImpureInContract simdIdx.[mi]
            let intrCnt2 = SimdScan.collectNonZeroIntrinsics intr sn simdIdx
            for ii = 0 to intrCnt2 - 1 do
                let g = simdIdx.[ii]
                if isDirectlyImpureNode g then checkImpureInContract g

            // Build full callable call graph (`ProveDecl` + `RequireDecl` + `LetDecl` + `ExprLetOrUse`) via AVX2 SimdScan!
            let fnCallGraph = Dictionary<int, HashSet<int>>()
            let addCallEdge (srcB: int) (dstB: int) =
                if srcB >= 0 && dstB >= 0 then
                    let mutable hs : HashSet<int> = null
                    if not (fnCallGraph.TryGetValue(srcB, &hs)) then
                        hs <- HashSet<int>()
                        fnCallGraph.[srcB] <- hs
                    hs.Add(dstB) |> ignore
            if fnContracts.Count > 0 then
                let cgCnt = SimdScan.collectKind3 nk sn NodeKind.ExprProve NodeKind.ExprIdent NodeKind.ExprLongIdent simdIdx
                for cgi = 0 to cgCnt - 1 do
                    let g = simdIdx.[cgi]
                    if nk.[g] = NodeKind.ExprProve then
                        let eb = findEnclosingBinding g
                        if eb >= 0 then
                            let f = int nf.[g]
                            let innerG = unwrapParen (toGlobal f (arenaNodes.[f].[so.[g]].Left))
                            if innerG >= 0 && innerG < sn then
                                let mutable fnG = innerG
                                while fnG >= 0 && fnG < sn && nk.[fnG] = NodeKind.ExprApp do
                                    let ff = int nf.[fnG]
                                    fnG <- unwrapParen (toGlobal ff (arenaNodes.[ff].[so.[fnG]].Left))
                                let tgt = if fnG >= 0 && fnG < sn then refT.[fnG] else -1
                                if tgt >= 0 && contracts.IsNamedProve(tgt) then addCallEdge eb tgt
                    else
                        let tgt = refT.[g]
                        if tgt >= 0 && tgt < sn && nk.[tgt] = NodeKind.Binding then
                            if contracts.IsNamedRequire(tgt) then
                                let eb = findEnclosingBinding g
                                if eb >= 0 && contracts.IsNamedRequire(eb) then addCallEdge eb tgt
                            elif isFunctionBinding tgt && classifyContractContext g = 0 then
                                let eb = findEnclosingFnBinding g
                                if eb >= 0 then addCallEdge eb tgt
                        elif tgt < 0 && nk.[g] = NodeKind.ExprIdent then
                            let eb = findEnclosingBinding g
                            if eb >= 0 && contracts.IsNamedRequire(eb) then
                                let gf = int nf.[g]
                                let gNm = tokText gf (arenaNodes.[gf].[so.[g]].Token)
                                if gNm.Length > 0 && gNm = getBindingName eb then
                                    addCallEdge eb eb

            let canReachPositive (src: int) (dst: int) : bool =
                let visited = HashSet<int>()
                let stack = Stack<int>()
                let mutable firstNexts : HashSet<int> = null
                if fnCallGraph.TryGetValue(src, &firstNexts) then
                    for nx in firstNexts do stack.Push(nx)
                let mutable found = false
                while stack.Count > 0 && not found do
                    let cur = stack.Pop()
                    if cur = dst then found <- true
                    elif visited.Add(cur) then
                        let mutable nexts : HashSet<int> = null
                        if fnCallGraph.TryGetValue(cur, &nexts) then
                            for nx in nexts do
                                if nx = dst then found <- true
                                elif not (visited.Contains(nx)) then stack.Push(nx)
                found

            let lemmaCanReach (src: int) (dst: int) : bool =
                if src = dst then true else canReachPositive src dst

            // Reject cyclic named `require` predicates (`CCS8486` — non-total / non-unfoldable in `check`!)
            for kv in fnContracts do
                if kv.Value.DeclKind = NodeKind.RequireDecl && canReachPositive kv.Key kv.Key then
                    addDiag CompilerDiagCode.LemmaMissingDecreases kv.Key

            // ----------------------------------------------------------------
            // Pass 3: Symbolic Linearization, Definedness (`CCS8481`), and
            //         3-Stage Contract Verification Engine (`CCS8482`/`CCS8483`/`CCS8487`)
            // ----------------------------------------------------------------

            let tryParseIntLiteral (g: int) : struct (bool * int64) =
                if g < 0 || g >= sn then struct (false, 0L)
                else
                    let f = int nf.[g]
                    let n = arenaNodes.[f].[so.[g]]
                    if nk.[g] = NodeKind.ExprConst then
                        let tk = arenaTokens.[f].[n.Token].Kind
                        if tk = TokKind.Int then
                            let s = tokText f n.Token
                            let clean = s.TrimEnd('u','U','y','Y','s','S','l','L','n','N','I')
                            let mutable v = 0L
                            if clean.StartsWith("0x") || clean.StartsWith("0X") then
                                if Int64.TryParse(clean.Substring(2), Globalization.NumberStyles.HexNumber, Globalization.CultureInfo.InvariantCulture, &v) then struct (true, v)
                                else struct (false, 0L)
                            elif Int64.TryParse(clean, &v) then struct (true, v)
                            else struct (false, 0L)
                        else struct (false, 0L)
                    else struct (false, 0L)

            let getCanonicalVarId (g: int) (subst: Dictionary<int, int> option) : int =
                let raw = if g >= 0 && g < sn && refT.[g] >= 0 then refT.[g] else g
                match subst with
                | Some m ->
                    let mutable mapped = 0
                    if m.TryGetValue(raw, &mapped) then
                        let mu = unwrapParen mapped
                        if mu >= 0 && mu < sn && refT.[mu] >= 0 then refT.[mu] else mu
                    else raw
                | None -> raw

            /// Unwrap curried application `f a1 a2 ... ak` into `(fnG, args[])`.
            let unwrapApp (g: int) : struct (int * int[]) =
                let args = ResizeArray<int>(4)
                let mutable cur = unwrapParen g
                while cur >= 0 && cur < sn && nk.[cur] = NodeKind.ExprApp do
                    let f = int nf.[cur]
                    let n = arenaNodes.[f].[so.[cur]]
                    args.Add(toGlobal f n.Right)
                    cur <- unwrapParen (toGlobal f n.Left)
                if args.Count = 0 then struct (cur, Array.empty)
                else
                    args.Reverse()
                    struct (cur, args.ToArray())

            let mutable activeLinSubst : Dictionary<int, LinExpr> option = None
            let mutable activeNameSubst : Dictionary<string, int> option = None
            let mutable activeEnv : FactEnv option = None
            let mutable activeOldOffset : int = 2000000
            let mutable nextCallOldOffset : int = 20000000

            let isCollectionWithNonNegLength (tyId: int) : bool =
                if tyId < 0 || tyId >= rev.Types.Count then false
                else
                    match rev.Types.KindOf(tyId) with
                    | PhgTypeKind.Array | PhgTypeKind.String | PhgTypeKind.ByteArray
                    | PhgTypeKind.List | PhgTypeKind.View | PhgTypeKind.ReadOnlyView -> true
                    | _ -> false

            // Deterministic synthetic linear variable IDs for record field projections (e.g. `b.Len`):
            // IDs live at <= -50_000_000 (disjoint from lengths -1M, Contract.old -2M, uninterpreted -3M, ret -4M, calls -8M).
            let fieldLinIds = Dictionary<string, int>(StringComparer.Ordinal)
            let fieldVarsByBase = Dictionary<int, ResizeArray<int>>()
            let lenNonNegVars = HashSet<int>()
            let mutable nextFieldLinId = -50_000_000

            // Index pending ArrayIndexBounds, DivisorNonZero, and RangeBounds obligations by site node for symbolic discharge!
            let pendingBoundsBySite = Dictionary<int, ResizeArray<int>>()
            let pendingDivBySite = Dictionary<int, ResizeArray<int>>()
            let pendingRangeBySite = Dictionary<int, ResizeArray<int>>()
            for oi = 0 to obligations.Count - 1 do
                let ob = obligations.Items.[oi]
                if ob.Status = PhgObligationStatus.PendingSolver && ob.SiteNodeId >= 0 && ob.SiteNodeId < sn then
                    if ob.Kind = PhgObligationKind.ArrayIndexBounds then
                        let mutable lst : ResizeArray<int> = null
                        if not (pendingBoundsBySite.TryGetValue(ob.SiteNodeId, &lst)) then
                            lst <- ResizeArray<int>(2)
                            pendingBoundsBySite.[ob.SiteNodeId] <- lst
                        lst.Add(oi)
                    elif ob.Kind = PhgObligationKind.DivisorNonZero then
                        let mutable lst : ResizeArray<int> = null
                        if not (pendingDivBySite.TryGetValue(ob.SiteNodeId, &lst)) then
                            lst <- ResizeArray<int>(2)
                            pendingDivBySite.[ob.SiteNodeId] <- lst
                        lst.Add(oi)
                    elif ob.Kind = PhgObligationKind.RangeBounds then
                        let mutable lst : ResizeArray<int> = null
                        if not (pendingRangeBySite.TryGetValue(ob.SiteNodeId, &lst)) then
                            lst <- ResizeArray<int>(2)
                            pendingRangeBySite.[ob.SiteNodeId] <- lst
                        lst.Add(oi)

            let internFieldLinVar (baseId: int) (fieldPath: string) : int =
                let key = string baseId + "." + fieldPath
                let mutable vid = 0
                if fieldLinIds.TryGetValue(key, &vid) then vid
                else
                    vid <- nextFieldLinId
                    nextFieldLinId <- nextFieldLinId - 1
                    fieldLinIds.[key] <- vid
                    let mutable list : ResizeArray<int> = null
                    if not (fieldVarsByBase.TryGetValue(baseId, &list)) then
                        list <- ResizeArray<int>(4)
                        fieldVarsByBase.[baseId] <- list
                    list.Add(vid)
                    vid

            let invalidateFieldVarsOf (baseId: int) (env: FactEnv) =
                let mutable list : ResizeArray<int> = null
                if fieldVarsByBase.TryGetValue(baseId, &list) && list.Count > 0 then
                    let mutS = HashSet<int>()
                    for v in list do mutS.Add(v) |> ignore
                    env.DropMutated(mutS)
                let prefix = "#" + string baseId + "."
                let dropPreds (hs: HashSet<string>) =
                    let rem = ResizeArray<string>()
                    for k in hs do
                        if k.Contains(prefix) then rem.Add(k)
                    for k in rem do hs.Remove(k) |> ignore
                dropPreds env.KnownPreds
                dropPreds env.RefutedPreds

            let buildLongIdentFieldPath (f: int) (nLeft: int) (nRight: int) : string =
                if nRight = 2 then
                    tokText f (arenaExtra.[f].[nLeft + 1])
                else
                    let sb = System.Text.StringBuilder()
                    for i = 1 to nRight - 1 do
                        if i > 1 then sb.Append('.') |> ignore
                        sb.Append(tokText f (arenaExtra.[f].[nLeft + i])) |> ignore
                    sb.ToString()

            /// Resolve the canonical non-negative length variable ID for a collection expression (`xs`, `b.Data`, etc.).
            let tryCollectionLengthVar (arrG: int) (subst: Dictionary<int, int> option) : int option =
                let u = unwrapParen arrG
                if u < 0 || u >= sn || not (isCollectionWithNonNegLength rev.NodeType.[u]) then None
                else
                    let f = int nf.[u]
                    let n = arenaNodes.[f].[so.[u]]
                    match nk.[u] with
                    | NodeKind.ExprIdent ->
                        let baseId = getCanonicalVarId u subst
                        Some (-(baseId + 1000000))
                    | NodeKind.ExprLongIdent when n.Right >= 2 && refT.[u] >= 0 ->
                        let baseId = getCanonicalVarId u subst
                        let v = internFieldLinVar baseId (buildLongIdentFieldPath f n.Left n.Right + ".Length")
                        lenNonNegVars.Add(v) |> ignore
                        Some v
                    | NodeKind.ExprDotGet ->
                        let recvG = unwrapParen (toGlobal f n.Left)
                        if recvG >= 0 && recvG < sn && rev.Types.KindOf(rev.NodeType.[recvG]) = PhgTypeKind.Record then
                            let baseId = getCanonicalVarId recvG subst
                            let mem = tokText f n.Right
                            if mem.Length > 0 then
                                let v = internFieldLinVar baseId (mem + ".Length")
                                lenNonNegVars.Add(v) |> ignore
                                Some v
                            else None
                        else None
                    | _ -> None

            let rec tryLinearize (g: int) (subst: Dictionary<int, int> option) (depth: int) : LinExpr option =
                if g < 0 || g >= sn || depth > 16 then None
                elif rev.Types.KindOf(rev.NodeType.[g]) = PhgTypeKind.Error then None
                else
                    let cur = unwrapParen g
                    let f = int nf.[cur]
                    let a = &arenas.[f]
                    let n = a.Nodes.[so.[cur]]
                    match nk.[cur] with
                    | NodeKind.ExprConst ->
                        let struct (ok, v) = tryParseIntLiteral cur
                        if ok then Some (Lin.constant v) else None
                    | NodeKind.ExprIdent ->
                        let raw =
                            if refT.[cur] >= 0 then refT.[cur]
                            else
                                match activeNameSubst with
                                | Some nmMap ->
                                    let idName = tokText f n.Token
                                    let mutable resolvedV = 0
                                    if nmMap.TryGetValue(idName, &resolvedV) then resolvedV else cur
                                | None -> cur
                        match activeLinSubst with
                        | Some lm ->
                            let mutable mappedLe = Unchecked.defaultof<LinExpr>
                            if lm.TryGetValue(raw, &mappedLe) then Some mappedLe
                            else
                                match subst with
                                | Some m ->
                                    let mutable target = 0
                                    if m.TryGetValue(raw, &target) then
                                        if target >= 0 && target < sn && nk.[target] <> NodeKind.PatNamed && nk.[target] <> NodeKind.PatTyped then
                                            tryLinearize target None (depth + 1)
                                        else Some (Lin.var target)
                                    else Some (Lin.var raw)
                                | None -> Some (Lin.var raw)
                        | None ->
                            match subst with
                            | Some m ->
                                let mutable target = 0
                                if m.TryGetValue(raw, &target) then
                                    // `target` may itself be an expression PHG node (argument substitution!)
                                    if target >= 0 && target < sn && nk.[target] <> NodeKind.PatNamed && nk.[target] <> NodeKind.PatTyped then
                                        tryLinearize target None (depth + 1)
                                    else Some (Lin.var target)
                                else Some (Lin.var raw)
                            | None -> Some (Lin.var raw)
                    | NodeKind.ExprPrefix ->
                        let op = tokSpanAt arenas f n.Token
                        if spanEq op "-"B then
                            tryLinearize (toGlobal f n.Left) subst (depth + 1) |> Option.map (Lin.scale -1L)
                        elif spanEq op "+"B then
                            tryLinearize (toGlobal f n.Left) subst (depth + 1)
                        else None
                    | NodeKind.ExprInfix ->
                        let op = tokSpanAt arenas f n.Token
                        let lG = toGlobal f n.Left
                        let rG = toGlobal f n.Right
                        if spanEq op "+"B then
                            match tryLinearize lG subst (depth + 1), tryLinearize rG subst (depth + 1) with
                            | Some le, Some re -> Some (Lin.add le re)
                            | _ -> None
                        elif spanEq op "-"B then
                            match tryLinearize lG subst (depth + 1), tryLinearize rG subst (depth + 1) with
                            | Some le, Some re -> Some (Lin.sub le re)
                            | _ -> None
                        elif spanEq op "*"B then
                            match tryLinearize lG subst (depth + 1), tryLinearize rG subst (depth + 1) with
                            | Some le, Some re ->
                                let leR = match activeEnv with Some e -> e.Resolve(le) | None -> le
                                let reR = match activeEnv with Some e -> e.Resolve(re) | None -> re
                                if Lin.isConst leR then Some (Lin.scale leR.Const re)
                                elif Lin.isConst reR then Some (Lin.scale reR.Const le)
                                else None
                            | _ -> None
                        else None
                    | NodeKind.ExprDotGet ->
                        // `arr.Length` -> synthetic non-negative length var ONLY when receiver is an actual collection/string/view!
                        let recvG = toGlobal f n.Left
                        let memSpan = tokSpanAt arenas f n.Right
                        if spanEq memSpan "Length"B && recvG >= 0 && recvG < sn && isCollectionWithNonNegLength rev.NodeType.[recvG] then
                            match tryCollectionLengthVar recvG subst with
                            | Some v -> Some (Lin.var v)
                            | None ->
                                let baseId = getCanonicalVarId (unwrapParen recvG) subst
                                Some (Lin.var (-(baseId + 1000000)))
                        elif recvG >= 0 && recvG < sn && rev.Types.KindOf(rev.NodeType.[recvG]) = PhgTypeKind.Record then
                            let baseId = getCanonicalVarId (unwrapParen recvG) subst
                            let fName = tokText f n.Right
                            if fName.Length > 0 then Some (Lin.var (internFieldLinVar baseId fName))
                            else None
                        else None
                    | NodeKind.ExprLongIdent ->
                        if n.Right >= 2 then
                            let recvTarget = refT.[cur]
                            if n.Right = 2 then
                                let memSpan = tokSpanAt arenas f (a.Extra.[n.Left + 1])
                                if spanEq memSpan "Length"B && recvTarget >= 0 && recvTarget < sn && isCollectionWithNonNegLength rev.NodeType.[recvTarget] then
                                    let baseId = getCanonicalVarId cur subst
                                    Some (Lin.var (-(baseId + 1000000)))
                                elif recvTarget >= 0 && recvTarget < sn && rev.Types.KindOf(rev.NodeType.[recvTarget]) = PhgTypeKind.Record then
                                    let baseId = getCanonicalVarId cur subst
                                    let fPath = buildLongIdentFieldPath f n.Left n.Right
                                    Some (Lin.var (internFieldLinVar baseId fPath))
                                else None
                            elif recvTarget >= 0 && recvTarget < sn && rev.Types.KindOf(rev.NodeType.[recvTarget]) = PhgTypeKind.Record then
                                let baseId = getCanonicalVarId cur subst
                                let fPath = buildLongIdentFieldPath f n.Left n.Right
                                let v = internFieldLinVar baseId fPath
                                let lastSpan = tokSpanAt arenas f (a.Extra.[n.Left + n.Right - 1])
                                if spanEq lastSpan "Length"B then lenNonNegVars.Add(v) |> ignore
                                Some (Lin.var v)
                            else None
                        else None
                    | NodeKind.ExprApp ->
                        if isContractOldCall cur then
                            let argG = toGlobal f n.Right
                            match tryLinearize argG subst (depth + 1) with
                            | Some le ->
                                let oldTerms = Array.init le.Terms.Length (fun i -> let (v, c) = le.Terms.[i] in (-(abs v + activeOldOffset), c))
                                Array.sortInPlaceBy fst oldTerms
                                Some (LinExpr(le.Const, oldTerms))
                            | None -> Some (Lin.var (-(cur + activeOldOffset)))
                        else
                            let struct (fnG, args) = unwrapApp cur
                            let mutable res : LinExpr option = None
                            if args.Length = 1 && fnG >= 0 && fnG < sn then
                                let mId = PhgIntrinsicTag.moduleOf intr.[fnG]
                                if mId = PhgIntrinsicModule.Array || mId = PhgIntrinsicModule.List || mId = PhgIntrinsicModule.String || mId = PhgIntrinsicModule.View then
                                    let fnN = arenas.[int nf.[fnG]].Nodes.[so.[fnG]]
                                    if nk.[fnG] = NodeKind.ExprLongIdent && fnN.Right >= 2 then
                                        let opSpan = tokSpanAt arenas (int nf.[fnG]) (arenas.[int nf.[fnG]].Extra.[fnN.Left + fnN.Right - 1])
                                        if spanEq opSpan "length"B then
                                            let baseId = getCanonicalVarId (unwrapParen args.[0]) subst
                                            res <- Some (Lin.var (-(baseId + 1000000)))
                            if res.IsNone && fnG >= 0 && fnG < sn && refT.[fnG] >= 0 then
                                let mutable cSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                                if fnContracts.TryGetValue(refT.[fnG], &cSum) && cSum.Ensures.Length > 0 then
                                    res <- Some (Lin.var (-(cur + 8000000)))
                            res
                    | _ -> None

            /// Structural canonical key for exact predicate matching & named require caching.
            let rec predKey (g: int) (subst: Dictionary<int, int> option) (depth: int) : string =
                if g < 0 || g >= sn || depth > 12 then ""
                else
                    let cur = unwrapParen g
                    let f = int nf.[cur]
                    let n = arenaNodes.[f].[so.[cur]]
                    match nk.[cur] with
                    | NodeKind.ExprBool -> if byte ((n.Header >>> 8) &&& 0xFF) <> 0uy then "true" else "false"
                    | NodeKind.ExprConst -> tokText f n.Token
                    | NodeKind.ExprIdent ->
                        let id = getCanonicalVarId cur subst
                        "#" + string id + ";"
                    | NodeKind.ExprLongIdent when n.Right >= 2 && refT.[cur] >= 0 ->
                        let id = getCanonicalVarId cur subst
                        "#" + string id + "." + buildLongIdentFieldPath f n.Left n.Right + ";"
                    | NodeKind.ExprDotGet ->
                        predKey (toGlobal f n.Left) subst (depth + 1) + "." + tokText f n.Right + ";"
                    | NodeKind.ExprInfix ->
                        let op = tokText f n.Token
                        "(" + predKey (toGlobal f n.Left) subst (depth + 1) + op + predKey (toGlobal f n.Right) subst (depth + 1) + ")"
                    | NodeKind.ExprApp ->
                        let struct (fnG, args) = unwrapApp cur
                        let fnId = if fnG >= 0 && fnG < sn && refT.[fnG] >= 0 then refT.[fnG] else fnG
                        let sb = System.Text.StringBuilder()
                        sb.Append("app#").Append(fnId).Append("(") |> ignore
                        for aG in args do sb.Append(predKey aG subst (depth + 1)).Append(",") |> ignore
                        sb.Append(")").ToString()
                    | _ -> "@" + string cur

            /// Detect `List.forall p xs` / `Array.forall p xs` / `Seq.forall p xs` / `View.forall p xs`.
            let tryMatchCollectionForall (g: int) (subst: Dictionary<int, int> option) : struct (bool * int * int) =
                let cur = unwrapParen g
                if cur < 0 || cur >= sn || nk.[cur] <> NodeKind.ExprApp then struct (false, -1, -1)
                else
                    let struct (fnG, args) = unwrapApp cur
                    if args.Length = 2 && fnG >= 0 && fnG < sn then
                        let mId = PhgIntrinsicTag.moduleOf intr.[fnG]
                        if mId = PhgIntrinsicModule.List || mId = PhgIntrinsicModule.Array ||
                           mId = PhgIntrinsicModule.Seq || mId = PhgIntrinsicModule.View then
                            let fnN = arenas.[int nf.[fnG]].Nodes.[so.[fnG]]
                            if nk.[fnG] = NodeKind.ExprLongIdent && fnN.Right >= 2 then
                                let opSpan = tokSpanAt arenas (int nf.[fnG]) (arenas.[int nf.[fnG]].Extra.[fnN.Left + fnN.Right - 1])
                                if spanEq opSpan "forall"B then
                                    let collVar = getCanonicalVarId (unwrapParen args.[1]) subst
                                    struct (true, collVar, unwrapParen args.[0])
                                else struct (false, -1, -1)
                            else struct (false, -1, -1)
                        else struct (false, -1, -1)
                    else struct (false, -1, -1)

            /// Check if two collection predicates `p1` and `p2` are equivalent or `p1 => p2`.
            let rec predFunctionImplies (p1G: int) (p2G: int) (env: FactEnv) : bool =
                let u1 = unwrapParen p1G
                let u2 = unwrapParen p2G
                if u1 = u2 then true
                elif u1 >= 0 && u2 >= 0 && refT.[u1] >= 0 && refT.[u1] = refT.[u2] then true
                else
                    // Extract `(paramId, bodyG)` for either a lambda `fun x -> ...` or a named binding
                    let tryExtractUnaryPred (pg: int) : struct (bool * int * int) =
                        if pg < 0 || pg >= sn then struct (false, -1, -1)
                        elif nk.[pg] = NodeKind.ExprLambda then
                            let f = int nf.[pg]
                            let ln = arenaNodes.[f].[so.[pg]]
                            if ln.Right >= 2 then
                                let struct (vid, _) = getPatParamVar (toGlobal f (arenaExtra.[f].[ln.Left]))
                                let bodyG = toGlobal f (arenaExtra.[f].[ln.Left + ln.Right - 1])
                                struct (vid >= 0, vid, bodyG)
                            else struct (false, -1, -1)
                        elif refT.[pg] >= 0 && nk.[refT.[pg]] = NodeKind.Binding then
                            let bg = refT.[pg]
                            let f = int nf.[bg]
                            let bn = arenaNodes.[f].[so.[bg]]
                            let struct (pIds, _) = extractBindingParams bg
                            if pIds.Length = 1 && pIds.[0] >= 0 && bn.Right >= 2 then
                                struct (true, pIds.[0], toGlobal f (arenaExtra.[f].[bn.Left + 1]))
                            else struct (false, -1, -1)
                        else struct (false, -1, -1)
                    let struct (ok1, v1, b1) = tryExtractUnaryPred u1
                    let struct (ok2, v2, b2) = tryExtractUnaryPred u2
                    if ok1 && ok2 then
                        let subEnv = env.Clone()
                        assumePred b1 None true subEnv 0
                        let m = Dictionary<int, int>(1)
                        m.[v2] <- v1
                        evalPred b2 (Some m) subEnv 0 = Proved
                    else false

            /// Inject a predicate (or its negation when `polarity = false`) into `env`.
            and assumePred (g: int) (subst: Dictionary<int, int> option) (polarity: bool) (env: FactEnv) (depth: int) : unit =
                if g < 0 || g >= sn || depth > 12 then ()
                else
                    let cur = unwrapParen g
                    let f = int nf.[cur]
                    let n = arenaNodes.[f].[so.[cur]]
                    let pk = predKey cur subst 0
                    if pk.Length > 0 then
                        if polarity then env.KnownPreds.Add(pk) |> ignore
                        else env.RefutedPreds.Add(pk) |> ignore

                    // Collection forall assumption: `List.forall p xs`
                    if polarity then
                        let struct (isFa, collV, predFnG) = tryMatchCollectionForall cur subst
                        if isFa then env.AddCollectionForall(collV, predFnG)

                    match nk.[cur] with
                    | NodeKind.ExprInfix ->
                        let op = tokSpanAt arenas f n.Token
                        let lG = toGlobal f n.Left
                        let rG = toGlobal f n.Right
                        if spanEq op "&&"B then
                            if polarity then
                                assumePred lG subst true env (depth + 1)
                                assumePred rG subst true env (depth + 1)
                        elif spanEq op "||"B then
                            if not polarity then
                                assumePred lG subst false env (depth + 1)
                                assumePred rG subst false env (depth + 1)
                        else
                            match tryLinearize lG subst 0, tryLinearize rG subst 0 with
                            | Some le, Some re ->
                                // Ensure length vars are always >= 0!
                                for (v, _) in le.Terms do if (v <= -1000000 && v > -2000000) || lenNonNegVars.Contains(v) then env.AddVarLo(v, 0L)
                                for (v, _) in re.Terms do if (v <= -1000000 && v > -2000000) || lenNonNegVars.Contains(v) then env.AddVarLo(v, 0L)
                                let diff = Lin.sub le re
                                if spanEq op "<="B then
                                    if polarity then env.AddLinLe(diff) else env.AddLinLe(Lin.add (Lin.scale -1L diff) (Lin.constant 1L))
                                elif spanEq op "<"B then
                                    if polarity then env.AddLinLe(Lin.add diff (Lin.constant 1L)) else env.AddLinLe(Lin.scale -1L diff)
                                elif spanEq op ">="B then
                                    if polarity then env.AddLinLe(Lin.scale -1L diff) else env.AddLinLe(Lin.add diff (Lin.constant 1L))
                                elif spanEq op ">"B then
                                    if polarity then env.AddLinLe(Lin.add (Lin.scale -1L diff) (Lin.constant 1L)) else env.AddLinLe(diff)
                                elif spanEq op "="B then
                                    if polarity then env.AddLinEq(diff) else env.AddLinNeq(diff)
                                elif spanEq op "<>"B || spanEq op "!="B then
                                    if polarity then env.AddLinNeq(diff) else env.AddLinEq(diff)
                            | _ -> ()
                    | NodeKind.ExprApp ->
                        let struct (fnG, args) = unwrapApp cur
                        if fnG >= 0 && fnG < sn then
                            // `not P`
                            if nk.[fnG] = NodeKind.ExprIdent && spanEq (tokSpanAt arenas (int nf.[fnG]) (arenas.[int nf.[fnG]].Nodes.[so.[fnG]].Token)) "not"B && args.Length = 1 then
                                assumePred args.[0] subst (not polarity) env (depth + 1)
                            // Named `require` predicate call: unfold body into `env`!
                            elif refT.[fnG] >= 0 && contracts.IsNamedRequire(refT.[fnG]) then
                                let mutable sum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                                if fnContracts.TryGetValue(refT.[fnG], &sum) && sum.Params.Length = args.Length && sum.BodyRootG >= 0 then
                                    let nextSub = Dictionary<int, int>(args.Length)
                                    for i = 0 to args.Length - 1 do
                                        if sum.Params.[i] >= 0 then
                                            let mappedArg =
                                                let au = unwrapParen args.[i]
                                                if nk.[au] = NodeKind.ExprIdent then getCanonicalVarId au subst else au
                                            nextSub.[sum.Params.[i]] <- mappedArg
                                    assumePred sum.BodyRootG (Some nextSub) polarity env (depth + 1)
                    | _ -> ()

            /// Evaluate a contract predicate in `env` via 3-stage cascade (const -> fact env/interval/diff -> named unfold).
            and evalPred (g: int) (subst: Dictionary<int, int> option) (env: FactEnv) (depth: int) : CheckOutcome =
                if g < 0 || g >= sn || depth > 12 then Unsettled
                else
                    let cur = unwrapParen g
                    let f = int nf.[cur]
                    let n = arenaNodes.[f].[so.[cur]]

                    // Fast structural hit in fact env (skip when evaluating WP under activeLinSubst!)
                    let pk = predKey cur subst 0
                    if activeLinSubst.IsNone && pk.Length > 0 then
                        if env.KnownPreds.Contains(pk) then Proved
                        elif env.RefutedPreds.Contains(pk) then Refuted
                        else evalPredCore cur f n subst env depth
                    else evalPredCore cur f n subst env depth

            and evalPredCore (cur: int) (f: int) (n: Node) (subst: Dictionary<int, int> option) (env: FactEnv) (depth: int) : CheckOutcome =
                // Check quantified collection `List.forall p xs`
                let struct (isFa, collV, predFnG) = tryMatchCollectionForall cur subst
                if isFa then
                    let mutable lst : ResizeArray<int> = null
                    if env.CollForall.TryGetValue(collV, &lst) then
                        let mutable matched = false
                        for p in lst do
                            if not matched && predFunctionImplies p predFnG env then matched <- true
                        if matched then Proved else Unsettled
                    else Unsettled
                else
                    match nk.[cur] with
                    | NodeKind.ExprBool ->
                        if byte ((n.Header >>> 8) &&& 0xFF) <> 0uy then Proved else Refuted
                    | NodeKind.ExprInfix ->
                        let op = tokSpanAt arenas f n.Token
                        let lG = toGlobal f n.Left
                        let rG = toGlobal f n.Right
                        if spanEq op "&&"B then
                            match evalPred lG subst env (depth + 1) with
                            | Refuted -> Refuted
                            | Proved ->
                                let e2 = env.Clone()
                                assumePred lG subst true e2 0
                                evalPred rG subst e2 (depth + 1)
                            | Unsettled ->
                                let e2 = env.Clone()
                                assumePred lG subst true e2 0
                                match evalPred rG subst e2 (depth + 1) with
                                | Refuted -> Refuted
                                | _ -> Unsettled
                        elif spanEq op "||"B then
                            match evalPred lG subst env (depth + 1) with
                            | Proved -> Proved
                            | Refuted ->
                                let e2 = env.Clone()
                                assumePred lG subst false e2 0
                                evalPred rG subst e2 (depth + 1)
                            | Unsettled ->
                                let e2 = env.Clone()
                                assumePred lG subst false e2 0
                                match evalPred rG subst e2 (depth + 1) with
                                | Proved -> Proved
                                | _ -> Unsettled
                        else
                            let prevEnv = activeEnv
                            activeEnv <- Some env
                            let linPair = tryLinearize lG subst 0, tryLinearize rG subst 0
                            activeEnv <- prevEnv
                            match linPair with
                            | Some le, Some re ->
                                for (v, _) in le.Terms do if (v <= -1000000 && v > -2000000) || lenNonNegVars.Contains(v) then env.AddVarLo(v, 0L)
                                for (v, _) in re.Terms do if (v <= -1000000 && v > -2000000) || lenNonNegVars.Contains(v) then env.AddVarLo(v, 0L)
                                let diff = Lin.sub le re
                                if spanEq op "<="B then env.CheckLeZero(diff)
                                elif spanEq op "<"B then env.CheckLeZero(Lin.add diff (Lin.constant 1L))
                                elif spanEq op ">="B then env.CheckLeZero(Lin.scale -1L diff)
                                elif spanEq op ">"B then env.CheckLeZero(Lin.add (Lin.scale -1L diff) (Lin.constant 1L))
                                elif spanEq op "="B then env.CheckEqZero(diff)
                                elif spanEq op "<>"B || spanEq op "!="B then env.CheckNeqZero(diff)
                                else Unsettled
                            | _ -> Unsettled
                    | NodeKind.ExprApp ->
                        let struct (fnG, args) = unwrapApp cur
                        if fnG >= 0 && fnG < sn then
                            if nk.[fnG] = NodeKind.ExprIdent && spanEq (tokSpanAt arenas (int nf.[fnG]) (arenas.[int nf.[fnG]].Nodes.[so.[fnG]].Token)) "not"B && args.Length = 1 then
                                match evalPred args.[0] subst env (depth + 1) with
                                | Proved -> Refuted
                                | Refuted -> Proved
                                | Unsettled -> Unsettled
                            elif refT.[fnG] >= 0 && contracts.IsNamedRequire(refT.[fnG]) then
                                let mutable sum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                                if fnContracts.TryGetValue(refT.[fnG], &sum) && sum.Params.Length = args.Length && sum.BodyRootG >= 0 then
                                    let nextSub = Dictionary<int, int>(args.Length)
                                    for i = 0 to args.Length - 1 do
                                        if sum.Params.[i] >= 0 then
                                            let mappedArg =
                                                let au = unwrapParen args.[i]
                                                if nk.[au] = NodeKind.ExprIdent then getCanonicalVarId au subst else au
                                            nextSub.[sum.Params.[i]] <- mappedArg
                                    evalPred sum.BodyRootG (Some nextSub) env (depth + 1)
                                else Unsettled
                            else Unsettled
                        else Unsettled
                    | NodeKind.ExprIf ->
                        let a = &arenas.[f]
                        if n.Right >= 3 then
                            let cG = toGlobal f (a.Extra.[n.Left])
                            let tG = toGlobal f (a.Extra.[n.Left + 1])
                            let eG = toGlobal f (a.Extra.[n.Left + 2])
                            match evalPred cG subst env (depth + 1) with
                            | Proved -> evalPred tG subst env (depth + 1)
                            | Refuted -> evalPred eG subst env (depth + 1)
                            | Unsettled ->
                                let et = env.Clone()
                                assumePred cG subst true et 0
                                let ef = env.Clone()
                                assumePred cG subst false ef 0
                                match evalPred tG subst et (depth + 1), evalPred eG subst ef (depth + 1) with
                                | Proved, Proved -> Proved
                                | Refuted, Refuted -> Refuted
                                | _ -> Unsettled
                        else Unsettled
                    | _ -> Unsettled

            /// Check left-to-right guarded definedness (`CCS8481`) inside a contract expression!
            let rec checkDefinedness (g: int) (env: FactEnv) (depth: int) : unit =
                if g < 0 || g >= sn || depth > 24 then ()
                else
                    let cur = unwrapParen g
                    let f = int nf.[cur]
                    let a = &arenas.[f]
                    let n = a.Nodes.[so.[cur]]
                    match nk.[cur] with
                    | NodeKind.ExprInfix ->
                        let op = tokSpanAt arenas f n.Token
                        let lG = toGlobal f n.Left
                        let rG = toGlobal f n.Right
                        if spanEq op "&&"B then
                            checkDefinedness lG env (depth + 1)
                            let e2 = env.Clone()
                            assumePred lG None true e2 0
                            checkDefinedness rG e2 (depth + 1)
                        elif spanEq op "||"B then
                            checkDefinedness lG env (depth + 1)
                            let e2 = env.Clone()
                            assumePred lG None false e2 0
                            checkDefinedness rG e2 (depth + 1)
                        elif spanEq op "/"B || spanEq op "%"B || spanEq op "mod"B then
                            checkDefinedness lG env (depth + 1)
                            checkDefinedness rG env (depth + 1)
                            match tryLinearize rG None 0 with
                            | Some re ->
                                if env.CheckNeqZero(re) <> Proved then
                                    addDiag CompilerDiagCode.ContractUndefinedExpr cur
                            | None ->
                                addDiag CompilerDiagCode.ContractUndefinedExpr cur
                        else
                            checkDefinedness lG env (depth + 1)
                            checkDefinedness rG env (depth + 1)
                    | NodeKind.ExprIndexGet ->
                        let arrG = toGlobal f n.Left
                        let idxG = toGlobal f n.Right
                        checkDefinedness arrG env (depth + 1)
                        checkDefinedness idxG env (depth + 1)
                        match tryLinearize idxG None 0 with
                        | Some ie ->
                            let lenVar = -(getCanonicalVarId (unwrapParen arrG) None + 1000000)
                            let ge0 = env.CheckLeZero(Lin.scale -1L ie) = Proved
                            let ltLen = env.CheckLeZero(Lin.add (Lin.sub ie (Lin.var lenVar)) (Lin.constant 1L)) = Proved
                            if not (ge0 && ltLen) then
                                addDiag CompilerDiagCode.ContractUndefinedExpr cur
                        | None ->
                            addDiag CompilerDiagCode.ContractUndefinedExpr cur
                    | NodeKind.ExprIf ->
                        if n.Right >= 2 then
                            let cG = toGlobal f (a.Extra.[n.Left])
                            let tG = toGlobal f (a.Extra.[n.Left + 1])
                            checkDefinedness cG env (depth + 1)
                            let et = env.Clone()
                            assumePred cG None true et 0
                            checkDefinedness tG et (depth + 1)
                            if n.Right >= 3 then
                                let eG = toGlobal f (a.Extra.[n.Left + 2])
                                let ef = env.Clone()
                                assumePred cG None false ef 0
                                checkDefinedness eG ef (depth + 1)
                    | NodeKind.ExprApp ->
                        let struct (fnG, args) = unwrapApp cur
                        for aG in args do
                            checkDefinedness aG env (depth + 1)
                        if fnG >= 0 && fnG < sn then
                            // Check `Array.get arr idx` / `View.get v idx` bounds (`CCS8481`)!
                            let mId = PhgIntrinsicTag.moduleOf intr.[fnG]
                            if args.Length = 2 && (mId = PhgIntrinsicModule.Array || mId = PhgIntrinsicModule.View || mId = PhgIntrinsicModule.BorrowedView) then
                                let fnN = arenas.[int nf.[fnG]].Nodes.[so.[fnG]]
                                if nk.[fnG] = NodeKind.ExprLongIdent && fnN.Right >= 2 then
                                    let opSpan = tokSpanAt arenas (int nf.[fnG]) (arenas.[int nf.[fnG]].Extra.[fnN.Left + fnN.Right - 1])
                                    if spanEq opSpan "get"B then
                                        match tryLinearize args.[1] None 0 with
                                        | Some ie ->
                                            let lenVar = -(getCanonicalVarId (unwrapParen args.[0]) None + 1000000)
                                            let ge0 = env.CheckLeZero(Lin.scale -1L ie) = Proved
                                            let ltLen = env.CheckLeZero(Lin.add (Lin.sub ie (Lin.var lenVar)) (Lin.constant 1L)) = Proved
                                            if not (ge0 && ltLen) then
                                                addDiag CompilerDiagCode.ContractUndefinedExpr cur
                                        | None ->
                                            addDiag CompilerDiagCode.ContractUndefinedExpr cur
                            // Check contracted callee `require` preconditions when called inside a contract expression (`CCS8481`)!
                            let calleeG = refT.[fnG]
                            let mutable cSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                            if calleeG >= 0 && fnContracts.TryGetValue(calleeG, &cSum) && cSum.Requires.Length > 0 && args.Length >= cSum.Params.Length then
                                let sub = Dictionary<int, int>(cSum.Params.Length)
                                for i = 0 to cSum.Params.Length - 1 do
                                    if cSum.Params.[i] >= 0 then sub.[cSum.Params.[i]] <- args.[i]
                                for reqClauseG in cSum.Requires do
                                    let rf = int nf.[reqClauseG]
                                    let reqPredG = toGlobal rf (arenaNodes.[rf].[so.[reqClauseG]].Left)
                                    if evalPred reqPredG (Some sub) env 0 <> Proved then
                                        addDiag CompilerDiagCode.ContractUndefinedExpr cur
                    | NodeKind.ExprLambda ->
                        if n.Right >= 1 then
                            checkDefinedness (toGlobal f (a.Extra.[n.Left + n.Right - 1])) env (depth + 1)
                    | NodeKind.ExprPrefix ->
                        checkDefinedness (toGlobal f n.Left) env (depth + 1)
                    | NodeKind.ExprSeq ->
                        checkDefinedness (toGlobal f n.Left) env (depth + 1)
                        checkDefinedness (toGlobal f n.Right) env (depth + 1)
                    | NodeKind.ExprLetOrUse ->
                        let bindCount = n.Right - 1
                        for bi = 0 to bindCount - 1 do
                            let bG = toGlobal f (a.Extra.[n.Left + bi])
                            if bG >= 0 && bG < sn && nk.[bG] = NodeKind.Binding then
                                let bf = int nf.[bG]
                                let bn = arenaNodes.[bf].[so.[bG]]
                                if bn.Right >= 2 then
                                    checkDefinedness (toGlobal bf (arenaExtra.[bf].[bn.Left + 1])) env (depth + 1)
                        if n.Right >= 1 then
                            checkDefinedness (toGlobal f (a.Extra.[n.Left + n.Right - 1])) env (depth + 1)
                    | _ ->
                        match childLayoutTable.[int nk.[cur]] with
                        | 1uy -> checkDefinedness (toGlobal f n.Left) env (depth + 1)
                        | 2uy -> checkDefinedness (toGlobal f n.Right) env (depth + 1)
                        | 3uy ->
                            checkDefinedness (toGlobal f n.Left) env (depth + 1)
                            checkDefinedness (toGlobal f n.Right) env (depth + 1)
                        | 4uy ->
                            for j = 0 to n.Right - 1 do
                                checkDefinedness (toGlobal f (a.Extra.[n.Left + j])) env (depth + 1)
                        | _ -> ()

            // Record obligation & diagnostic for a checked clause
            let recordOutcomeEx (ownerG: int) (siteG: int) (predG: int) (elseG: int) (clauseKind: byte) (outcome: CheckOutcome) (allowDynamicCheck: bool) (auxNodeId: int) =
                match outcome with
                | Proved ->
                    obligations.Add(siteG, PhgObligationKind.ContractCheck, PhgObligationStatus.DischargedStatically, 0L, 0L, 1) |> ignore
                    contracts.AddClause(ownerG, siteG, predG, elseG, clauseKind, PhgContractDischarge.Proved, 0uy, auxNodeId) |> ignore
                    if clauseKind = PhgContractClauseKind.Check then
                        contracts.MarkCheckElided(siteG)
                | Refuted ->
                    obligations.Add(siteG, PhgObligationKind.ContractCheck, PhgObligationStatus.Violated, 1L, 0L, 2) |> ignore
                    contracts.AddClause(ownerG, siteG, predG, elseG, clauseKind, PhgContractDischarge.Refuted, 0uy, auxNodeId) |> ignore
                    addDiag CompilerDiagCode.ContractRefuted siteG
                | Unsettled ->
                    if allowDynamicCheck then
                        // Guard: a dynamic `check` cannot pass an erased named `require` predicate as a higher-order value (e.g. `List.forall isNonZero xs`)!
                        let rec checkHigherOrderNamedRequire (ng: int) (isCallHead: bool) (d: int) =
                            if ng < 0 || ng >= sn || d > 24 then ()
                            else
                                let u = unwrapParen ng
                                let uf = int nf.[u]
                                let ua = &arenas.[uf]
                                let un = ua.Nodes.[so.[u]]
                                let uk = nk.[u]
                                if (uk = NodeKind.ExprIdent || uk = NodeKind.ExprLongIdent) && refT.[u] >= 0 && contracts.IsNamedRequire(refT.[u]) then
                                    if not isCallHead then
                                        addDiag CompilerDiagCode.ErasedContractAtRuntime u
                                elif uk = NodeKind.ExprApp then
                                    checkHigherOrderNamedRequire (toGlobal uf un.Left) true (d + 1)
                                    checkHigherOrderNamedRequire (toGlobal uf un.Right) false (d + 1)
                                else
                                    match childLayoutTable.[int uk] with
                                    | 1uy -> checkHigherOrderNamedRequire (toGlobal uf un.Left) false (d + 1)
                                    | 2uy -> checkHigherOrderNamedRequire (toGlobal uf un.Right) false (d + 1)
                                    | 3uy ->
                                        checkHigherOrderNamedRequire (toGlobal uf un.Left) false (d + 1)
                                        checkHigherOrderNamedRequire (toGlobal uf un.Right) false (d + 1)
                                    | 4uy ->
                                        for j = 0 to un.Right - 1 do
                                            checkHigherOrderNamedRequire (toGlobal uf (ua.Extra.[un.Left + j])) false (d + 1)
                                    | _ -> ()
                        checkHigherOrderNamedRequire predG false 0
                        contracts.AddClause(ownerG, siteG, predG, elseG, clauseKind, PhgContractDischarge.DynamicCheck, 0uy, auxNodeId) |> ignore
                    else
                        obligations.Add(siteG, PhgObligationKind.ContractCheck, PhgObligationStatus.PendingSolver, 0L, 0L, 0) |> ignore
                        contracts.AddClause(ownerG, siteG, predG, elseG, clauseKind, PhgContractDischarge.Unsettled, 0uy, auxNodeId) |> ignore
                        addDiag CompilerDiagCode.ContractUnsettled siteG

            let recordOutcome (ownerG: int) (siteG: int) (predG: int) (elseG: int) (clauseKind: byte) (outcome: CheckOutcome) (allowDynamicCheck: bool) =
                recordOutcomeEx ownerG siteG predG elseG clauseKind outcome allowDynamicCheck -1

            // Collect all variables mutated inside a subtree (including transitive mutation via impure calls!)
            let rec collectMutatedVars (g: int) (outSet: HashSet<int>) (depth: int) : unit =
                if g < 0 || g >= sn || depth > 32 then ()
                else
                    let f = int nf.[g]
                    let a = &arenas.[f]
                    let n = a.Nodes.[so.[g]]
                    let k = nk.[g]
                    if k = NodeKind.ExprLongIdentSet || k = NodeKind.ExprSet || k = NodeKind.ExprDotSet then
                        let lhs = toGlobal f n.Left
                        if lhs >= 0 && lhs < sn then
                            outSet.Add(getCanonicalVarId lhs None) |> ignore
                            match tryLinearize lhs None 0 with
                            | Some le when le.Terms.Length = 1 && le.Const = 0L && snd le.Terms.[0] = 1L ->
                                outSet.Add(fst le.Terms.[0]) |> ignore
                            | _ -> ()
                        collectMutatedVars (toGlobal f n.Right) outSet (depth + 1)
                    elif k = NodeKind.ExprIdent || k = NodeKind.ExprLongIdent then
                        let rt = refT.[g]
                        if rt >= 0 && (impureBindings.Contains(rt) || externValNodes.Contains(rt)) then
                            for mv in mutableBindings do outSet.Add(mv) |> ignore
                            for fv in fieldLinIds.Values do outSet.Add(fv) |> ignore
                    else
                        match childLayoutTable.[int k] with
                        | 1uy -> collectMutatedVars (toGlobal f n.Left) outSet (depth + 1)
                        | 2uy -> collectMutatedVars (toGlobal f n.Right) outSet (depth + 1)
                        | 3uy ->
                            collectMutatedVars (toGlobal f n.Left) outSet (depth + 1)
                            collectMutatedVars (toGlobal f n.Right) outSet (depth + 1)
                        | 4uy ->
                            for j = 0 to n.Right - 1 do
                                collectMutatedVars (toGlobal f (a.Extra.[n.Left + j])) outSet (depth + 1)
                        | 5uy ->
                            for j = 1 to n.Right - 1 do
                                collectMutatedVars (toGlobal f (a.Extra.[n.Left + j])) outSet (depth + 1)
                        | _ -> ()

            /// Extract `(fnG, fullArgs)` from `f a1 .. ak`, `x |> f a1 ..`, or `f a1 .. <| x`.
            let tryExtractCall (g: int) : struct (int * int[]) =
                let u = unwrapParen g
                if u < 0 || u >= sn then struct (-1, Array.empty)
                else
                    match nk.[u] with
                    | NodeKind.ExprApp -> unwrapApp u
                    | NodeKind.ExprInfix ->
                        let uf = int nf.[u]
                        let un = arenaNodes.[uf].[so.[u]]
                        let op = tokSpanAt arenas uf un.Token
                        if spanEq op "|>"B then
                            let lhsG = toGlobal uf un.Left
                            let rhsG = unwrapParen (toGlobal uf un.Right)
                            if rhsG >= 0 && rhsG < sn then
                                let struct (fnG, rArgs) = unwrapApp rhsG
                                let fullArgs = Array.zeroCreate<int> (rArgs.Length + 1)
                                for i = 0 to rArgs.Length - 1 do fullArgs.[i] <- rArgs.[i]
                                fullArgs.[rArgs.Length] <- lhsG
                                struct (fnG, fullArgs)
                            else struct (-1, Array.empty)
                        elif spanEq op "<|"B then
                            let lhsG = unwrapParen (toGlobal uf un.Left)
                            let rhsG = toGlobal uf un.Right
                            if lhsG >= 0 && lhsG < sn then
                                let struct (fnG, lArgs) = unwrapApp lhsG
                                let fullArgs = Array.zeroCreate<int> (lArgs.Length + 1)
                                for i = 0 to lArgs.Length - 1 do fullArgs.[i] <- lArgs.[i]
                                fullArgs.[lArgs.Length] <- rhsG
                                struct (fnG, fullArgs)
                            else struct (-1, Array.empty)
                        else struct (-1, Array.empty)
                    | _ -> struct (-1, Array.empty)

            let isArrayOrViewSetFn (fnG: int) : bool =
                if fnG < 0 || fnG >= sn then false
                else
                    let mId = PhgIntrinsicTag.moduleOf intr.[fnG]
                    if (mId = PhgIntrinsicModule.Array || mId = PhgIntrinsicModule.View || mId = PhgIntrinsicModule.BorrowedView) &&
                       nk.[fnG] = NodeKind.ExprLongIdent then
                        let ff = int nf.[fnG]
                        let fnN = arenaNodes.[ff].[so.[fnG]]
                        fnN.Right >= 2 && spanEq (tokSpanAt arenas ff (arenaExtra.[ff].[fnN.Left + fnN.Right - 1])) "set"B
                    else false

            let localPartialContracts = Dictionary<int, int * int[]>(8)
            let lastCallOldOffset = Dictionary<int, int>(8)
            let mutable nextHavocVar = -6000000

            /// Snapshot any variable referenced inside `Contract.old` of a callee's `ensure` BEFORE write-invalidation drops it!
            let snapshotCallOld (ensures: (int * int * int)[]) (sub: Dictionary<int, int>) (env: FactEnv) : int =
                let mutable allocated = 0
                let rec scan (ng: int) (d: int) =
                    if ng < 0 || ng >= sn || d > 16 then ()
                    else
                        let u = unwrapParen ng
                        let uf = int nf.[u]
                        let ua = &arenas.[uf]
                        let un = ua.Nodes.[so.[u]]
                        if isContractOldCall u then
                            if allocated = 0 then
                                allocated <- nextCallOldOffset
                                nextCallOldOffset <- nextCallOldOffset + 100000
                            let prevEnv = activeEnv
                            activeEnv <- Some env
                            let argLin = tryLinearize (toGlobal uf un.Right) (Some sub) 0
                            activeEnv <- prevEnv
                            match argLin with
                            | Some le ->
                                for (v, _) in le.Terms do
                                    let preV = -(abs v + allocated)
                                    let r = env.Resolve(Lin.var v)
                                    let struct (hasHi, hi) = env.TryUpperBound(r)
                                    let struct (hasLo, negLo) = env.TryUpperBound(Lin.scale -1L r)
                                    if hasLo then env.AddVarLo(preV, -negLo)
                                    if hasHi then env.AddVarHi(preV, hi)
                                    let mutable mentionsMut = false
                                    for (rv, _) in r.Terms do
                                        if mutableBindings.Contains(rv) then mentionsMut <- true
                                    if not mentionsMut then env.AddSymEq(preV, r)
                            | None -> ()
                        else
                            match childLayoutTable.[int nk.[u]] with
                            | 1uy -> scan (toGlobal uf un.Left) (d + 1)
                            | 2uy -> scan (toGlobal uf un.Right) (d + 1)
                            | 3uy ->
                                scan (toGlobal uf un.Left) (d + 1)
                                scan (toGlobal uf un.Right) (d + 1)
                            | 4uy ->
                                for j = 0 to un.Right - 1 do
                                    scan (toGlobal uf (ua.Extra.[un.Left + j])) (d + 1)
                            | _ -> ()
                for (_, _, ensPredG) in ensures do
                    scan ensPredG 0
                allocated

            /// Recursively pair return pattern (`ensure fun (lo, hi) -> ...`) with LHS destructuring pattern (`let (a, b) = ...`).
            let rec bindPatternToPattern (ensPatG: int) (lhsPatG: int) (sub: Dictionary<int, int>) (depth: int) : unit =
                if ensPatG < 0 || ensPatG >= sn || lhsPatG < 0 || lhsPatG >= sn || depth > 8 then ()
                else
                    let ef = int nf.[ensPatG]
                    let ea = &arenas.[ef]
                    let en = ea.Nodes.[so.[ensPatG]]
                    let lf = int nf.[lhsPatG]
                    let la = &arenas.[lf]
                    let ln = la.Nodes.[so.[lhsPatG]]
                    match nk.[ensPatG] with
                    | NodeKind.PatParen | NodeKind.PatTyped ->
                        bindPatternToPattern (toGlobal ef en.Left) lhsPatG sub (depth + 1)
                    | NodeKind.PatNamed ->
                        let struct (lhsVid, _) = getPatParamVar lhsPatG
                        if lhsVid >= 0 then sub.[ensPatG] <- lhsVid
                    | NodeKind.PatTuple ->
                        let mutable lCur = lhsPatG
                        while lCur >= 0 && lCur < sn && (nk.[lCur] = NodeKind.PatParen || nk.[lCur] = NodeKind.PatTyped) do
                            let cf = int nf.[lCur]
                            lCur <- toGlobal cf (arenaNodes.[cf].[so.[lCur]].Left)
                        if lCur >= 0 && lCur < sn && nk.[lCur] = NodeKind.PatTuple then
                            let tf = int nf.[lCur]
                            let ta = &arenas.[tf]
                            let tn = ta.Nodes.[so.[lCur]]
                            for i = 0 to min en.Right tn.Right - 1 do
                                bindPatternToPattern (toGlobal ef (ea.Extra.[en.Left + i])) (toGlobal tf (ta.Extra.[tn.Left + i])) sub (depth + 1)
                    | _ -> ()

            /// Detect `xs |> List.filter p` or `List.filter p xs` (and Array/Seq/View).
            let tryMatchCollectionFilterOrMap (g: int) : struct (byte * int * int) =
                // Returns: (0=none, 1=filter, 2=map), predOrFnG, srcCollG
                let cur = unwrapParen g
                if cur < 0 || cur >= sn then struct (0uy, -1, -1)
                else
                    let f = int nf.[cur]
                    let n = arenaNodes.[f].[so.[cur]]
                    let classifyOp (fnG: int) : byte =
                        if fnG >= 0 && fnG < sn then
                            let mId = PhgIntrinsicTag.moduleOf intr.[fnG]
                            if mId = PhgIntrinsicModule.List || mId = PhgIntrinsicModule.Array ||
                               mId = PhgIntrinsicModule.Seq || mId = PhgIntrinsicModule.View then
                                let fnN = arenas.[int nf.[fnG]].Nodes.[so.[fnG]]
                                if nk.[fnG] = NodeKind.ExprLongIdent && fnN.Right >= 2 then
                                    let opSpan = tokSpanAt arenas (int nf.[fnG]) (arenas.[int nf.[fnG]].Extra.[fnN.Left + fnN.Right - 1])
                                    if spanEq opSpan "filter"B then 1uy
                                    elif spanEq opSpan "map"B then 2uy
                                    else 0uy
                                else 0uy
                            else 0uy
                        else 0uy
                    // Direct call: `List.filter p xs` / `List.map f xs`
                    if nk.[cur] = NodeKind.ExprApp then
                        let struct (fnG, args) = unwrapApp cur
                        let tag = classifyOp fnG
                        if tag <> 0uy && args.Length = 2 then struct (tag, args.[0], args.[1])
                        else struct (0uy, -1, -1)
                    // Pipe: `xs |> List.filter p` / `xs |> List.map f`
                    elif nk.[cur] = NodeKind.ExprInfix && spanEq (tokSpanAt arenas f n.Token) "|>"B then
                        let srcG = toGlobal f n.Left
                        let rhsG = unwrapParen (toGlobal f n.Right)
                        if rhsG >= 0 && rhsG < sn && nk.[rhsG] = NodeKind.ExprApp then
                            let struct (fnG, args) = unwrapApp rhsG
                            let tag = classifyOp fnG
                            if tag <> 0uy && args.Length = 1 then struct (tag, args.[0], srcG)
                            else struct (0uy, -1, -1)
                        else struct (0uy, -1, -1)
                    else struct (0uy, -1, -1)

            /// Recursively bind return pattern (`PatNamed`, `PatTuple`) against return expression (`ExprTuple`, etc.)
            let rec bindReturnPattern (patG: int) (retExprG: int) (sub: Dictionary<int, int>) (depth: int) : unit =
                if patG < 0 || patG >= sn || retExprG < 0 || retExprG >= sn || depth > 8 then ()
                else
                    let pf = int nf.[patG]
                    let pa = &arenas.[pf]
                    let pn = pa.Nodes.[so.[patG]]
                    match nk.[patG] with
                    | NodeKind.PatParen | NodeKind.PatTyped ->
                        bindReturnPattern (toGlobal pf pn.Left) retExprG sub (depth + 1)
                    | NodeKind.PatNamed ->
                        sub.[patG] <- retExprG
                    | NodeKind.PatTuple ->
                        let retU = unwrapParen retExprG
                        if retU >= 0 && retU < sn && nk.[retU] = NodeKind.ExprTuple then
                            let rf = int nf.[retU]
                            let ra = &arenas.[rf]
                            let rn = ra.Nodes.[so.[retU]]
                            for i = 0 to min pn.Right rn.Right - 1 do
                                bindReturnPattern (toGlobal pf (pa.Extra.[pn.Left + i])) (toGlobal rf (ra.Extra.[rn.Left + i])) sub (depth + 1)
                    | _ -> ()

            /// Verify `ensure` postconditions of `curOwner` when `retG` is a return leaf (hoisted outside `checkExpr` to avoid per-frame closure allocation!).
            let checkReturnEnsures (curOwner: FnContractSummary option) (retG: int) (retEnv: FactEnv) =
                match curOwner with
                | Some sum when sum.Ensures.Length > 0 && not sum.IsExternVal ->
                    for (clauseG, rPatG, predG) in sum.Ensures do
                        let subOpt =
                            if rPatG >= 0 then
                                let m = Dictionary<int, int>(2)
                                bindReturnPattern rPatG retG m 0
                                if m.Count > 0 then Some m else None
                            else None
                        let outcome = evalPred predG subOpt retEnv 0
                        recordOutcome sum.OwnerNodeG clauseG predG -1 PhgContractClauseKind.Ensure outcome false
                | _ -> ()

            /// Check an expression subtree under `env`, verifying `check`, `prove`, calls, loops, and `ensure` on return leaves!
            /// Walks `ExprSeq`, `ExprLetOrUse`, and `ExprTyped` tails iteratively so long functions never blow the thread stack!
            let tryDischargeBoundsSite (siteG: int) (arrG: int) (idxG: int) (env: FactEnv) =
                let mutable obList : ResizeArray<int> = null
                if pendingBoundsBySite.TryGetValue(siteG, &obList) && obList.Count > 0 then
                    let prevEnv = activeEnv
                    activeEnv <- Some env
                    let ieOpt = tryLinearize idxG None 0
                    activeEnv <- prevEnv
                    match ieOpt, tryCollectionLengthVar arrG None with
                    | Some ie, Some lenV ->
                        env.AddVarLo(lenV, 0L)
                        let ge0 = env.CheckLeZero(Lin.scale -1L ie) = Proved
                        let ltLen = env.CheckLeZero(Lin.add (Lin.sub ie (Lin.var lenV)) (Lin.constant 1L)) = Proved
                        if ge0 && ltLen then
                            for oi in obList do
                                obligations.SetStatus(oi, PhgObligationStatus.DischargedStatically)
                    | _ -> ()

            let tryDischargeDivSite (siteG: int) (divG: int) (env: FactEnv) (hasContractOrGuard: bool) =
                if hasContractOrGuard then
                    let mutable obList : ResizeArray<int> = null
                    if pendingDivBySite.TryGetValue(siteG, &obList) && obList.Count > 0 then
                        let prevEnv = activeEnv
                        activeEnv <- Some env
                        let deOpt = tryLinearize divG None 0
                        activeEnv <- prevEnv
                        match deOpt with
                        | Some de when env.CheckNeqZero(de) = Proved ->
                            for oi in obList do
                                obligations.SetStatus(oi, PhgObligationStatus.DischargedStatically)
                        | _ -> ()

            let tryDecodeRangeAux (auxBits: int) : struct (bool * int64 * int64) =
                let bits = auxBits &&& 0xFF
                let isSigned = (auxBits &&& 0x100) <> 0
                if bits <= 0 || bits > 64 then struct (false, 0L, 0L)
                elif isSigned then
                    if bits = 64 then struct (true, Int64.MinValue, Int64.MaxValue)
                    else
                        let half = 1L <<< (bits - 1)
                        struct (true, -half, half - 1L)
                else
                    if bits >= 63 then struct (true, 0L, Int64.MaxValue)
                    else struct (true, 0L, (1L <<< bits) - 1L)

            let exprFitsRangeInEnv (exprG: int) (minAllowed: int64) (maxAllowed: int64) (env: FactEnv) : bool =
                if exprG < 0 || exprG >= sn then false
                else
                    let prevEnv = activeEnv
                    activeEnv <- Some env
                    let leOpt = tryLinearize exprG None 0
                    activeEnv <- prevEnv
                    match leOpt with
                    | Some le ->
                        let loOk =
                            if minAllowed = Int64.MinValue then true
                            else env.CheckLeZero(Lin.add (Lin.scale -1L le) (Lin.constant minAllowed)) = Proved
                        let hiOk =
                            if not loOk then false
                            elif maxAllowed = Int64.MaxValue then true
                            else env.CheckLeZero(Lin.add le (Lin.constant (-maxAllowed))) = Proved
                        loOk && hiOk
                    | None -> false

            let exprFitsRangeInRev (exprG: int) (minAllowed: int64) (maxAllowed: int64) : bool =
                exprG >= 0 && exprG < sn &&
                Bitset.test rev.RangeValid exprG &&
                rev.RangeMin.[exprG] >= minAllowed &&
                rev.RangeMax.[exprG] <= maxAllowed

            let tryDischargeRangeExprSite (siteG: int) (srcG: int) (env: FactEnv) =
                let mutable obList : ResizeArray<int> = null
                if pendingRangeBySite.TryGetValue(siteG, &obList) && obList.Count > 0 then
                    for oi in obList do
                        let ob = obligations.Items.[oi]
                        if ob.Status = PhgObligationStatus.PendingSolver then
                            let struct (okAux, minA, maxA) = tryDecodeRangeAux ob.AuxBits
                            if okAux && exprFitsRangeInEnv srcG minA maxA env then
                                obligations.SetStatus(oi, PhgObligationStatus.DischargedStatically)

            let tryDischargeExternRangeSite (callG: int) (calleeG: int) (args: int[]) (env: FactEnv) =
                let mutable obList : ResizeArray<int> = null
                if calleeG >= 0 && pendingRangeBySite.TryGetValue(callG, &obList) && obList.Count > 0 then
                    let extId = rev.Boundaries.TryFindByBinding(calleeG)
                    if extId >= 0 then
                        let ext = rev.Boundaries.Externs.[extId]
                        for oi in obList do
                            let ob = obligations.Items.[oi]
                            if ob.Status = PhgObligationStatus.PendingSolver then
                                let struct (okAux, minA, maxA) = tryDecodeRangeAux ob.AuxBits
                                if okAux then
                                    let mutable matched = 0
                                    let mutable allFit = true
                                    for ci = 0 to ext.ParamCount - 1 do
                                        if allFit then
                                            let p = rev.Boundaries.Params.[ext.ParamStart + ci]
                                            let pBits =
                                                match p.CarrierTag, p.WidthOrAux with
                                                | BoundaryCarrierTag.Sint, 0 | BoundaryCarrierTag.Uint, 0 -> 8
                                                | BoundaryCarrierTag.Sint, 1 | BoundaryCarrierTag.Uint, 1 -> 16
                                                | BoundaryCarrierTag.Sint, 2 | BoundaryCarrierTag.Uint, 2 -> 32
                                                | BoundaryCarrierTag.Sint, 3 | BoundaryCarrierTag.Uint, 3 -> 64
                                                | _ -> 0
                                            if pBits > 0 && p.ClefParamOrd >= 0 && p.ClefParamOrd < args.Length then
                                                let pAux = pBits ||| (if p.CarrierTag = BoundaryCarrierTag.Sint then 0x100 else 0)
                                                if pAux = ob.AuxBits then
                                                    matched <- matched + 1
                                                    let argG = args.[p.ClefParamOrd]
                                                    if not (exprFitsRangeInEnv argG minA maxA env || exprFitsRangeInRev argG minA maxA) then
                                                        allFit <- false
                                    if matched > 0 && allFit then
                                        obligations.SetStatus(oi, PhgObligationStatus.DischargedStatically)

            let rec checkExpr (g: int) (env: FactEnv) (curOwner: FnContractSummary option) (isReturnPos: bool) (depth: int) : unit =
                if g < 0 || g >= sn || depth > 48 then ()
                else
                    let mutable nextG = g
                    let mutable curEnv = env
                    let mutable keepGoing = true
                    while keepGoing && nextG >= 0 && nextG < sn do
                        keepGoing <- false
                        let cur = unwrapParen nextG
                        let f = int nf.[cur]
                        let a = &arenas.[f]
                        let n = a.Nodes.[so.[cur]]
                        let env = curEnv

                        match nk.[cur] with
                        | NodeKind.ExprSeq ->
                            let lG = toGlobal f n.Left
                            let rG = toGlobal f n.Right
                            // When `lhs` is `check P else errExpr`:
                            //   - `elseG` runs under `not P` (with `isReturnPos` preserved)
                            //   - `rG` runs under `P` in a CLONED `thenEnv` so `P` NEVER leaks out of `(check P else e; rest)` into an enclosing `let`/block!
                            //   - When `elseG < 0` (bare `check P`), failure traps/aborts, so `P` soundly holds in `env` afterwards.
                            if lG >= 0 && lG < sn && nk.[lG] = NodeKind.ExprCheck then
                                let lf = int nf.[lG]
                                let ln = arenaNodes.[lf].[so.[lG]]
                                let predG = toGlobal lf ln.Left
                                let elseG = toGlobal lf ln.Right
                                checkDefinedness predG env 0
                                let outcome = evalPred predG None env 0
                                let ownerG = match curOwner with Some s -> s.OwnerNodeG | None -> -1
                                recordOutcome ownerG lG predG elseG PhgContractClauseKind.Check outcome true
                                if elseG >= 0 then
                                    let elseEnv = env.Clone()
                                    assumePred predG None false elseEnv 0
                                    checkExpr elseG elseEnv curOwner isReturnPos (depth + 1)
                                    let thenEnv = env.Clone()
                                    if outcome <> Refuted then
                                        assumePred predG None true thenEnv 0
                                    if isReturnPos then
                                        // Tail continuation: iterate directly under `thenEnv`!
                                        curEnv <- thenEnv
                                        nextG <- rG
                                        keepGoing <- true
                                    else
                                        checkExpr rG thenEnv curOwner false (depth + 1)
                                        let bMuts = HashSet<int>()
                                        collectMutatedVars elseG bMuts 0
                                        collectMutatedVars rG bMuts 0
                                        if bMuts.Count > 0 then env.DropMutated(bMuts)
                                else
                                    if outcome <> Refuted then
                                        assumePred predG None true env 0
                                    nextG <- rG
                                    keepGoing <- true
                            else
                                checkExpr lG env curOwner false (depth + 1)
                                nextG <- rG
                                keepGoing <- true

                        | NodeKind.ExprCheck ->
                            let predG = toGlobal f n.Left
                            let elseG = toGlobal f n.Right
                            checkDefinedness predG env 0
                            let outcome = evalPred predG None env 0
                            let ownerG = match curOwner with Some s -> s.OwnerNodeG | None -> -1
                            recordOutcome ownerG cur predG elseG PhgContractClauseKind.Check outcome true
                            if elseG >= 0 then
                                let elseEnv = env.Clone()
                                assumePred predG None false elseEnv 0
                                checkExpr elseG elseEnv curOwner isReturnPos (depth + 1)
                            if outcome <> Refuted then
                                assumePred predG None true env 0
                            if isReturnPos && elseG < 0 then checkReturnEnsures curOwner cur env

                        | NodeKind.ExprProve ->
                            checkProveNode cur f n env curOwner isReturnPos depth

                        | NodeKind.ExprLongIdentSet | NodeKind.ExprSet | NodeKind.ExprDotSet ->
                            // Mutable assignment outside loops: check RHS, drop stale facts on LHS (including record field vars!), record updated bounds/value!
                            let lhsG = toGlobal f n.Left
                            let rhsG = toGlobal f n.Right
                            checkExpr rhsG env curOwner false (depth + 1)
                            if lhsG >= 0 && lhsG < sn then
                                let v =
                                    match tryLinearize lhsG None 0 with
                                    | Some le when le.Terms.Length = 1 && le.Const = 0L && snd le.Terms.[0] = 1L -> fst le.Terms.[0]
                                    | _ -> getCanonicalVarId lhsG None
                                let prevEnv = activeEnv
                                activeEnv <- Some env
                                let rawRhsOpt = tryLinearize rhsG None 0
                                activeEnv <- prevEnv
                                let resolvedOpt = rawRhsOpt |> Option.map env.Resolve
                                let boundsOpt =
                                    match resolvedOpt with
                                    | Some r ->
                                        let struct (hasHi, hi) = env.TryUpperBound(r)
                                        let struct (hasLo, negLo) = env.TryUpperBound(Lin.scale -1L r)
                                        Some (struct (hasLo, -negLo, hasHi, hi))
                                    | None -> None
                                let mutS = HashSet<int>()
                                mutS.Add(v) |> ignore
                                env.DropMutated(mutS)
                                if v <= -50_000_000 then
                                    // Also drop exact-match KnownPreds/RefutedPreds mentioning this record receiver's field!
                                    let baseId = getCanonicalVarId lhsG None
                                    let prefix = "#" + string baseId + "."
                                    let dropPreds (hs: HashSet<string>) =
                                        let rem = ResizeArray<string>()
                                        for k in hs do if k.Contains(prefix) then rem.Add(k)
                                        for k in rem do hs.Remove(k) |> ignore
                                    dropPreds env.KnownPreds
                                    dropPreds env.RefutedPreds
                                match boundsOpt with
                                | Some (struct (hasLo, lo, hasHi, hi)) ->
                                    if hasLo then env.AddVarLo(v, lo)
                                    if hasHi then env.AddVarHi(v, hi)
                                | None -> ()
                                match resolvedOpt with
                                | Some r -> env.AddSymEq(v, r)
                                | None -> ()
                            if isReturnPos then checkReturnEnsures curOwner cur env

                        | NodeKind.ExprLetOrUse ->
                            let bodyG = checkLetBindings cur f n env curOwner depth
                            if bodyG >= 0 then
                                nextG <- bodyG
                                keepGoing <- true

                        | NodeKind.ExprIf ->
                            if n.Right >= 2 then
                                let cG = toGlobal f (a.Extra.[n.Left])
                                let tG = toGlobal f (a.Extra.[n.Left + 1])
                                checkExpr cG env curOwner false (depth + 1)
                                let et = env.Clone()
                                assumePred cG None true et 0
                                checkExpr tG et curOwner isReturnPos (depth + 1)
                                if n.Right >= 3 then
                                    let eG = toGlobal f (a.Extra.[n.Left + 2])
                                    let ef = env.Clone()
                                    assumePred cG None false ef 0
                                    checkExpr eG ef curOwner isReturnPos (depth + 1)
                                elif isReturnPos then
                                    // One-armed `if c then ...` has implicit `else ()` -> MUST still verify `ensure` when `not c`!
                                    let ef = env.Clone()
                                    assumePred cG None false ef 0
                                    checkReturnEnsures curOwner cur ef
                                if not isReturnPos then
                                    // Drop stale facts on any variable mutated inside either branch!
                                    let bMuts = HashSet<int>()
                                    collectMutatedVars tG bMuts 0
                                    if n.Right >= 3 then collectMutatedVars (toGlobal f (a.Extra.[n.Left + 2])) bMuts 0
                                    if bMuts.Count > 0 then env.DropMutated(bMuts)

                        | NodeKind.ExprMatch ->
                            checkMatchNode cur f n env curOwner isReturnPos depth

                        | NodeKind.ExprWhile | NodeKind.ExprWhileBang ->
                            checkWhileNode cur f n env curOwner isReturnPos depth

                        | NodeKind.ExprFor ->
                            checkForNode cur f n env curOwner isReturnPos depth

                        | NodeKind.ExprForEach ->
                            checkForEachNode cur f n env curOwner isReturnPos depth

                        | NodeKind.ExprApp ->
                            // Check quantified collection `List.map f xs` / `Array.map f xs`
                            let struct (collTag, mapFnG, srcCollG) = tryMatchCollectionFilterOrMap cur
                            if collTag = 2uy && mapFnG >= 0 && srcCollG >= 0 then
                                checkExpr srcCollG env curOwner false (depth + 1)
                                checkCollectionMapCall cur mapFnG srcCollG env curOwner
                            else
                                let struct (fnG, args) = unwrapApp cur
                                for argG in args do
                                    checkExpr argG env curOwner false (depth + 1)
                                checkCallSite cur fnG args env curOwner
                                if rev.NumericMeet.[cur].Kind = PhgMeetKind.Truncate then
                                    tryDischargeRangeExprSite cur (toGlobal f n.Right) env
                            if isReturnPos then checkReturnEnsures curOwner cur env

                        | NodeKind.ExprInfix ->
                            let opSpan = tokSpanAt arenas f n.Token
                            // Check piped `xs |> List.map f`!
                            let struct (collTag, mapFnG, srcCollG) = tryMatchCollectionFilterOrMap cur
                            if collTag = 2uy && mapFnG >= 0 && srcCollG >= 0 then
                                checkExpr srcCollG env curOwner false (depth + 1)
                                checkCollectionMapCall cur mapFnG srcCollG env curOwner
                            elif spanEq opSpan "|>"B then
                                let lhsG = toGlobal f n.Left
                                let rhsG = unwrapParen (toGlobal f n.Right)
                                checkExpr lhsG env curOwner false (depth + 1)
                                if rhsG >= 0 && rhsG < sn then
                                    let struct (fnG, rArgs) = unwrapApp rhsG
                                    for aG in rArgs do checkExpr aG env curOwner false (depth + 1)
                                    let fullArgs = Array.zeroCreate<int> (rArgs.Length + 1)
                                    for i = 0 to rArgs.Length - 1 do fullArgs.[i] <- rArgs.[i]
                                    fullArgs.[rArgs.Length] <- lhsG
                                    checkCallSite cur fnG fullArgs env curOwner
                            elif spanEq opSpan "<|"B then
                                let lhsG = unwrapParen (toGlobal f n.Left)
                                let rhsG = toGlobal f n.Right
                                checkExpr rhsG env curOwner false (depth + 1)
                                if lhsG >= 0 && lhsG < sn then
                                    let struct (fnG, lArgs) = unwrapApp lhsG
                                    for aG in lArgs do checkExpr aG env curOwner false (depth + 1)
                                    let fullArgs = Array.zeroCreate<int> (lArgs.Length + 1)
                                    for i = 0 to lArgs.Length - 1 do fullArgs.[i] <- lArgs.[i]
                                    fullArgs.[lArgs.Length] <- rhsG
                                    checkCallSite cur fnG fullArgs env curOwner
                            else
                                let lhsG = toGlobal f n.Left
                                let rhsG = toGlobal f n.Right
                                checkExpr lhsG env curOwner false (depth + 1)
                                checkExpr rhsG env curOwner false (depth + 1)
                                if spanEq opSpan "/"B || spanEq opSpan "%"B then
                                    tryDischargeDivSite cur rhsG env (curOwner.IsSome || env.KnownPreds.Count > 0)
                            if isReturnPos then checkReturnEnsures curOwner cur env

                        | NodeKind.ExprLambda ->
                            // Check body inside lambda with cloned env (catches violated `require` / `check` inside lambdas!)
                            if n.Right >= 1 then
                                let lamEnv = env.Clone()
                                let bodyG = toGlobal f (a.Extra.[n.Left + n.Right - 1])
                                checkExpr bodyG lamEnv None false (depth + 1)
                            if isReturnPos then checkReturnEnsures curOwner cur env

                        | NodeKind.ExprIndexGet ->
                            let arrG = toGlobal f n.Left
                            let idxG = toGlobal f n.Right
                            checkExpr arrG env curOwner false (depth + 1)
                            checkExpr idxG env curOwner false (depth + 1)
                            tryDischargeBoundsSite cur arrG idxG env
                            if isReturnPos then checkReturnEnsures curOwner cur env

                        | NodeKind.ExprIndexSet ->
                            let targetG = toGlobal f n.Left
                            let valG = toGlobal f n.Right
                            checkExpr targetG env curOwner false (depth + 1)
                            checkExpr valG env curOwner false (depth + 1)
                            // Discharge ArrayIndexBounds on ExprIndexSet using inner ExprIndexGet (arr, idx)
                            if targetG >= 0 && targetG < sn && nk.[targetG] = NodeKind.ExprIndexGet then
                                let tf = int nf.[targetG]
                                let tn = arenaNodes.[tf].[so.[targetG]]
                                tryDischargeBoundsSite cur (toGlobal tf tn.Left) (toGlobal tf tn.Right) env
                            // Invalidate `CollectionForall` on mutated array/view!
                            if targetG >= 0 && targetG < sn then
                                let arrG =
                                    if nk.[targetG] = NodeKind.ExprIndexGet then
                                        let tf = int nf.[targetG]
                                        toGlobal tf (arenaNodes.[tf].[so.[targetG]].Left)
                                    else targetG
                                env.CollForall.Remove(getCanonicalVarId (unwrapParen arrG) None) |> ignore
                            if isReturnPos then checkReturnEnsures curOwner cur env

                        | NodeKind.ExprIdent | NodeKind.ExprLongIdent ->
                            // Contravariant higher-order soundness: coercing a function with `require` preconditions to an uncontracted
                            // value (`apply needPos -5`, `[ needPos ]`, returning `needPos`) requires its `require`s to hold unconditionally!
                            let isLocalLetRhs =
                                let p = par.[cur]
                                p >= 0 && p < sn && nk.[p] = NodeKind.Binding &&
                                par.[p] >= 0 && par.[p] < sn && nk.[par.[p]] = NodeKind.ExprLetOrUse
                            if not isLocalLetRhs then
                                let rt = refT.[cur]
                                let ownerG = match curOwner with Some s -> s.OwnerNodeG | None -> -1
                                let mutable pc : int * int[] = Unchecked.defaultof<int * int[]>
                                if rt >= 0 && localPartialContracts.TryGetValue(rt, &pc) then
                                    let (origCallee, prevArgs) = pc
                                    let mutable cSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                                    if fnContracts.TryGetValue(origCallee, &cSum) && cSum.Requires.Length > 0 then
                                        let sub = Dictionary<int, int>(prevArgs.Length)
                                        for i = 0 to min prevArgs.Length cSum.Params.Length - 1 do
                                            if cSum.Params.[i] >= 0 then sub.[cSum.Params.[i]] <- prevArgs.[i]
                                        for reqClauseG in cSum.Requires do
                                            let rf = int nf.[reqClauseG]
                                            let reqPredG = toGlobal rf (arenaNodes.[rf].[so.[reqClauseG]].Left)
                                            let outc = evalPred reqPredG (Some sub) env 0
                                            if outc <> Proved then
                                                recordOutcome ownerG cur reqPredG -1 PhgContractClauseKind.Require outc false
                                elif rt >= 0 then
                                    let mutable cSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                                    if fnContracts.TryGetValue(rt, &cSum) && cSum.Requires.Length > 0 && cSum.DeclKind <> NodeKind.RequireDecl && cSum.DeclKind <> NodeKind.ProveDecl then
                                        for reqClauseG in cSum.Requires do
                                            let rf = int nf.[reqClauseG]
                                            let reqPredG = toGlobal rf (arenaNodes.[rf].[so.[reqClauseG]].Left)
                                            let outc = evalPred reqPredG None env 0
                                            if outc <> Proved then
                                                recordOutcome ownerG cur reqPredG -1 PhgContractClauseKind.Require outc false
                            if isReturnPos then checkReturnEnsures curOwner cur env

                        | NodeKind.ExprTyped ->
                            let innerG = toGlobal f n.Left
                            tryDischargeRangeExprSite cur innerG env
                            nextG <- innerG
                            keepGoing <- true

                        | _ ->
                            // Recurse into ALL compound expression children (tuples, lists, arrays, records, prefix, index, dot, do, etc.)!
                            let ck = nk.[cur]
                            match childLayoutTable.[int ck] with
                            | 1uy -> checkExpr (toGlobal f n.Left) env curOwner false (depth + 1)
                            | 2uy -> checkExpr (toGlobal f n.Right) env curOwner false (depth + 1)
                            | 3uy ->
                                checkExpr (toGlobal f n.Left) env curOwner false (depth + 1)
                                checkExpr (toGlobal f n.Right) env curOwner false (depth + 1)
                            | 4uy ->
                                for j = 0 to n.Right - 1 do
                                    checkExpr (toGlobal f (a.Extra.[n.Left + j])) env curOwner false (depth + 1)
                            | 5uy ->
                                for j = 1 to n.Right - 1 do
                                    checkExpr (toGlobal f (a.Extra.[n.Left + j])) env curOwner false (depth + 1)
                            | _ -> ()
                            if isReturnPos then checkReturnEnsures curOwner cur env

            and checkProveNode (cur: int) (f: int) (n: Node) (env: FactEnv) (curOwner: FnContractSummary option) (isReturnPos: bool) (depth: int) : unit =
                let innerG = unwrapParen (toGlobal f n.Left)
                let ownerG = match curOwner with Some s -> s.OwnerNodeG | None -> -1
                if innerG >= 0 && innerG < sn then
                    // Check if this is a named lemma invocation `prove lemmaName a1 ... ak`
                    let struct (fnG, args) = unwrapApp innerG
                    let lemmaTarget = if fnG >= 0 && fnG < sn then refT.[fnG] else -1
                    let mutable lemmaSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                    if lemmaTarget >= 0 && contracts.IsNamedProve(lemmaTarget) && fnContracts.TryGetValue(lemmaTarget, &lemmaSum) then
                        // 1. Definedness check on every argument (`CCS8481`)!
                        for aG in args do
                            checkDefinedness aG env 0
                        // 2. Exact arity check — partial lemma calls must never inject unbound ensures!
                        if args.Length <> lemmaSum.Params.Length then
                            recordOutcome ownerG cur innerG -1 PhgContractClauseKind.Prove Unsettled false
                        else
                            let sub = Dictionary<int, int>(args.Length)
                            for i = 0 to args.Length - 1 do
                                if lemmaSum.Params.[i] >= 0 then sub.[lemmaSum.Params.[i]] <- args.[i]
                            // 3. Direct OR mutual/indirect cycle termination check (`CCS8486`/`CCS8487`)!
                            let mutable termOk = true
                            match curOwner with
                            | Some own when own.DeclKind = NodeKind.ProveDecl && (lemmaTarget = own.OwnerNodeG || lemmaCanReach lemmaTarget own.OwnerNodeG) ->
                                if own.Decreases.Length = 0 || lemmaSum.Decreases.Length = 0 then
                                    addDiag CompilerDiagCode.LemmaMissingDecreases cur
                                    termOk <- false
                                else
                                    let ownDecG = own.Decreases.[0]
                                    let tgtDecG = lemmaSum.Decreases.[0]
                                    let odf = int nf.[ownDecG]
                                    let tdf = int nf.[tgtDecG]
                                    let ownMG = toGlobal odf (arenaNodes.[odf].[so.[ownDecG]].Left)
                                    let tgtMG = toGlobal tdf (arenaNodes.[tdf].[so.[tgtDecG]].Left)
                                    let prevEnv = activeEnv
                                    activeEnv <- Some env
                                    let mPair = tryLinearize ownMG None 0, tryLinearize tgtMG (Some sub) 0
                                    activeEnv <- prevEnv
                                    let okDec =
                                        match mPair with
                                        | Some entryLe, Some recLe ->
                                            let ge0 = env.CheckLeZero(Lin.scale -1L entryLe) = Proved
                                            let ltEntry = env.CheckLeZero(Lin.add (Lin.sub recLe entryLe) (Lin.constant 1L)) = Proved
                                            ge0 && ltEntry
                                        | _ -> false
                                    if not okDec then
                                        addDiag CompilerDiagCode.DecreasesNotWellFounded cur
                                        termOk <- false
                                    else
                                        contracts.AddClause(own.OwnerNodeG, ownDecG, ownMG, -1, PhgContractClauseKind.Decreases, PhgContractDischarge.Proved, 0uy, cur) |> ignore
                            | _ -> ()
                            let mutable allReqOk = termOk
                            for reqClauseG in lemmaSum.Requires do
                                let rf = int nf.[reqClauseG]
                                let reqPredG = toGlobal rf (arenaNodes.[rf].[so.[reqClauseG]].Left)
                                let outc = evalPred reqPredG (Some sub) env 0
                                if outc <> Proved then allReqOk <- false
                                recordOutcome ownerG cur reqPredG -1 PhgContractClauseKind.Prove outc false
                            if allReqOk then
                                // Lemma discharged -> inject its `ensure` postconditions into `env`!
                                for (_, _, ensPredG) in lemmaSum.Ensures do
                                    assumePred ensPredG (Some sub) true env 0
                                if lemmaSum.Requires.Length = 0 then
                                    contracts.AddClause(ownerG, cur, innerG, -1, PhgContractClauseKind.Prove, PhgContractDischarge.Proved, 0uy, lemmaTarget) |> ignore
                    else
                        checkDefinedness innerG env 0
                        let outc = evalPred innerG None env 0
                        recordOutcome ownerG cur innerG -1 PhgContractClauseKind.Prove outc false
                        if outc = Proved then
                            assumePred innerG None true env 0
                // CRITICAL: if `prove` is the final expression of a lemma/function, still verify enclosing `ensure`!
                if isReturnPos then checkReturnEnsures curOwner cur env


            and checkLetBindings (cur: int) (f: int) (n: Node) (env: FactEnv) (curOwner: FnContractSummary option) (depth: int) : int =
                // Check each local binding RHS, refine `env` with symbolic equality & callee `ensure` / `filter` facts!
                let bindCount = n.Right - 1
                for bi = 0 to bindCount - 1 do
                    let bG = toGlobal f (arenaExtra.[f].[n.Left + bi])
                    if bG >= 0 && bG < sn && nk.[bG] = NodeKind.Binding then
                        let bf = int nf.[bG]
                        let bn = arenaNodes.[bf].[so.[bG]]
                        if bn.Right >= 2 then
                            let headPatG = toGlobal bf (arenaExtra.[bf].[bn.Left])
                            let rhsG = toGlobal bf (arenaExtra.[bf].[bn.Left + 1])
                            let mutable localFnSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                            if fnContracts.TryGetValue(bG, &localFnSum) then
                                verifyFunctionSummary localFnSum (Some env) (depth + 1)
                            else
                                checkExpr rhsG env curOwner false (depth + 1)
                                tryDischargeRangeExprSite bG rhsG env
                                let struct (lhsVid, _) = getPatParamVar headPatG
                                // NativeTypeChecker registers value `let x = rhs` symbols under `bG` (Binding node), while PhgBuilder may reference `lhsVid` (PatNamed); record both!
                                let bindTargets =
                                    if lhsVid >= 0 && lhsVid <> bG then [| bG; lhsVid |]
                                    else [| bG |]
                                // Record linear equality `x = rhs`
                                let prevEnv = activeEnv
                                activeEnv <- Some env
                                let rhsLin = tryLinearize rhsG None 0
                                activeEnv <- prevEnv
                                match rhsLin with
                                | Some le ->
                                    let struct (okI, lo, hi) = env.TryInterval(le)
                                    for vid in bindTargets do
                                        env.AddSymEq(vid, le)
                                        if okI then env.AddVarLo(vid, lo); env.AddVarHi(vid, hi)
                                | None -> ()
                                // Record callee `ensure` postconditions (for direct AND piped calls, including tuple destructuring!) and partial-application tracking!
                                let rhsU = unwrapParen rhsG
                                let struct (callFnG, callArgs) = tryExtractCall rhsU
                                if callFnG >= 0 && callFnG < sn then
                                    let rawCalleeG = refT.[callFnG]
                                    let struct (calleeG, fullArgs) =
                                        let mutable pc : int * int[] = Unchecked.defaultof<int * int[]>
                                        if rawCalleeG >= 0 && localPartialContracts.TryGetValue(rawCalleeG, &pc) then
                                            let (origCallee, prevArgs) = pc
                                            let combined = Array.zeroCreate<int> (prevArgs.Length + callArgs.Length)
                                            Array.Copy(prevArgs, 0, combined, 0, prevArgs.Length)
                                            Array.Copy(callArgs, 0, combined, prevArgs.Length, callArgs.Length)
                                            struct (origCallee, combined)
                                        else struct (rawCalleeG, callArgs)
                                    let mutable cSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                                    if calleeG >= 0 && fnContracts.TryGetValue(calleeG, &cSum) then
                                        if fullArgs.Length >= cSum.Params.Length && cSum.Params.Length > 0 && cSum.Ensures.Length > 0 then
                                            let prevOldOff = activeOldOffset
                                            let mutable recordedOff = 0
                                            if lastCallOldOffset.TryGetValue(rhsU, &recordedOff) && recordedOff > 0 then
                                                activeOldOffset <- recordedOff
                                            let sub = Dictionary<int, int>(cSum.Params.Length + 2)
                                            for i = 0 to cSum.Params.Length - 1 do
                                                if cSum.Params.[i] >= 0 then sub.[cSum.Params.[i]] <- fullArgs.[i]
                                            for (_, rPatG, ensPredG) in cSum.Ensures do
                                                if rPatG >= 0 then
                                                    let struct (rVid, _) = getPatParamVar rPatG
                                                    if rVid >= 0 then
                                                        for vid in bindTargets do
                                                            let eSub = Dictionary<int, int>(sub)
                                                            eSub.[rVid] <- vid
                                                            assumePred ensPredG (Some eSub) true env 0
                                                    else
                                                        let eSub = Dictionary<int, int>(sub)
                                                        bindPatternToPattern rPatG headPatG eSub 0
                                                        assumePred ensPredG (Some eSub) true env 0
                                                else
                                                    assumePred ensPredG (Some sub) true env 0
                                            activeOldOffset <- prevOldOff
                                        elif fullArgs.Length > 0 && fullArgs.Length < cSum.Params.Length && cSum.Requires.Length > 0 then
                                            for vid in bindTargets do
                                                localPartialContracts.[vid] <- (calleeG, fullArgs)
                                elif rhsU >= 0 && rhsU < sn && (nk.[rhsU] = NodeKind.ExprIdent || nk.[rhsU] = NodeKind.ExprLongIdent) then
                                    // Propagate `CollectionForall` across immutable variable aliases (`let ys = pos`)!
                                    let srcVar = getCanonicalVarId rhsU None
                                    let mutable srcPreds : ResizeArray<int> = null
                                    if env.CollForall.TryGetValue(srcVar, &srcPreds) then
                                        for vid in bindTargets do
                                            for pFnG in srcPreds do env.AddCollectionForall(vid, pFnG)
                                    // Track local function alias (`let f = needPos`) for partial/escape checking
                                    let rt = refT.[rhsU]
                                    let mutable cSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                                    if rt >= 0 && fnContracts.TryGetValue(rt, &cSum) && cSum.Requires.Length > 0 then
                                        for vid in bindTargets do
                                            localPartialContracts.[vid] <- (rt, Array.empty)
                                // Quantified collection propagation: `let ys = List.filter p xs` or `xs |> List.filter p`
                                let struct (collTag, predFnG, _) = tryMatchCollectionFilterOrMap rhsG
                                if collTag = 1uy && predFnG >= 0 then
                                    for vid in bindTargets do
                                        env.AddCollectionForall(vid, predFnG)
                if n.Right >= 1 then toGlobal f (arenaExtra.[f].[n.Left + n.Right - 1]) else -1




            and checkMatchNode (cur: int) (f: int) (n: Node) (env: FactEnv) (curOwner: FnContractSummary option) (isReturnPos: bool) (depth: int) : unit =
                let scrutG = toGlobal f n.Left
                let clausesG = toGlobal f n.Right
                checkExpr scrutG env curOwner false (depth + 1)
                let scrutLin = tryLinearize scrutG None 0
                if clausesG >= 0 && clausesG < sn then
                    let cf = int nf.[clausesG]
                    let cn = arenaNodes.[cf].[so.[clausesG]]
                    let priorConsts = ResizeArray<int64>(4)
                    let mutable hasCatchAll = false
                    let mutable hasGuardedArm = false
                    let armMuts = HashSet<int>()
                    for ci = 0 to cn.Right - 1 do
                        let clG = toGlobal cf (arenaExtra.[cf].[cn.Left + ci])
                        if clG >= 0 && clG < sn then
                            let clf = int nf.[clG]
                            let cln = arenaNodes.[clf].[so.[clG]]
                            let cEnv = env.Clone()
                            let guardG = if cln.Right >= 2 then toGlobal clf (arenaExtra.[clf].[cln.Left + 1]) else -1
                            if guardG >= 0 then hasGuardedArm <- true
                            // Refine `cEnv` with pattern match facts (`| 0 -> ... | k -> ...`)!
                            if cln.Right >= 1 && scrutLin.IsSome then
                                let sle = scrutLin.Value
                                for pc in priorConsts do
                                    cEnv.AddLinNeq(Lin.sub sle (Lin.constant pc))
                                let patG = toGlobal clf (arenaExtra.[clf].[cln.Left])
                                if patG >= 0 && patG < sn then
                                    let mutable pCur = patG
                                    while pCur >= 0 && pCur < sn && (nk.[pCur] = NodeKind.PatParen || nk.[pCur] = NodeKind.PatTyped) do
                                        let pf = int nf.[pCur]
                                        pCur <- toGlobal pf (arenaNodes.[pf].[so.[pCur]].Left)
                                    if pCur >= 0 && pCur < sn then
                                        if nk.[pCur] = NodeKind.PatConst then
                                            let pf = int nf.[pCur]
                                            let pn = arenaNodes.[pf].[so.[pCur]]
                                            let tk = arenaTokens.[pf].[pn.Token].Kind
                                            if tk = TokKind.Int then
                                                let mutable cv = 0L
                                                let s = (tokText pf pn.Token).TrimEnd('u','U','y','Y','s','S','l','L','n','N','I')
                                                if Int64.TryParse(s, &cv) then
                                                    cEnv.AddLinEq(Lin.sub sle (Lin.constant cv))
                                                    if guardG < 0 then priorConsts.Add(cv)
                                        elif nk.[pCur] = NodeKind.PatNamed then
                                            cEnv.AddLinEq(Lin.sub (Lin.var pCur) sle)
                                            if guardG < 0 then hasCatchAll <- true
                                        elif nk.[pCur] = NodeKind.PatWild then
                                            if guardG < 0 then hasCatchAll <- true
                            elif cln.Right >= 1 then
                                let patG = toGlobal clf (arenaExtra.[clf].[cln.Left])
                                if patG >= 0 && patG < sn && guardG < 0 && (nk.[patG] = NodeKind.PatWild || nk.[patG] = NodeKind.PatNamed) then
                                    hasCatchAll <- true
                            if guardG >= 0 then
                                checkExpr guardG cEnv curOwner false (depth + 1)
                                assumePred guardG None true cEnv 0
                            if cln.Right >= 3 then
                                let bodyG = toGlobal clf (arenaExtra.[clf].[cln.Left + 2])
                                checkExpr bodyG cEnv curOwner isReturnPos (depth + 1)
                                if not isReturnPos then collectMutatedVars bodyG armMuts 0
                    if not isReturnPos && armMuts.Count > 0 then
                        env.DropMutated(armMuts)
                    // If a constant-only or guarded-only `match` lacks an unguarded catch-all arm in return position, check uncovered remainder!
                    if not hasCatchAll && isReturnPos && (priorConsts.Count > 0 || hasGuardedArm) then
                        let remEnv = env.Clone()
                        if scrutLin.IsSome then
                            for pc in priorConsts do
                                remEnv.AddLinNeq(Lin.sub scrutLin.Value (Lin.constant pc))
                        checkReturnEnsures curOwner cur remEnv


            and checkWhileNode (cur: int) (f: int) (n: Node) (env: FactEnv) (curOwner: FnContractSummary option) (isReturnPos: bool) (depth: int) : unit =
                let condG = toGlobal f n.Left
                checkExpr condG env curOwner false (depth + 1)
                let mutable invs : ResizeArray<int> = null
                let hasInvs = loopInvariantMap.TryGetValue(cur, &invs)
                let mutable decs : ResizeArray<int> = null
                let hasDecs = loopDecreasesMap.TryGetValue(cur, &decs)
                let bodyRootG =
                    let mutable br = -1
                    if loopBodyRootMap.TryGetValue(cur, &br) then br
                    else toGlobal f n.Right
                let ownerG = match curOwner with Some s -> s.OwnerNodeG | None -> -1
                if (hasInvs && invs.Count > 0) || (hasDecs && decs.Count > 0) then
                    // Obligation 1 (Initiation): invariant holds on entry
                    if hasInvs then
                        for invClauseG in invs do
                            let ivf = int nf.[invClauseG]
                            let invPredG = toGlobal ivf (arenaNodes.[ivf].[so.[invClauseG]].Left)
                            checkDefinedness invPredG env 0
                            let outc = evalPred invPredG None env 0
                            recordOutcome ownerG invClauseG invPredG -1 PhgContractClauseKind.Invariant outc false
                    // Obligation 2 (Preservation): drop mutated vars, assume inv && cond, simulate ALL body paths, re-check inv & decreases!
                    let mutVars = HashSet<int>()
                    collectMutatedVars bodyRootG mutVars 0
                    let bodyEnv = env.Clone()
                    bodyEnv.DropMutated(mutVars)
                    if hasInvs then
                        for invClauseG in invs do
                            let ivf = int nf.[invClauseG]
                            let invPredG = toGlobal ivf (arenaNodes.[ivf].[so.[invClauseG]].Left)
                            assumePred invPredG None true bodyEnv 0
                    assumePred condG None true bodyEnv 0
                    // Snapshot entry `decreases` values before body mutates them
                    let entryMeasures = ResizeArray<int * int * LinExpr option>(if hasDecs then decs.Count else 0)
                    if hasDecs then
                        for decClauseG in decs do
                            let df = int nf.[decClauseG]
                            let mG = toGlobal df (arenaNodes.[df].[so.[decClauseG]].Left)
                            checkDefinedness mG bodyEnv 0
                            let prevEnv = activeEnv
                            activeEnv <- Some bodyEnv
                            let mLin = tryLinearize mG None 0
                            activeEnv <- prevEnv
                            // Entry measure must be >= 0!
                            let ge0Ok =
                                match mLin with
                                | Some le -> bodyEnv.CheckLeZero(Lin.scale -1L le) = Proved
                                | None -> false
                            if not ge0Ok then
                                addDiag CompilerDiagCode.DecreasesNotWellFounded decClauseG
                            entryMeasures.Add((decClauseG, mG, mLin))
                    // Collect ALL control-flow exit paths `(pathEnv, pathSubst)` of the loop body!
                    let initPaths = ResizeArray<FactEnv * Dictionary<int, LinExpr>>(2)
                    initPaths.Add((bodyEnv, Dictionary<int, LinExpr>()))
                    let exitPaths = checkLoopBodyPaths bodyRootG initPaths curOwner (depth + 1)
                    // Re-check every invariant & decreases on EVERY exit path!
                    let prevLinSub = activeLinSubst
                    let invReported = HashSet<int>()
                    let decFailed = HashSet<int>()
                    for (pEnv, pSubst) in exitPaths do
                        activeLinSubst <- Some pSubst
                        if hasInvs then
                            for invClauseG in invs do
                                if not (invReported.Contains(invClauseG)) then
                                    let ivf = int nf.[invClauseG]
                                    let invPredG = toGlobal ivf (arenaNodes.[ivf].[so.[invClauseG]].Left)
                                    let outc = evalPred invPredG None pEnv 0
                                    if outc <> Proved then
                                        invReported.Add(invClauseG) |> ignore
                                        recordOutcome ownerG invClauseG invPredG -1 PhgContractClauseKind.Invariant outc false
                        for (decClauseG, mG, entryLinOpt) in entryMeasures do
                            if not (decFailed.Contains(decClauseG)) then
                                let prevEnv = activeEnv
                                activeEnv <- Some pEnv
                                let postRawOpt = tryLinearize mG None 0
                                activeEnv <- prevEnv
                                let decreasedOk =
                                    match entryLinOpt, postRawOpt with
                                    | Some entryLe, Some postRaw ->
                                        let postLe = pEnv.Resolve(postRaw)
                                        let diff = Lin.add (Lin.sub postLe entryLe) (Lin.constant 1L)
                                        pEnv.CheckLeZero(diff) = Proved
                                    | _ -> false
                                if not decreasedOk then
                                    decFailed.Add(decClauseG) |> ignore
                                    addDiag CompilerDiagCode.DecreasesNotWellFounded decClauseG
                    for (decClauseG, mG, _) in entryMeasures do
                        if not (decFailed.Contains(decClauseG)) then
                            contracts.AddClause(ownerG, decClauseG, mG, -1, PhgContractClauseKind.Decreases, PhgContractDischarge.Proved, 0uy, -1) |> ignore
                    activeLinSubst <- prevLinSub
                    // Obligation 3 (Exit): drop mutated vars in caller `env`, inject `inv && not cond`!
                    env.DropMutated(mutVars)
                    if hasInvs then
                        for invClauseG in invs do
                            let ivf = int nf.[invClauseG]
                            let invPredG = toGlobal ivf (arenaNodes.[ivf].[so.[invClauseG]].Left)
                            assumePred invPredG None true env 0
                    assumePred condG None false env 0
                else
                    let mutVars = HashSet<int>()
                    collectMutatedVars bodyRootG mutVars 0
                    let bodyEnv = env.Clone()
                    bodyEnv.DropMutated(mutVars)
                    assumePred condG None true bodyEnv 0
                    checkExpr bodyRootG bodyEnv curOwner false (depth + 1)
                    env.DropMutated(mutVars)
                    assumePred condG None false env 0
                if isReturnPos then checkReturnEnsures curOwner cur env


            and checkForNode (cur: int) (f: int) (n: Node) (env: FactEnv) (curOwner: FnContractSummary option) (isReturnPos: bool) (depth: int) : unit =
                if n.Right >= 4 then
                    let startG = toGlobal f (arenaExtra.[f].[n.Left + 1])
                    let endG = toGlobal f (arenaExtra.[f].[n.Left + 2])
                    checkExpr startG env curOwner false (depth + 1)
                    checkExpr endG env curOwner false (depth + 1)
                    let bodyRootG =
                        let mutable br = -1
                        if loopBodyRootMap.TryGetValue(cur, &br) then br
                        else toGlobal f (arenaExtra.[f].[n.Left + 3])
                    let mutVars = HashSet<int>()
                    collectMutatedVars bodyRootG mutVars 0
                    let bodyEnv = env.Clone()
                    bodyEnv.DropMutated(mutVars)
                    // `for i = start to end` establishes `start <= i && i <= end` inside body!
                    match tryLinearize startG None 0 with
                    | Some sle -> bodyEnv.AddLinLe(Lin.sub sle (Lin.var cur))
                    | None -> ()
                    match tryLinearize endG None 0 with
                    | Some ele -> bodyEnv.AddLinLe(Lin.sub (Lin.var cur) ele)
                    | None -> ()
                    let mutable invs : ResizeArray<int> = null
                    if loopInvariantMap.TryGetValue(cur, &invs) && invs.Count > 0 then
                        let ownerG = match curOwner with Some s -> s.OwnerNodeG | None -> -1
                        let initEnv = env.Clone()
                        match tryLinearize startG None 0 with
                        | Some sle -> initEnv.AddSymEq(cur, sle)
                        | None -> ()
                        // Obligation 1 (Initiation)
                        for invClauseG in invs do
                            let ivf = int nf.[invClauseG]
                            let invPredG = toGlobal ivf (arenaNodes.[ivf].[so.[invClauseG]].Left)
                            checkDefinedness invPredG initEnv 0
                            let outc = evalPred invPredG None initEnv 0
                            recordOutcome ownerG invClauseG invPredG -1 PhgContractClauseKind.Invariant outc false
                            assumePred invPredG None true bodyEnv 0
                        // Obligation 2 (Preservation) across ALL body exit paths (with `i_post = i + 1`)!
                        let initPaths = ResizeArray<FactEnv * Dictionary<int, LinExpr>>(2)
                        let baseSubst = Dictionary<int, LinExpr>()
                        baseSubst.[cur] <- Lin.add (Lin.var cur) (Lin.constant 1L)
                        initPaths.Add((bodyEnv, baseSubst))
                        let exitPaths = checkLoopBodyPaths bodyRootG initPaths curOwner (depth + 1)
                        let prevLinSub = activeLinSubst
                        let invReported = HashSet<int>()
                        for (pEnv, pSubst) in exitPaths do
                            activeLinSubst <- Some pSubst
                            for invClauseG in invs do
                                if not (invReported.Contains(invClauseG)) then
                                    let ivf = int nf.[invClauseG]
                                    let invPredG = toGlobal ivf (arenaNodes.[ivf].[so.[invClauseG]].Left)
                                    let outc = evalPred invPredG None pEnv 0
                                    if outc <> Proved then
                                        invReported.Add(invClauseG) |> ignore
                                        recordOutcome ownerG invClauseG invPredG -1 PhgContractClauseKind.Invariant outc false
                        activeLinSubst <- prevLinSub
                        // Obligation 3 (Exit)
                        env.DropMutated(mutVars)
                        for invClauseG in invs do
                            let ivf = int nf.[invClauseG]
                            let invPredG = toGlobal ivf (arenaNodes.[ivf].[so.[invClauseG]].Left)
                            assumePred invPredG None true env 0
                    else
                        checkExpr bodyRootG bodyEnv curOwner false (depth + 1)
                        env.DropMutated(mutVars)
                if isReturnPos then checkReturnEnsures curOwner cur env


            and checkForEachNode (cur: int) (f: int) (n: Node) (env: FactEnv) (curOwner: FnContractSummary option) (isReturnPos: bool) (depth: int) : unit =
                if n.Right >= 3 then
                    let patG = toGlobal f (arenaExtra.[f].[n.Left])
                    let srcG = toGlobal f (arenaExtra.[f].[n.Left + 1])
                    checkExpr srcG env curOwner false (depth + 1)
                    let bodyRootG =
                        let mutable br = -1
                        if loopBodyRootMap.TryGetValue(cur, &br) then br
                        else toGlobal f (arenaExtra.[f].[n.Left + 2])
                    let mutVars = HashSet<int>()
                    collectMutatedVars bodyRootG mutVars 0
                    let bodyEnv = env.Clone()
                    bodyEnv.DropMutated(mutVars)
                    // Inject quantified `CollectionForall` facts from `srcG` onto loop element pattern `patG`!
                    let struct (elemVid, _) = getPatParamVar patG
                    if elemVid >= 0 then
                        let srcVar = getCanonicalVarId (unwrapParen srcG) None
                        let mutable lst : ResizeArray<int> = null
                        if env.CollForall.TryGetValue(srcVar, &lst) then
                            for pFnG in lst do
                                let pu = unwrapParen pFnG
                                if pu >= 0 && pu < sn && nk.[pu] = NodeKind.ExprLambda then
                                    let pf = int nf.[pu]
                                    let pn = arenaNodes.[pf].[so.[pu]]
                                    if pn.Right >= 2 then
                                        let struct (pVid, _) = getPatParamVar (toGlobal pf (arenaExtra.[pf].[pn.Left]))
                                        let pBody = toGlobal pf (arenaExtra.[pf].[pn.Left + pn.Right - 1])
                                        if pVid >= 0 then
                                            let m = Dictionary<int, int>(1)
                                            m.[pVid] <- elemVid
                                            assumePred pBody (Some m) true bodyEnv 0
                    let mutable invs : ResizeArray<int> = null
                    if loopInvariantMap.TryGetValue(cur, &invs) && invs.Count > 0 then
                        let ownerG = match curOwner with Some s -> s.OwnerNodeG | None -> -1
                        for invClauseG in invs do
                            let ivf = int nf.[invClauseG]
                            let invPredG = toGlobal ivf (arenaNodes.[ivf].[so.[invClauseG]].Left)
                            checkDefinedness invPredG env 0
                            let outc = evalPred invPredG None env 0
                            recordOutcome ownerG invClauseG invPredG -1 PhgContractClauseKind.Invariant outc false
                            assumePred invPredG None true bodyEnv 0
                        let initPaths = ResizeArray<FactEnv * Dictionary<int, LinExpr>>(2)
                        initPaths.Add((bodyEnv, Dictionary<int, LinExpr>()))
                        let exitPaths = checkLoopBodyPaths bodyRootG initPaths curOwner (depth + 1)
                        let prevLinSub = activeLinSubst
                        let invReported = HashSet<int>()
                        for (pEnv, pSubst) in exitPaths do
                            activeLinSubst <- Some pSubst
                            for invClauseG in invs do
                                if not (invReported.Contains(invClauseG)) then
                                    let ivf = int nf.[invClauseG]
                                    let invPredG = toGlobal ivf (arenaNodes.[ivf].[so.[invClauseG]].Left)
                                    let outc = evalPred invPredG None pEnv 0
                                    if outc <> Proved then
                                        invReported.Add(invClauseG) |> ignore
                                        recordOutcome ownerG invClauseG invPredG -1 PhgContractClauseKind.Invariant outc false
                        activeLinSubst <- prevLinSub
                        env.DropMutated(mutVars)
                        for invClauseG in invs do
                            let ivf = int nf.[invClauseG]
                            let invPredG = toGlobal ivf (arenaNodes.[ivf].[so.[invClauseG]].Left)
                            assumePred invPredG None true env 0
                    else
                        checkExpr bodyRootG bodyEnv curOwner false (depth + 1)
                        env.DropMutated(mutVars)
                if isReturnPos then checkReturnEnsures curOwner cur env


            and checkCallSite (callG: int) (fnG: int) (args: int[]) (env: FactEnv) (curOwner: FnContractSummary option) =
                // 1. Invalidate `CollectionForall` on `Array.set arr i v` / `View.set v i x`!
                if isArrayOrViewSetFn fnG && args.Length >= 1 then
                    env.CollForall.Remove(getCanonicalVarId (unwrapParen args.[0]) None) |> ignore

                let rawCalleeG = if fnG >= 0 && fnG < sn then refT.[fnG] else -1
                let struct (calleeG, fullArgs) =
                    let mutable pc : int * int[] = Unchecked.defaultof<int * int[]>
                    if rawCalleeG >= 0 && localPartialContracts.TryGetValue(rawCalleeG, &pc) then
                        let (origCallee, prevArgs) = pc
                        let combined = Array.zeroCreate<int> (prevArgs.Length + args.Length)
                        Array.Copy(prevArgs, 0, combined, 0, prevArgs.Length)
                        Array.Copy(args, 0, combined, prevArgs.Length, args.Length)
                        struct (origCallee, combined)
                    else struct (rawCalleeG, args)

                tryDischargeExternRangeSite callG calleeG fullArgs env

                let ownerG = match curOwner with Some s -> s.OwnerNodeG | None -> -1
                let mutable calleeSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                let hasCalleeSum = calleeG >= 0 && fnContracts.TryGetValue(calleeG, &calleeSum)
                if hasCalleeSum && fullArgs.Length >= calleeSum.Params.Length && calleeSum.Params.Length > 0 then
                    let sub = Dictionary<int, int>(calleeSum.Params.Length + 1)
                    for i = 0 to calleeSum.Params.Length - 1 do
                        if calleeSum.Params.[i] >= 0 then sub.[calleeSum.Params.[i]] <- fullArgs.[i]
                    for reqClauseG in calleeSum.Requires do
                        let rf = int nf.[reqClauseG]
                        let reqPredG = toGlobal rf (arenaNodes.[rf].[so.[reqClauseG]].Left)
                        let outc = evalPred reqPredG (Some sub) env 0
                        recordOutcomeEx ownerG callG reqPredG -1 PhgContractClauseKind.Require outc false calleeG
                    // Direct OR mutual/indirect recursive `decreases` check (`CCS8486`/`CCS8487`)!
                    match curOwner with
                    | Some own when own.Decreases.Length > 0 && (own.OwnerNodeG = calleeG || lemmaCanReach calleeG own.OwnerNodeG) ->
                        if calleeSum.Decreases.Length = 0 then
                            addDiag CompilerDiagCode.LemmaMissingDecreases callG
                        else
                            let ownDecG = own.Decreases.[0]
                            let tgtDecG = calleeSum.Decreases.[0]
                            let odf = int nf.[ownDecG]
                            let tdf = int nf.[tgtDecG]
                            let ownMG = toGlobal odf (arenaNodes.[odf].[so.[ownDecG]].Left)
                            let tgtMG = toGlobal tdf (arenaNodes.[tdf].[so.[tgtDecG]].Left)
                            let prevEnv = activeEnv
                            activeEnv <- Some env
                            let mPair = tryLinearize ownMG None 0, tryLinearize tgtMG (Some sub) 0
                            activeEnv <- prevEnv
                            let okDec =
                                match mPair with
                                | Some entryLe, Some recLe ->
                                    let ge0 = env.CheckLeZero(Lin.scale -1L entryLe) = Proved
                                    let ltEntry = env.CheckLeZero(Lin.add (Lin.sub recLe entryLe) (Lin.constant 1L)) = Proved
                                    ge0 && ltEntry
                                | _ -> false
                            if not okDec then
                                addDiag CompilerDiagCode.DecreasesNotWellFounded callG
                            else
                                contracts.AddClause(own.OwnerNodeG, ownDecG, ownMG, -1, PhgContractClauseKind.Decreases, PhgContractDischarge.Proved, 0uy, callG) |> ignore
                    | _ -> ()
                    // Snapshot pre-call `Contract.old` values BEFORE write-invalidation drops mutated variables!
                    let callOldOff =
                        if calleeSum.Ensures.Length > 0 then snapshotCallOld calleeSum.Ensures sub env
                        else 0
                    if callOldOff > 0 then lastCallOldOffset.[callG] <- callOldOff
                    // Write-invalidation frame: an impure/extern call MAY mutate module-level/captured mutable variables or mutable record fields!
                    if impureBindings.Contains(calleeG) || externValNodes.Contains(calleeG) then
                        if mutableBindings.Count > 0 then env.DropMutated(mutableBindings)
                        for aG in fullArgs do
                            invalidateFieldVarsOf (getCanonicalVarId (unwrapParen aG) None) env
                    // Inject callee `ensure` postconditions for synthetic call-result var `-(callG + 8000000)`!
                    if calleeSum.Ensures.Length > 0 then
                        let prevOldOff = activeOldOffset
                        if callOldOff > 0 then activeOldOffset <- callOldOff
                        let callResVar = -(callG + 8000000)
                        for (_, rPatG, ensPredG) in calleeSum.Ensures do
                            let eSub = Dictionary<int, int>(sub)
                            if rPatG >= 0 then
                                let struct (rVid, _) = getPatParamVar rPatG
                                if rVid >= 0 then eSub.[rVid] <- callResVar
                            assumePred ensPredG (Some eSub) true env 0
                        activeOldOffset <- prevOldOff
                elif hasCalleeSum && fullArgs.Length > 0 && fullArgs.Length < calleeSum.Params.Length && calleeSum.Requires.Length > 0 then
                    // Partial application of a contracted function: check all `require`s against supplied args!
                    // Always reject Refuted immediately (`CCS8482`); if NOT bound to a local `let` tracked by `localPartialContracts`, also reject Unsettled (`CCS8483`)!
                    let isTrackedLocalLet =
                        let p = par.[callG]
                        p >= 0 && p < sn && nk.[p] = NodeKind.Binding &&
                        par.[p] >= 0 && par.[p] < sn && nk.[par.[p]] = NodeKind.ExprLetOrUse
                    let sub = Dictionary<int, int>(fullArgs.Length)
                    for i = 0 to fullArgs.Length - 1 do
                        if calleeSum.Params.[i] >= 0 then sub.[calleeSum.Params.[i]] <- fullArgs.[i]
                    for reqClauseG in calleeSum.Requires do
                        let rf = int nf.[reqClauseG]
                        let reqPredG = toGlobal rf (arenaNodes.[rf].[so.[reqClauseG]].Left)
                        let outc = evalPred reqPredG (Some sub) env 0
                        if outc = Refuted || (outc = Unsettled && not isTrackedLocalLet) then
                            recordOutcome ownerG callG reqPredG -1 PhgContractClauseKind.Require outc false
                else
                    // Plain impure/extern/indirect call without contracts -> havoc mutable variables & mutable record fields!
                    if (calleeG >= 0 && (impureBindings.Contains(calleeG) || externValNodes.Contains(calleeG))) ||
                       (calleeG < 0 && fnG >= 0 && fnG < sn && PhgIntrinsicTag.moduleOf intr.[fnG] = 0uy) then
                        if mutableBindings.Count > 0 then env.DropMutated(mutableBindings)
                        for aG in fullArgs do
                            invalidateFieldVarsOf (getCanonicalVarId (unwrapParen aG) None) env

            and checkCollectionMapCall (callG: int) (mapFnG: int) (srcCollG: int) (env: FactEnv) (curOwner: FnContractSummary option) =
                let ownerG = match curOwner with Some s -> s.OwnerNodeG | None -> -1
                let fnU = unwrapParen mapFnG
                let calleeG = if fnU >= 0 && fnU < sn then refT.[fnU] else -1
                let mutable cSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                if calleeG >= 0 && fnContracts.TryGetValue(calleeG, &cSum) && cSum.Requires.Length > 0 && cSum.Params.Length = 1 then
                    // Gather collection forall predicates on `srcCollG` (either direct var or inline `List.filter p xs`!)
                    let srcPreds = ResizeArray<int>(2)
                    let struct (innerTag, innerPred, _) = tryMatchCollectionFilterOrMap srcCollG
                    if innerTag = 1uy && innerPred >= 0 then srcPreds.Add(innerPred)
                    let srcVar = getCanonicalVarId (unwrapParen srcCollG) None
                    let mutable lst : ResizeArray<int> = null
                    if env.CollForall.TryGetValue(srcVar, &lst) then
                        for p in lst do srcPreds.Add(p)
                    // Build element fact environment from `srcPreds` instantiated at `cSum.Params.[0]`
                    let elemEnv = env.Clone()
                    let elemParam = cSum.Params.[0]
                    for pFnG in srcPreds do
                        let pu = unwrapParen pFnG
                        if pu >= 0 && pu < sn then
                            if nk.[pu] = NodeKind.ExprLambda then
                                let pf = int nf.[pu]
                                let pn = arenaNodes.[pf].[so.[pu]]
                                if pn.Right >= 2 then
                                    let struct (pVid, _) = getPatParamVar (toGlobal pf (arenaExtra.[pf].[pn.Left]))
                                    let pBody = toGlobal pf (arenaExtra.[pf].[pn.Left + pn.Right - 1])
                                    if pVid >= 0 && elemParam >= 0 then
                                        let m = Dictionary<int, int>(1)
                                        m.[pVid] <- elemParam
                                        assumePred pBody (Some m) true elemEnv 0
                            elif refT.[pu] >= 0 && nk.[refT.[pu]] = NodeKind.Binding then
                                let bg = refT.[pu]
                                let bf = int nf.[bg]
                                let bn = arenaNodes.[bf].[so.[bg]]
                                let struct (bpIds, _) = extractBindingParams bg
                                if bpIds.Length = 1 && bpIds.[0] >= 0 && elemParam >= 0 && bn.Right >= 2 then
                                    let m = Dictionary<int, int>(1)
                                    m.[bpIds.[0]] <- elemParam
                                    assumePred (toGlobal bf (arenaExtra.[bf].[bn.Left + 1])) (Some m) true elemEnv 0
                    for reqClauseG in cSum.Requires do
                        let rf = int nf.[reqClauseG]
                        let reqPredG = toGlobal rf (arenaNodes.[rf].[so.[reqClauseG]].Left)
                        let outc = evalPred reqPredG None elemEnv 0
                        recordOutcome ownerG callG reqPredG -1 PhgContractClauseKind.Require outc false

            /// Multi-path Floyd-Hoare weakest-precondition loop body walker (tracks `if`/`check`/`let`/assignments across all exit paths!).
            and checkLoopBodyPaths (g: int) (paths: ResizeArray<FactEnv * Dictionary<int, LinExpr>>) (curOwner: FnContractSummary option) (depth: int) : ResizeArray<FactEnv * Dictionary<int, LinExpr>> =
                if g < 0 || g >= sn || depth > 32 || paths.Count = 0 then paths
                else
                    let cur = unwrapParen g
                    let f = int nf.[cur]
                    let a = &arenas.[f]
                    let n = a.Nodes.[so.[cur]]
                    let cloneSubst (s: Dictionary<int, LinExpr>) =
                        let c = Dictionary<int, LinExpr>(s.Count + 1)
                        for kv in s do c.[kv.Key] <- kv.Value
                        c
                    let checkExprUnderSubst (exprG: int) (pEnv: FactEnv) (pSubst: Dictionary<int, LinExpr>) =
                        let prevLinSub = activeLinSubst
                        activeLinSubst <- Some pSubst
                        checkExpr exprG pEnv curOwner false (depth + 1)
                        activeLinSubst <- prevLinSub
                    let freshHavocLin () =
                        nextHavocVar <- nextHavocVar - 1
                        Lin.var nextHavocVar
                    match nk.[cur] with
                    | NodeKind.ExprSeq ->
                        let lG = toGlobal f n.Left
                        let rG = toGlobal f n.Right
                        if lG >= 0 && lG < sn && nk.[lG] = NodeKind.ExprCheck then
                            let lf = int nf.[lG]
                            let ln = arenaNodes.[lf].[so.[lG]]
                            let predG = toGlobal lf ln.Left
                            let elseG = toGlobal lf ln.Right
                            let ownerG = match curOwner with Some s -> s.OwnerNodeG | None -> -1
                            let outPaths = ResizeArray<FactEnv * Dictionary<int, LinExpr>>(paths.Count * 2)
                            for (pEnv, pSubst) in paths do
                                let prevLinSub = activeLinSubst
                                activeLinSubst <- Some pSubst
                                checkDefinedness predG pEnv 0
                                let outcome = evalPred predG None pEnv 0
                                activeLinSubst <- prevLinSub
                                recordOutcome ownerG lG predG elseG PhgContractClauseKind.Check outcome true
                                if elseG >= 0 then
                                    // `else` branch skips `rG` and exits the loop body directly!
                                    let eEnv = pEnv.Clone()
                                    activeLinSubst <- Some pSubst
                                    assumePred predG None false eEnv 0
                                    activeLinSubst <- prevLinSub
                                    let eIn = ResizeArray<FactEnv * Dictionary<int, LinExpr>>(1)
                                    eIn.Add((eEnv, cloneSubst pSubst))
                                    for r in checkLoopBodyPaths elseG eIn curOwner (depth + 1) do outPaths.Add(r)
                                    // `then` branch assumes `predG` and continues into `rG`
                                    let tEnv = pEnv.Clone()
                                    if outcome <> Refuted then
                                        activeLinSubst <- Some pSubst
                                        assumePred predG None true tEnv 0
                                        activeLinSubst <- prevLinSub
                                    let tIn = ResizeArray<FactEnv * Dictionary<int, LinExpr>>(1)
                                    tIn.Add((tEnv, cloneSubst pSubst))
                                    for r in checkLoopBodyPaths rG tIn curOwner (depth + 1) do outPaths.Add(r)
                                else
                                    if outcome <> Refuted then
                                        activeLinSubst <- Some pSubst
                                        assumePred predG None true pEnv 0
                                        activeLinSubst <- prevLinSub
                                    let tIn = ResizeArray<FactEnv * Dictionary<int, LinExpr>>(1)
                                    tIn.Add((pEnv, pSubst))
                                    for r in checkLoopBodyPaths rG tIn curOwner (depth + 1) do outPaths.Add(r)
                            outPaths
                        else
                            let mid = checkLoopBodyPaths lG paths curOwner (depth + 1)
                            checkLoopBodyPaths rG mid curOwner (depth + 1)
                    | NodeKind.ExprLongIdentSet | NodeKind.ExprSet ->
                        let lhsG = toGlobal f n.Left
                        let rhsG = toGlobal f n.Right
                        for (pEnv, pSubst) in paths do
                            checkExprUnderSubst rhsG pEnv pSubst
                            if lhsG >= 0 && lhsG < sn then
                                let v = getCanonicalVarId lhsG None
                                let prevLinSub = activeLinSubst
                                let prevEnv = activeEnv
                                activeLinSubst <- Some pSubst
                                activeEnv <- Some pEnv
                                let rhsLin = tryLinearize rhsG None 0
                                activeLinSubst <- prevLinSub
                                activeEnv <- prevEnv
                                match rhsLin with
                                | Some newVal -> pSubst.[v] <- newVal
                                | None -> pSubst.[v] <- freshHavocLin ()
                        paths
                    | NodeKind.ExprIf when n.Right >= 2 ->
                        let cG = toGlobal f (a.Extra.[n.Left])
                        let tG = toGlobal f (a.Extra.[n.Left + 1])
                        let eG = if n.Right >= 3 then toGlobal f (a.Extra.[n.Left + 2]) else -1
                        let outPaths = ResizeArray<FactEnv * Dictionary<int, LinExpr>>(paths.Count * 2)
                        for (pEnv, pSubst) in paths do
                            checkExprUnderSubst cG pEnv pSubst
                            let tEnv = pEnv.Clone()
                            let prevLinSub = activeLinSubst
                            activeLinSubst <- Some pSubst
                            assumePred cG None true tEnv 0
                            activeLinSubst <- prevLinSub
                            let tIn = ResizeArray<FactEnv * Dictionary<int, LinExpr>>(1)
                            tIn.Add((tEnv, cloneSubst pSubst))
                            for r in checkLoopBodyPaths tG tIn curOwner (depth + 1) do outPaths.Add(r)
                            let fEnv = pEnv.Clone()
                            activeLinSubst <- Some pSubst
                            assumePred cG None false fEnv 0
                            activeLinSubst <- prevLinSub
                            if eG >= 0 then
                                let eIn = ResizeArray<FactEnv * Dictionary<int, LinExpr>>(1)
                                eIn.Add((fEnv, cloneSubst pSubst))
                                for r in checkLoopBodyPaths eG eIn curOwner (depth + 1) do outPaths.Add(r)
                            else
                                outPaths.Add((fEnv, cloneSubst pSubst))
                        outPaths
                    | NodeKind.ExprLetOrUse when n.Right >= 1 ->
                        let bindCount = n.Right - 1
                        for (pEnv, pSubst) in paths do
                            for bi = 0 to bindCount - 1 do
                                let bG = toGlobal f (a.Extra.[n.Left + bi])
                                if bG >= 0 && bG < sn && nk.[bG] = NodeKind.Binding then
                                    let bf = int nf.[bG]
                                    let bn = arenaNodes.[bf].[so.[bG]]
                                    if bn.Right >= 2 then
                                        let headPatG = toGlobal bf (arenaExtra.[bf].[bn.Left])
                                        let rhsG = toGlobal bf (arenaExtra.[bf].[bn.Left + 1])
                                        checkExprUnderSubst rhsG pEnv pSubst
                                        let struct (lhsVid, _) = getPatParamVar headPatG
                                        let prevLinSub = activeLinSubst
                                        let prevEnv = activeEnv
                                        activeLinSubst <- Some pSubst
                                        activeEnv <- Some pEnv
                                        let rhsLin = tryLinearize rhsG None 0
                                        activeLinSubst <- prevLinSub
                                        activeEnv <- prevEnv
                                        match rhsLin with
                                        | Some le ->
                                            pSubst.[bG] <- le
                                            if lhsVid >= 0 then pSubst.[lhsVid] <- le
                                        | None -> ()
                        checkLoopBodyPaths (toGlobal f (a.Extra.[n.Left + n.Right - 1])) paths curOwner (depth + 1)
                    | _ ->
                        // Any unhandled compound statement that mutates variables conservatively havocs those variables!
                        let subMuts = HashSet<int>()
                        collectMutatedVars cur subMuts 0
                        for (pEnv, pSubst) in paths do
                            checkExprUnderSubst cur pEnv pSubst
                            for mv in subMuts do
                                pSubst.[mv] <- freshHavocLin ()
                        paths

            and verifyFunctionSummary (sum: FnContractSummary) (outerEnvOpt: FactEnv option) (vDepth: int) =
                if vDepth > 32 then ()
                elif sum.IsExternVal then
                    // Check definedness of extern `val` `require` & `ensure` clauses
                    let env = FactEnv()
                    for reqClauseG in sum.Requires do
                        let rf = int nf.[reqClauseG]
                        let reqPredG = toGlobal rf (arenaNodes.[rf].[so.[reqClauseG]].Left)
                        checkDefinedness reqPredG env 0
                        assumePred reqPredG None true env 0
                    for (_, _, ensPredG) in sum.Ensures do
                        checkDefinedness ensPredG env 0
                elif sum.DeclKind = NodeKind.RequireDecl then
                    // Named `require` predicate: check left-to-right definedness of its body!
                    if sum.BodyRootG >= 0 then
                        let env = FactEnv()
                        checkDefinedness sum.BodyRootG env 0
                else
                    let env = match outerEnvOpt with Some oe -> oe.Clone() | None -> FactEnv()
                    // Seed parameter range facts from NumericInference!
                    for pId in sum.Params do
                        if pId >= 0 && pId < sn && Bitset.test rev.RangeValid pId then
                            env.AddVarLo(pId, rev.RangeMin.[pId])
                            env.AddVarHi(pId, rev.RangeMax.[pId])
                    // Record pre-state `Contract.old v = v` on entry for every parameter AND any variable referenced inside `Contract.old` in `sum.Ensures`!
                    for pId in sum.Params do
                        if pId >= 0 then
                            env.AddSymEq(-(abs pId + 2000000), Lin.var pId)
                    let rec seedOldSnapshots (ng: int) (d: int) =
                        if ng < 0 || ng >= sn || d > 16 then ()
                        else
                            let u = unwrapParen ng
                            let uf = int nf.[u]
                            let ua = &arenas.[uf]
                            let un = ua.Nodes.[so.[u]]
                            if isContractOldCall u then
                                match tryLinearize (toGlobal uf un.Right) None 0 with
                                | Some le ->
                                    for (v, _) in le.Terms do
                                        let oldV = -(abs v + 2000000)
                                        // Snapshot mutable var `v` as `v = oldV` on entry so later `v <- v + 1` yields `oldV + 1`!
                                        if not (env.SymEq.ContainsKey(oldV)) then
                                            env.AddSymEq(v, Lin.var oldV)
                                | None -> ()
                            else
                                match childLayoutTable.[int nk.[u]] with
                                | 1uy -> seedOldSnapshots (toGlobal uf un.Left) (d + 1)
                                | 2uy -> seedOldSnapshots (toGlobal uf un.Right) (d + 1)
                                | 3uy ->
                                    seedOldSnapshots (toGlobal uf un.Left) (d + 1)
                                    seedOldSnapshots (toGlobal uf un.Right) (d + 1)
                                | 4uy ->
                                    for j = 0 to un.Right - 1 do
                                        seedOldSnapshots (toGlobal uf (ua.Extra.[un.Left + j])) (d + 1)
                                | _ -> ()
                    for (_, _, ensPredG) in sum.Ensures do
                        seedOldSnapshots ensPredG 0
                    // Assume every leading `require` clause (checking left-to-right definedness!)
                    for reqClauseG in sum.Requires do
                        let rf = int nf.[reqClauseG]
                        let reqPredG = toGlobal rf (arenaNodes.[rf].[so.[reqClauseG]].Left)
                        checkDefinedness reqPredG env 0
                        assumePred reqPredG None true env 0
                        contracts.AddClause(sum.OwnerNodeG, reqClauseG, reqPredG, -1, PhgContractClauseKind.Require, PhgContractDischarge.Proved, 0uy, -1) |> ignore
                    // Check definedness of `ensure` clauses under `require` facts
                    for (_, _, ensPredG) in sum.Ensures do
                        checkDefinedness ensPredG env 0
                    // Check definedness of `decreases` measures
                    for decClauseG in sum.Decreases do
                        let df = int nf.[decClauseG]
                        let mG = toGlobal df (arenaNodes.[df].[so.[decClauseG]].Left)
                        checkDefinedness mG env 0
                    // Verify body (checking all `check`, `prove`, calls, loops, and `ensure` on return leaves!)
                    if sum.BodyRootG >= 0 then
                        if sum.DeclKind = NodeKind.ProveDecl then
                            checkDefinedness sum.BodyRootG env 0
                        checkExpr sum.BodyRootG env (Some sum) true vDepth
                    elif sum.Ensures.Length > 0 then
                        // Bodyless `prove` lemma (e.g., `prove bad x = ensure false`): MUST still prove `ensure` directly from `env`!
                        for (clauseG, rPatG, predG) in sum.Ensures do
                            if rPatG >= 0 then
                                addDiag CompilerDiagCode.ContractInvalidPlacement clauseG
                            else
                                let outc = evalPred predG None env 0
                                recordOutcome sum.OwnerNodeG clauseG predG -1 PhgContractClauseKind.Ensure outc false

            // Verify every top-level Binding, ValDecl, RequireDecl, ProveDecl, and DoDecl (AVX2 SimdScan + per-file fast skip!)
            let visitedBindings = HashSet<int>()
            let topDeclCnt = SimdScan.collectKind4 nk sn NodeKind.LetDecl NodeKind.RequireDecl NodeKind.ProveDecl NodeKind.ValDecl simdIdx
            for tdi = 0 to topDeclCnt - 1 do
                let g = simdIdx.[tdi]
                let k = nk.[g]
                if fnContracts.Count = 0 && not (hasContractInDecl.Contains(g)) then ()
                elif k = NodeKind.LetDecl || k = NodeKind.RequireDecl || k = NodeKind.ProveDecl then
                    let f = int nf.[g]
                    let n = arenaNodes.[f].[so.[g]]
                    for j = 0 to n.Right - 1 do
                        let bG = toGlobal f (arenaExtra.[f].[n.Left + j])
                        if bG >= 0 && bG < sn && visitedBindings.Add(bG) then
                            let mutable sum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                            if fnContracts.TryGetValue(bG, &sum) then
                                verifyFunctionSummary sum None 0
                            else
                                // Plain top-level binding without contracts of its own — STILL check its body for calls to contracted functions, `check`, `prove`, loops!
                                let bf = int nf.[bG]
                                let bn = arenaNodes.[bf].[so.[bG]]
                                if bn.Right >= 2 then
                                    let rhsG = toGlobal bf (arenaExtra.[bf].[bn.Left + 1])
                                    let env = FactEnv()
                                    let struct (pIds, _) = extractBindingParams bG
                                    for pId in pIds do
                                        if pId >= 0 && pId < sn && Bitset.test rev.RangeValid pId then
                                            env.AddVarLo(pId, rev.RangeMin.[pId])
                                            env.AddVarHi(pId, rev.RangeMax.[pId])
                                    checkExpr rhsG env None false 0
                elif k = NodeKind.ValDecl then
                    let mutable sum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                    if fnContracts.TryGetValue(g, &sum) then
                        verifyFunctionSummary sum None 0
            let doDeclCnt = SimdScan.collectKind nk sn NodeKind.DoDecl simdIdx
            for ddi = 0 to doDeclCnt - 1 do
                let g = simdIdx.[ddi]
                if fnContracts.Count > 0 || hasContractInDecl.Contains(g) then
                    let f = int nf.[g]
                    let exprG = toGlobal f (arenaNodes.[f].[so.[g]].Left)
                    let env = FactEnv()
                    checkExpr exprG env None false 0

            // ----------------------------------------------------------------
            // Pass 4 (Phase 2): Inline `signature ... end` Behavioral Subtyping (`CCS8460`)
            //   Contravariant `require`: sig.require => impl.require
            //   Covariant `ensure`:      sig.require /\ impl.ensure => sig.ensure
            // ----------------------------------------------------------------
            let sigCnt = SimdScan.collectKind nk sn NodeKind.SignatureDecl simdIdx
            for sgi = 0 to sigCnt - 1 do
                let g = simdIdx.[sgi]
                if true then
                    let f = int nf.[g]
                    let a = &arenas.[f]
                    let snNode = a.Nodes.[so.[g]]
                    let ownerMod = par.[g]
                    if ownerMod >= 0 && ownerMod < sn then
                        let mf = int nf.[ownerMod]
                        let ma = &arenas.[mf]
                        let mn = ma.Nodes.[so.[ownerMod]]
                        // Collect implementation `LetDecl` bindings by name (preferring the constrained next-sibling `NestedModule`, else sibling decls of `ownerMod`)
                        let implByName = Dictionary<string, int>(8)
                        let collectLetDeclsFrom (containerG: int) =
                            let cf = int nf.[containerG]
                            let ca = &arenas.[cf]
                            let cn = ca.Nodes.[so.[containerG]]
                            for ci = 0 to cn.Right - 1 do
                                let dG = toGlobal cf (ca.Extra.[cn.Left + ci])
                                if dG >= 0 && dG < sn && nk.[dG] = NodeKind.LetDecl then
                                    let df = int nf.[dG]
                                    let dn = arenaNodes.[df].[so.[dG]]
                                    for bi = 0 to dn.Right - 1 do
                                        let bG = toGlobal df (arenaExtra.[df].[dn.Left + bi])
                                        let nm = getBindingName bG
                                        if nm.Length > 0 then implByName.[nm] <- bG
                        let mutable nextModG = -1
                        for j = 0 to mn.Right - 2 do
                            if toGlobal mf (ma.Extra.[mn.Left + j]) = g then
                                let cand = toGlobal mf (ma.Extra.[mn.Left + j + 1])
                                if cand >= 0 && cand < sn && nk.[cand] = NodeKind.NestedModule then
                                    nextModG <- cand
                        if nextModG >= 0 then collectLetDeclsFrom nextModG
                        else collectLetDeclsFrom ownerMod
                        // Compare each `ValDecl` inside `SignatureDecl` that carries contracts!
                        for j = 1 to snNode.Right - 1 do
                            let itemG = toGlobal f (a.Extra.[snNode.Left + j])
                            let mutable sigSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                            if itemG >= 0 && itemG < sn && nk.[itemG] = NodeKind.ValDecl && fnContracts.TryGetValue(itemG, &sigSum) then
                                let nm = getBindingName itemG
                                let mutable implBG = -1
                                if implByName.TryGetValue(nm, &implBG) then
                                    let mutable implSum : FnContractSummary = Unchecked.defaultof<FnContractSummary>
                                    let hasImplContract = fnContracts.TryGetValue(implBG, &implSum)
                                    // Map impl params -> sig params by position, AND resolve signature-internal param names (since SignatureDecl isn't type-resolved by PhgBuilder!)
                                    let paramMap = Dictionary<int, int>(sigSum.Params.Length)
                                    let sigNameMap = Dictionary<string, int>(sigSum.Params.Length + 1)
                                    for pi = 0 to sigSum.Params.Length - 1 do
                                        if sigSum.Params.[pi] >= 0 && sigSum.ParamNames.[pi].Length > 0 then
                                            sigNameMap.[sigSum.ParamNames.[pi]] <- sigSum.Params.[pi]
                                    if hasImplContract then
                                        for pi = 0 to min sigSum.Params.Length implSum.Params.Length - 1 do
                                            if implSum.Params.[pi] >= 0 && sigSum.Params.[pi] >= 0 then
                                                paramMap.[implSum.Params.[pi]] <- sigSum.Params.[pi]
                                    activeNameSubst <- Some sigNameMap
                                    // 1. Contravariant `require`: `sig.require => impl.require`
                                    if hasImplContract && implSum.Requires.Length > 0 then
                                        let sigEnv = FactEnv()
                                        for sReqG in sigSum.Requires do
                                            let sf = int nf.[sReqG]
                                            assumePred (toGlobal sf (arenaNodes.[sf].[so.[sReqG]].Left)) None true sigEnv 0
                                        for iReqG in implSum.Requires do
                                            let irf = int nf.[iReqG]
                                            let predG = toGlobal irf (arenaNodes.[irf].[so.[iReqG]].Left)
                                            if evalPred predG (Some paramMap) sigEnv 0 <> Proved then
                                                addDiag CompilerDiagCode.SignatureConformanceError implBG
                                    // 2. Covariant `ensure`: `sig.require /\ impl.ensure => sig.ensure`
                                    if sigSum.Ensures.Length > 0 then
                                        let ensEnv = FactEnv()
                                        for sReqG in sigSum.Requires do
                                            let sf = int nf.[sReqG]
                                            assumePred (toGlobal sf (arenaNodes.[sf].[so.[sReqG]].Left)) None true ensEnv 0
                                        let syntheticRetVar = -(itemG + 4000000)
                                        if hasImplContract then
                                            for (_, rPatG, iEnsPredG) in implSum.Ensures do
                                                let sub = Dictionary<int, int>(paramMap)
                                                if rPatG >= 0 then
                                                    let struct (rVid, _) = getPatParamVar rPatG
                                                    if rVid >= 0 then sub.[rVid] <- syntheticRetVar
                                                assumePred iEnsPredG (Some sub) true ensEnv 0
                                        for (_, rPatG, sEnsPredG) in sigSum.Ensures do
                                            let subOpt =
                                                if rPatG >= 0 then
                                                    let struct (rVid, rNm) = getPatParamVar rPatG
                                                    if rNm.Length > 0 then sigNameMap.[rNm] <- syntheticRetVar
                                                    if rVid >= 0 then
                                                        let m = Dictionary<int, int>(1)
                                                        m.[rVid] <- syntheticRetVar
                                                        Some m
                                                    else None
                                                else None
                                            if evalPred sEnsPredG subOpt ensEnv 0 <> Proved then
                                                addDiag CompilerDiagCode.SignatureConformanceError implBG
                                    activeNameSubst <- None
