param(
    [string]$ClefExe = 'C:\wk\ClefWorkspace\Composer\.artifacts\clef.exe'
)
$ErrorActionPreference = 'Continue'
$tmpDir = Join-Path $env:TEMP 'clef_adv_stage6'
if (Test-Path $tmpDir) { Remove-Item -Recurse -Force $tmpDir }
New-Item -ItemType Directory -Force -Path $tmpDir | Out-Null

$attacks = @(
    # --- Round A: T2 Octagons, LIA, tnum, nia, qFacts, Parity ---
    @{ Id='A01_OctagonOverflowCycle'; Expect='CCS848'; Code=@"
prove badOverflow (a: int) (b: int) =
    require (a <= b + 1000000000000000000)
    require (b <= a - 1000000000000000001)
    ensure (1 = 2)
    ()
let main () : int = 0
"@ },
    @{ Id='A02_LiaSatNotProved'; Expect='CCS8483'; Code=@"
prove badLia (x: int) (y: int) =
    require (2 * x + 2 * y = 2)
    ensure (x = 0)
    ()
let main () : int = 0
"@ },
    @{ Id='A03_TnumSignedShiftNeg'; Expect='CCS848'; Code=@"
prove badShift (x: int) =
    require (x < 0)
    ensure ((x >>> 1) >= 0)
    ()
let main () : int = 0
"@ },
    @{ Id='A04_TnumOverflowBitPack'; Expect='CCS8483'; Code=@"
prove badPack (lo: int) (hi: int) =
    require (0 <= lo && lo <= 500)
    require (0 <= hi && hi <= 255)
    let p = (lo &&& 255) ||| ((hi &&& 255) <<< 8)
    ensure ((p &&& 255) = lo)
    ()
let main () : int = 0
"@ },
    @{ Id='A05_NiaNegativeFactor'; Expect='CCS8483'; Code=@"
prove badNia (a: int) (b: int) (c: int) (d: int) =
    require (a <= b && c <= d && c < 0)
    ensure (a * c <= b * d)
    ()
let main () : int = 0
"@ },
    @{ Id='A06_QFactMutatedArray'; Expect='CCS848'; Code=@"
let badMut (xs: int array) : int =
    require (xs.Length >= 2)
    require (for x in xs -> x >= 0)
    ensure fun r -> r >= 0
    xs.[0] <- -5
    xs.[0]
let main () : int = 0
"@ },
    @{ Id='A07_QFactOutOfBoundsIdx'; Expect='CCS8483'; Code=@"
prove badIdx (xs: int array) (k: int) =
    require (xs.Length >= 16)
    require (for i in 0 .. 10 -> xs.[i] >= 0)
    require (k = 11)
    ensure (xs.[k] >= 0)
    ()
let main () : int = 0
"@ },
    @{ Id='A08_ParityAfterMutation'; Expect='CCS848'; Code=@"
let badPar (n: int) : int =
    require (n % 2 = 0)
    ensure fun r -> r % 2 = 0
    let mutable m = n
    m <- m + 1
    m
let main () : int = 0
"@ },
    @{ Id='A09_ModZeroDivisor'; Expect='CCS8350'; Code=@"
let badMod (n: int) : int = n % 0
let main () : int = 0
"@ },
    @{ Id='A10_BareTopLevelProveFalse'; Expect='CCS8482'; Code=@"
prove (1 + 1 = 3)
let main () : int = 0
"@ },

    # --- Round B: T3 E-Graph, ADT, Inversion, Polymorphism, Signatures, Erasure ---
    @{ Id='B01_FakeNonCtorInjectivity'; Expect='CCS8483'; Code=@"
let sq (x: int) : int = x * x
prove badInj (a: int) (b: int) =
    require (sq a = sq b)
    ensure (a = b)
    ()
let main () : int = 0
"@ },
    @{ Id='B02_CtorDisjointRefute'; Expect='CCS8482'; Code=@"
type IntList = | Nil | Cons of int * IntList
prove badDisj () =
    ensure (Nil = Cons (1, Nil))
    ()
let main () : int = 0
"@ },
    @{ Id='B03_UndoTrailBranchLeak'; Expect='CCS8482'; Code=@"
type IntList = | Nil | Cons of int * IntList
prove badTrail (xs: IntList) =
    ensure (xs = Nil)
    match xs with
    | Nil -> ()
    | Cons (h, t) -> ()
let main () : int = 0
"@ },
    @{ Id='B04_ImpureFnNotUnfolded'; Expect='CCS8480'; Code=@"
let impureBump (arr: int array) : int =
    arr.[0] <- arr.[0] + 1
    arr.[0]
prove badImpure (arr: int array) =
    require (arr.Length >= 1)
    ensure (impureBump arr = arr.[0] + 1)
    ()
let main () : int = 0
"@ },
    @{ Id='B05_MissingInductionHyp'; Expect='CCS8483'; Code=@"
type IntList = | Nil | Cons of int * IntList
let rec append (xs: IntList) (ys: IntList) : IntList =
    decreases xs
    match xs with
    | Nil -> ys
    | Cons (h, t) -> Cons (h, append t ys)
prove rec badAssoc (xs: IntList) (ys: IntList) (zs: IntList) =
    decreases xs
    ensure (append xs (append ys zs) = append (append xs ys) zs)
    match xs with
    | Nil -> ()
    | Cons (h, t) -> ()
let main () : int = 0
"@ },
    @{ Id='B06_NonDecreasingRecursion'; Expect='CCS8487'; Code=@"
type IntList = | Nil | Cons of int * IntList
prove rec badDec (xs: IntList) =
    decreases xs
    ensure (1 = 2)
    match xs with
    | Nil -> ()
    | Cons (h, t) ->
        prove (badDec xs)
        ()
let main () : int = 0
"@ },
    @{ Id='B07_ForwardLemmaCycle'; Expect='CCS8486'; Code=@"
prove badA (n: int) =
    ensure (n = n + 1)
    prove (badB n)
    ()
prove badB (n: int) =
    ensure (n = n + 1)
    prove (badA n)
    ()
let main () : int = 0
"@ },
    @{ Id='B08_SignatureMissingLaw'; Expect='CCS8460'; Code=@"
signature Monoid<'T> =
    val empty : 'T
    val combine : 'T -> 'T -> 'T
    prove leftIdentity (a: 'T)
        ensure (combine empty a = a)
end
module BadMonoid : Monoid<int> =
    let empty : int = 0
    let combine (a: int) (b: int) : int = a + b
let main () : int = 0
"@ },
    @{ Id='B09_RuntimeMisplacedEnsureAfterLet'; Expect='CCS8484'; Code=@"
let badRt (n: int) : int =
    let x = n + 1
    ensure (x > n)
    x
let main () : int = 0
"@ },
    @{ Id='B10_MatchInversionAmbiguousArms'; Expect='CCS8483'; Code=@"
type Expr = | Lit of int | Add of Expr * Expr
let nonUnique (e: Expr) (v: int) : bool =
    match e with
    | Lit m -> v = m
    | Add (_, _) -> v = 0
prove badInv (e: Expr) (v: int) =
    require (nonUnique e v)
    ensure (e = Lit v)
    ()
let main () : int = 0
"@ },
    @{ Id='B11_GhostProveCalledAtRuntime'; Expect='CCS8485'; Code=@"
prove myLemma (n: int) =
    ensure (n + 0 = n)
    ()
let main () : int =
    myLemma 1
    0
"@ },
    @{ Id='B12_EGraphMutatedVarStale'; Expect='CCS8483'; Code=@"
let f (x: int) : int = x * 3 + 1
let badMutEg (a: int) (b: int) : int =
    require (f a = 7)
    ensure fun r -> r = 7
    let mutable x = a
    x <- b
    f x
let main () : int = 0
"@ },

    # --- Round C: T4 BiKAT Loops, Triangle, Symbolic DP, Compose, Constant-Time ---
    @{ Id='C01_BiKatDuplicateOffset'; Expect='CCS848'; Code=@"
let sumBad (xs: int array) : int =
    let mutable i = 0
    let mutable acc = 0
    while i < xs.Length do
        acc <- acc + xs.[i] + xs.[i] + xs.[i + 2] + xs.[i + 3]
        i <- i + 4
    acc
let sumScalar (xs: int array) : int =
    let mutable j = 0
    let mutable acc = 0
    while j < xs.Length do
        acc <- acc + xs.[j]
        j <- j + 1
    acc
prove badDup (xs: int array) =
    require (xs.Length % 4 = 0)
    (Trace.of (sumBad xs), Trace.of (sumScalar xs))
    |> Trace.alignLoops (1, 4) (fun iA iB -> iA * 4 = iB)
    |> Trace.ensureSameResult
let main () : int = 0
"@ },
    @{ Id='C02_BiKatWrongArray'; Expect='CCS848'; Code=@"
let sumAvx2 (xs: int array) : int =
    let mutable i = 0
    let mutable acc = 0
    while i < xs.Length do
        acc <- acc + xs.[i] + xs.[i + 1] + xs.[i + 2] + xs.[i + 3]
        i <- i + 4
    acc
let sumScalar (xs: int array) : int =
    let mutable j = 0
    let mutable acc = 0
    while j < xs.Length do
        acc <- acc + xs.[j]
        j <- j + 1
    acc
prove badArr (xs: int array) (ys: int array) =
    require (xs.Length % 4 = 0)
    (Trace.of (sumAvx2 xs), Trace.of (sumScalar ys))
    |> Trace.alignLoops (1, 4) (fun iA iB -> iA * 4 = iB)
    |> Trace.ensureSameResult
let main () : int = 0
"@ },
    @{ Id='C03_BiKatMissingDiv4'; Expect='CCS8488'; Code=@"
let sumAvx2 (xs: int array) : int =
    let mutable i = 0
    let mutable acc = 0
    while i < xs.Length do
        acc <- acc + xs.[i] + xs.[i + 1] + xs.[i + 2] + xs.[i + 3]
        i <- i + 4
    acc
let sumScalar (xs: int array) : int =
    let mutable j = 0
    let mutable acc = 0
    while j < xs.Length do
        acc <- acc + xs.[j]
        j <- j + 1
    acc
prove badNoDiv (xs: int array) =
    (Trace.of (sumAvx2 xs), Trace.of (sumScalar xs))
    |> Trace.alignLoops (1, 4) (fun iA iB -> iA * 4 = iB)
    |> Trace.ensureSameResult
let main () : int = 0
"@ },
    @{ Id='C04_BiKatBadMainGuardWithTail'; Expect='CCS848'; Code=@"
let sumBadTail (xs: int array) : int =
    let mutable i = 0
    let mutable acc = 0
    while i < xs.Length do
        acc <- acc + xs.[i] + xs.[i + 1] + xs.[i + 2] + xs.[i + 3]
        i <- i + 4
    while i < xs.Length do
        acc <- acc + xs.[i]
        i <- i + 1
    acc
let sumScalar (xs: int array) : int =
    let mutable j = 0
    let mutable acc = 0
    while j < xs.Length do
        acc <- acc + xs.[j]
        j <- j + 1
    acc
prove badTail (xs: int array) =
    (Trace.of (sumBadTail xs), Trace.of (sumScalar xs))
    |> Trace.alignLoops (1, 4) (fun iA iB -> iA * 4 = iB)
    |> Trace.ensureSameResult
let main () : int = 0
"@ },
    @{ Id='C05_BiKatFalseAccInvariant'; Expect='CCS8482'; Code=@"
let sumAvx2 (xs: int array) : int =
    let mutable i = 0
    let mutable acc = 0
    while i < xs.Length do
        acc <- acc + xs.[i] + xs.[i + 1] + xs.[i + 2] + xs.[i + 3]
        i <- i + 4
    acc
let sumScalar (xs: int array) : int =
    let mutable j = 0
    let mutable acc = 0
    while j < xs.Length do
        acc <- acc + xs.[j]
        j <- j + 1
    acc
prove badInv (xs: int array) =
    require (xs.Length % 4 = 0)
    (Trace.of (sumAvx2 xs), Trace.of (sumScalar xs))
    |> Trace.alignLoops (1, 4) (fun simd scalar -> simd.index * 4 = scalar.index && simd.laneSum = scalar.total + 1)
    |> Trace.ensureSameResult
let main () : int = 0
"@ },
    @{ Id='C06_TriangleWrongPivot'; Expect='CCS8488'; Code=@"
prove badTri (hw: int) (mid: int) (other: int) (exact: int) =
    abs (hw - exact)
    |> Proof.atMost (abs (hw - mid) + abs (other - exact))
    |> ignore
let main () : int = 0
"@ },
    @{ Id='C07_SymbolicDpNegativeScale'; Expect='CCS8482'; Code=@"
let laplaceMech (x: int) (scale: int) : int = x
prove badDpScale (x: int) (y: int) (eps: int) (scale: int) =
    require (scale <= 0 && eps >= 0 && abs (x - y) <= eps * scale)
    (Distribution.of (laplaceMech x scale), Distribution.of (laplaceMech y scale))
    |> Distribution.ensureDivergenceAtMost eps
let main () : int = 0
"@ },
    @{ Id='C08_SymbolicDpMissingBound'; Expect='CCS8488'; Code=@"
let laplaceMech (x: int) (scale: int) : int = x
prove badDpUnb (x: int) (y: int) (eps: int) (scale: int) =
    require (scale > 0 && eps >= 0)
    (Distribution.of (laplaceMech x scale), Distribution.of (laplaceMech y scale))
    |> Distribution.ensureDivergenceAtMost eps
let main () : int = 0
"@ },
    @{ Id='C09_ComposeCorrelatedReuse'; Expect='CCS8482'; Code=@"
let mech1 (x: int) (s1: int) : int = x
prove badReuse (x: int) (y: int) (eps1: int) (s1: int) =
    require (s1 > 0 && eps1 >= 0 && abs (x - y) <= eps1 * s1)
    let d1 = (Distribution.of (mech1 x s1), Distribution.of (mech1 y s1))
    Distribution.compose d1 d1
    |> Distribution.ensureDivergenceAtMost (eps1 + eps1)
let main () : int = 0
"@ },
    @{ Id='C10_ComposeUnderBudget'; Expect='CCS8488'; Code=@"
let mech1 (x: int) (s1: int) : int = x
let mech2 (x: int) (s2: int) : int = x
prove badBudget (x: int) (y: int) (eps1: int) (eps2: int) (s1: int) (s2: int) =
    require (s1 > 0 && s2 > 0 && eps1 >= 0 && eps2 >= 0)
    require (abs (x - y) <= eps1 * s1)
    require (abs (x - y) <= eps2 * s2)
    let d1 = (Distribution.of (mech1 x s1), Distribution.of (mech1 y s1))
    let d2 = (Distribution.of (mech2 x s2), Distribution.of (mech2 y s2))
    Distribution.compose d1 d2
    |> Distribution.ensureDivergenceAtMost eps1
let main () : int = 0
"@ },
    @{ Id='C11_CtSecretDividend'; Expect='CCS8482'; Code=@"
let badDiv (sec: int) (pub: int) : int =
    require (pub > 0)
    sec / pub
prove badCtDiv (s1: int) (s2: int) (pub: int) =
    require (pub > 0)
    (Trace.of (badDiv s1 pub), Trace.of (badDiv s2 pub))
    |> Trace.ensureSameBranches
let main () : int = 0
"@ },
    @{ Id='C12_CtSecretSimdOffset'; Expect='CCS8482'; Code=@"
let badSimd (arr: int array) (secOff: int) : int =
    Simd.matchEq4 arr secOff 7
prove badCtSimd (arr: int array) (s1: int) (s2: int) =
    (Trace.of (badSimd arr s1), Trace.of (badSimd arr s2))
    |> Trace.ensureSameMemoryAddresses
let main () : int = 0
"@ },

    # --- Round D: Deep Red-Team Attacks (Heap/Loop E-Graph Stale, Aliased QFact, Sensitivity-2 DP, BiKAT Sign/Needle/Stride) ---
    @{ Id='D01_EGraphMutatedFieldStale'; Expect='CCS8483'; Code=@"
type Box = { mutable V: int }
let f (x: int) : int = x * 3 + 1
let badFld (r: Box) (b: int) : int =
    require (f r.V = 7)
    ensure fun res -> res = 7
    r.V <- b
    f r.V
let main () : int = 0
"@ },
    @{ Id='D02_EGraphMutatedLoopStale'; Expect='CCS8483'; Code=@"
let f (x: int) : int = x * 3 + 1
let badLoopEg (a: int) (b: int) (c: int) : int =
    require (f a = 7)
    ensure fun r -> r = 7
    let mutable x = a
    let mutable k = c
    while k > 0 do
        x <- b
        k <- k - 1
    f x
let main () : int = 0
"@ },
    @{ Id='D03_QFactAliasedArrayMutated'; Expect='CCS8483'; Code=@"
let badAliasQ (a: int array) : int =
    require (a.Length >= 2)
    require (for x in a -> x >= 0)
    ensure fun r -> r >= 0
    let b = a
    a.[0] <- -5
    b.[0]
let main () : int = 0
"@ },
    @{ Id='D04_BiKatReversedSignStep'; Expect='CCS848'; Code=@"
let subAvx2 (xs: int array) : int =
    let mutable i = 0
    let mutable acc = 0
    while i < xs.Length do
        acc <- acc - xs.[i] - xs.[i + 1] - xs.[i + 2] - xs.[i + 3]
        i <- i + 4
    acc
let sumScalar (xs: int array) : int =
    let mutable j = 0
    let mutable acc = 0
    while j < xs.Length do
        acc <- acc + xs.[j]
        j <- j + 1
    acc
prove badSign (xs: int array) =
    require (xs.Length % 4 = 0)
    (Trace.of (subAvx2 xs), Trace.of (sumScalar xs))
    |> Trace.alignLoops (1, 4) (fun iA iB -> iA * 4 = iB)
    |> Trace.ensureSameResult
let main () : int = 0
"@ },
    @{ Id='D05_BiKatWrongNeedleSimd'; Expect='CCS8482'; Code=@"
let countKindSimd (kinds: int array) (needle: int) : int =
    let mutable i = 0
    let mutable acc = 0
    while i < kinds.Length do
        let m = Simd.matchEq4 kinds i needle
        acc <- acc + Bits.popcount m
        i <- i + 4
    acc
let countKindScalar (kinds: int array) (needle: int) : int =
    let mutable j = 0
    let mutable acc = 0
    while j < kinds.Length do
        let hit = if kinds.[j] = needle then 1 else 0
        acc <- acc + hit
        j <- j + 1
    acc
prove badNeedle (kinds: int array) (n1: int) (n2: int) =
    require (kinds.Length % 4 = 0)
    (Trace.of (countKindSimd kinds n1), Trace.of (countKindScalar kinds n2))
    |> Trace.alignLoops (1, 4) (fun iA iB -> iA * 4 = iB)
    |> Trace.ensureSameResult
let main () : int = 0
"@ },
    @{ Id='D06_BiKatSwappedStrideArgs'; Expect='CCS8482'; Code=@"
let sumAvx2 (xs: int array) : int =
    let mutable i = 0
    let mutable acc = 0
    while i < xs.Length do
        acc <- acc + xs.[i] + xs.[i + 1] + xs.[i + 2] + xs.[i + 3]
        i <- i + 4
    acc
let sumScalar (xs: int array) : int =
    let mutable j = 0
    let mutable acc = 0
    while j < xs.Length do
        acc <- acc + xs.[j]
        j <- j + 1
    acc
prove badStride (xs: int array) =
    require (xs.Length % 4 = 0)
    (Trace.of (sumAvx2 xs), Trace.of (sumScalar xs))
    |> Trace.alignLoops (4, 1) (fun iA iB -> iA * 4 = iB)
    |> Trace.ensureSameResult
let main () : int = 0
"@ },
    @{ Id='D07_SymbolicDpZeroEpsNonEq'; Expect='CCS8488'; Code=@"
let laplaceMech (x: int) (scale: int) : int = x
prove badZeroEps (x: int) (y: int) (scale: int) =
    require (scale > 0)
    (Distribution.of (laplaceMech x scale), Distribution.of (laplaceMech y scale))
    |> Distribution.ensureDivergenceAtMost 0
let main () : int = 0
"@ },
    @{ Id='D08_SymbolicDpSensitivity2Bypass'; Expect='CCS8488'; Code=@"
let mech2x (x: int) (scale: int) : int = 2 * x
prove badSens2 (x: int) (y: int) (eps: int) (scale: int) =
    require (scale > 0 && eps >= 0 && abs (x - y) <= eps * scale)
    (Distribution.of (mech2x x scale), Distribution.of (mech2x y scale))
    |> Distribution.ensureDivergenceAtMost eps
let main () : int = 0
"@ },
    @{ Id='D09_ProofEqualsFalseChainNoIH'; Expect='CCS8488'; Code=@"
type IntList = | Nil | Cons of int * IntList
let rec append (xs: IntList) (ys: IntList) : IntList =
    decreases xs
    match xs with
    | Nil -> ys
    | Cons (h, t) -> Cons (h, append t ys)
prove badStep (h: int) (t: IntList) =
    append (Cons (h, t)) Nil
    |> Proof.equals (Cons (h, t))
    |> ignore
let main () : int = 0
"@ },
    @{ Id='D10_ComposeUsedAtRuntime'; Expect='CCS8485'; Code=@"
let mech1 (x: int) (s1: int) : int = x
let main () : int =
    let d1 = (Distribution.of (mech1 1 1), Distribution.of (mech1 1 1))
    let _ = Distribution.compose d1 d1
    0
"@ }
)

$defended = 0
$broken = 0
foreach ($a in $attacks) {
    $f = Join-Path $tmpDir "$($a.Id).clef"
    [System.IO.File]::WriteAllText($f, $a.Code)
    $out = (& $ClefExe compile $f --check-only 2>&1) -join ' | '
    $rc = $LASTEXITCODE
    if ($rc -ne 0 -and $out -match $a.Expect) {
        Write-Host "[DEFENDED] $($a.Id) :: $($out.Substring(0, [Math]::Min(120, $out.Length)))"
        $defended++
    } else {
        Write-Host "[BROKEN!]  $($a.Id) rc=$rc expect=$($a.Expect) :: $out"
        $broken++
    }
}

# C13: Native runtime edge-case test for vectorized PHG tails (n=0..9) + bit-63 sign bit!
$c13Src = @"
let countSimd (arr: int array) (n: int) (needle: int) : int =
    let mutable cnt = 0
    let mutable i = 0
    while i + 4 <= n do
        let mutable m = Simd.matchEq4 arr i needle
        while m <> 0 do
            let _ = Bits.ctz m
            cnt <- cnt + 1
            m <- m &&& (m - 1)
        i <- i + 4
    while i < n do
        if arr.[i] = needle then cnt <- cnt + 1
        i <- i + 1
    cnt

[<EntryPoint>]
let main (_argv: string array) : int =
    let arr : int array = [| 7; 1; 7; 2; 7; 3; 7; 4; 7; 7; 0; 0 |]
    let mutable ok = 0
    if countSimd arr 0 7 = 0 then ok <- ok + 1
    if countSimd arr 1 7 = 1 then ok <- ok + 1
    if countSimd arr 2 7 = 1 then ok <- ok + 1
    if countSimd arr 3 7 = 2 then ok <- ok + 1
    if countSimd arr 4 7 = 2 then ok <- ok + 1
    if countSimd arr 5 7 = 3 then ok <- ok + 1
    if countSimd arr 7 7 = 4 then ok <- ok + 1
    if countSimd arr 8 7 = 4 then ok <- ok + 1
    if countSimd arr 9 7 = 5 then ok <- ok + 1
    let bit63 = 1 <<< 63
    let sign = if bit63 < 0 then 1 else 0
    let count = sign + Bits.popcount (bit63 &&& 0x7FFFFFFFFFFFFFFF)
    if Bits.ctz bit63 = 63 && count = 1 && Bits.popcount (bit63 >>> 62 &&& 2) = 1 then ok <- ok + 1
    ok
"@
$c13File = Join-Path $tmpDir 'C13_PhgSimdTailRuntime.clef'
$c13Exe = Join-Path $tmpDir 'C13_PhgSimdTailRuntime.exe'
[System.IO.File]::WriteAllText($c13File, $c13Src)
$c13Log = & $ClefExe compile $c13File -o $c13Exe 2>&1 | Out-String
if ($LASTEXITCODE -eq 0 -and (Test-Path $c13Exe)) {
    & $c13Exe
    $e13 = $LASTEXITCODE
    if ($e13 -eq 10) {
        Write-Host "[DEFENDED] C13_PhgSimdTailRuntime :: native PE exit=10 (all n=0..9 tails + bit63 ctz/popcount PASS)"
        $defended++
    } else {
        Write-Host "[BROKEN!]  C13_PhgSimdTailRuntime :: native PE exit=$e13 (expected 10)"
        $broken++
    }
} else {
    Write-Host "[BROKEN!]  C13_PhgSimdTailRuntime :: compile failed $c13Log"
    $broken++
}

Remove-Item -Recurse -Force $tmpDir -ErrorAction SilentlyContinue
Write-Host ""
Write-Host "=== STAGE 6 ADVERSARIAL CAMPAIGN: $defended DEFENDED / $broken BROKEN ==="
if ($broken -gt 0) { exit 1 }
exit 0
