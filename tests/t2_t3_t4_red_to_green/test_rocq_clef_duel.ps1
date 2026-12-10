# Rocq-vs-Clef Adversarial Soundness & Direct-Fidelity Duel Suite
# Pits Rocq 9.1 mathematical truth against Clef's erasable proof kernel (`ContractChecker.clef`):
#   Part 1: 38 FALSE conjectures rejected by Rocq — Clef MUST reject every single one (0 soundness holes!).
#   Part 2: 29 TRUE universal Rocq theorems — Clef MUST prove every single one DIRECTLY (no finite loops!).

$ErrorActionPreference = 'Stop'

$ClefExe = 'C:\wk\ClefWorkspace\Composer\.artifacts\clef.exe'
if (-not (Test-Path $ClefExe)) { throw "Missing compiler binary: $ClefExe" }

$tmpDir = Join-Path ([System.IO.Path]::GetTempPath()) ("rocq_clef_duel_" + [System.Guid]::NewGuid().ToString("N").Substring(0, 8))
New-Item -ItemType Directory -Force -Path $tmpDir | Out-Null

$passed = 0
$failed = 0

function Pass([string]$name) {
    $script:passed++
    Write-Host "  [GREEN] $name"
}

function Fail([string]$name, [string]$reason) {
    $script:failed++
    Write-Host "  [RED]   $name -- $reason"
}

try {
    $falseCases = @(
        @{ Name = 'F01_BitAndNegMask'; Code = "module T`nprove bad (x: int) (m: int) =`n    ensure (0 <= (x &&& m) && (x &&& m) <= m)`n" },
        @{ Name = 'F02_NonLinearMulNeg'; Code = "module T`nprove bad (a: int) (b: int) (c: int) =`n    require (a <= b)`n    ensure (a * c <= b * c)`n" },
        @{ Name = 'F03_DivByZeroConst'; Code = "module T`nprove bad (x: int) =`n    ensure (x / 0 = 0)`n" },
        @{ Name = 'F04_ModByZeroConst'; Code = "module T`nprove bad (x: int) =`n    ensure (x % 0 = 0)`n" },
        @{ Name = 'F05_DivByZeroSymbolic'; Code = "module T`nprove bad (x: int) (y: int) =`n    ensure (x / y = x / y)`n" },
        @{ Name = 'F06_EuclidDivZero'; Code = "module T`nprove bad (n: int) (d: int) =`n    ensure ((n / d) * d + (n % d) = n)`n" },
        @{ Name = 'F07_AlignUpNegDivisor'; Code = "module T`nprove bad (pos: int) (align: int) =`n    require (pos >= 0)`n    ensure (pos <= ((pos + align - 1) / align) * align)`n" },
        @{ Name = 'F08_ModNegDividend'; Code = "module T`nprove bad (n: int) (k: int) =`n    require (k > 0)`n    ensure (0 <= (n % k) && (n % k) < k)`n" },
        @{ Name = 'F09_NegDivShiftEquiv'; Code = "module T`nprove bad (x: int) =`n    ensure ((x / 2) = (x >>> 1))`n" },
        @{ Name = 'F10_ShadowParamInLet'; Code = "module T`nprove bad (x: int) =`n    require (x > 10)`n    let x = 0`n    ensure (x > 10)`n" },
        @{ Name = 'F11_ShadowRelEnvLeak'; Code = "module T`nprove bad (x: int) (y: int) =`n    require (x < y)`n    let x = y + 10`n    prove (x < y)`n" },
        @{ Name = 'F12_ShadowLinEnvLeak'; Code = "module T`nprove bad (x: int) (y: int) (z: int) =`n    require (x + y <= z)`n    let x = z + 100`n    prove (x + y <= z)`n" },
        @{ Name = 'F13_ShadowNeqEnvLeak'; Code = "module T`nprove bad (x: int) (y: int) =`n    require (x <> y)`n    let x = y`n    prove (x <> y)`n" },
        @{ Name = 'F14_ShadowEgraphLeak'; Code = "module T`nlet f (a: int) : int = a + 1`nprove bad (x: int) (y: int) =`n    require (x = y)`n    let x = y + 1`n    prove (f x = f y)`n" },
        @{ Name = 'F15_MutRelEnvLeak'; Code = "module T`nlet bad (y: int) : int =`n    let mutable x = y - 1`n    prove (x < y)`n    x <- y + 5`n    prove (x < y)`n    x`n" },
        @{ Name = 'F16_WhileMutLeak'; Code = "module T`nlet bad (n: int) : int =`n    require (n > 0)`n    let mutable x = 5`n    let mutable i = 0`n    while i < n do`n        x <- -1`n        i <- i + 1`n    prove (x = 5)`n    x`n" },
        @{ Name = 'F17_ForMutLeak'; Code = "module T`nlet bad (n: int) : int =`n    let mutable x = 5`n    for i = 0 to n do`n        x <- -1`n    prove (x = 5)`n    x`n" },
        @{ Name = 'F18_RecordWithMutField'; Code = "module T`ntype R = { a: int; b: int }`nlet bad (r: R) : int =`n    require (r.a > 0)`n    let r2 = { r with a = -1 }`n    prove (r2.a > 0)`n    r2.a`n" },
        @{ Name = 'F19_ArrayAliasMut'; Code = "module T`nlet bad (a: int array) : int =`n    require (a.Length >= 2 && a.[0] > 0)`n    let b = a`n    b.[0] <- -5`n    prove (a.[0] > 0)`n    a.[0]`n" },
        @{ Name = 'F20_IfBranchProveLeak'; Code = "module T`nlet bad (x: int) : int =`n    if x > 0 then`n        prove (x > 0)`n    prove (x > 0)`n    x`n" },
        @{ Name = 'F21_ShiftOutOfBounds'; Code = "module T`nprove bad =`n    ensure ((1 <<< 64) = 0)`n" },
        @{ Name = 'F22_NestedForShadow'; Code = "module T`nprove bad =`n    ensure (for i in 0 .. 3 -> (for i in 10 .. 12 -> i < 5))`n" },
        @{ Name = 'F23_BitwiseXorNotIdem'; Code = "module T`nprove bad (x: int) =`n    ensure ((x ^^^ x) = x)`n" },
        @{ Name = 'F24_DivMulNonExact'; Code = "module T`nprove bad (x: int) =`n    ensure ((x / 2) * 2 = x)`n" },
        @{ Name = 'F25_OrImplicationFalse'; Code = "module T`nprove bad (x: int) =`n    ensure (not (x > 0) || (x > 10))`n" },
        @{ Name = 'F26_OrDivByZeroOnLhs'; Code = "module T`nprove bad (x: int) =`n    ensure ((x / 0 = 1) || true)`n" },
        @{ Name = 'F27_OrDivByZeroNotGuarded'; Code = "module T`nprove bad (x: int) =`n    ensure ((x = 0) || (x / 0 = 0))`n" },
        @{ Name = 'F28_SingleFactorStrictZeroBase'; Code = "module T`nprove bad (d: int) (n: int) (k: int) =`n    require (d >= 0 && n <= d && k >= 2)`n    ensure (n < d * k)`n" },
        @{ Name = 'F29_BitExtractShiftTooBig'; Code = "module T`nprove bad (k: int) =`n    require (k >= 0)`n    ensure ((((1 <<< k) >>> k) &&& 1) = 1)`n" },
        @{ Name = 'F30_OddParityNonEvenCoeff'; Code = "module T`nprove bad (z: int) =`n    ensure ((3 * z + 1) % 2 <> 0)`n" },
        @{ Name = 'F31_BitAbsorptionWrongOp'; Code = "module T`nprove bad (a: int) (b: int) (c: int) =`n    ensure (((a ||| b) &&& c) = a)`n" },
        @{ Name = 'F32_CompoundNeqShadowLeak'; Code = "module T`nprove bad (a: int) (b: int) =`n    require ((a &&& b) <> 0)`n    let a = 0`n    prove ((a &&& b) <> 0)`n" },
        @{ Name = 'F33_NotLhsDivSymAndFalse'; Code = "module T`nprove bad (x: int) (y: int) =`n    ensure (not ((x / y = 1) && false))`n" },
        @{ Name = 'F34_NotRefutedDivSymMul0'; Code = "module T`nprove bad (x: int) (y: int) =`n    ensure (not ((x / y) * 0 = 1))`n" },
        @{ Name = 'F35_NotLhsDivSymAnd0Eq1'; Code = "module T`nprove bad (x: int) (y: int) =`n    ensure (not ((x / y = 1) && (0 = 1)))`n" },
        @{ Name = 'F36_CompoundRelLeShadowLeak'; Code = "module T`nprove bad (a: int) (b: int) (c: int) =`n    require (a <= b * c)`n    let b = 0`n    prove (a <= b * c)`n" },
        @{ Name = 'F37_DeepNestedDivSym'; Code = "module T`nprove bad (x: int) (y: int) =`n    ensure (-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(x / y)))))))))))))))))))))))))) = -(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(-(x / y)))))))))))))))))))))))))))`n" },
        @{ Name = 'F38_ModSmallNegTarget'; Code = "module T`nprove bad (t: int) =`n    require (t < 256)`n    ensure ((t + 256) % 256 = t)`n" }
    )

    foreach ($fc in $falseCases) {
        $fp = Join-Path $tmpDir ($fc.Name + '.clef')
        [System.IO.File]::WriteAllText($fp, $fc.Code, [System.Text.UTF8Encoding]::new($false))
        $out = (& $ClefExe compile $fp --check-only 2>&1) | Out-String
        if ($LASTEXITCODE -ne 0 -and ($out.Contains("CCS8482") -or $out.Contains("CCS8483") -or $out.Contains("CCS8350"))) {
            Pass $fc.Name
        } else {
            Fail $fc.Name "expected semantic rejection (CCS8482/CCS8483/CCS8350), got rc=$LASTEXITCODE out=$($out.Trim())"
        }
    }

    $trueCases = @(
        @{ Name = 'T01_PureHelperUnfold'; Code = "module T`nlet inc (x: int) : int = x + 1`nprove ok (x: int) =`n    require (x >= 0)`n    ensure (inc x > 0)`n" },
        @{ Name = 'T02_PureIfHelperUnfold'; Code = "module T`nlet selectW (lo: int) (hi: int) : int =`n    if lo >= 0 && hi <= 255 then 8 else 64`nprove ok =`n    ensure (selectW 0 255 = 8 && selectW (-1) 255 = 64)`n" },
        @{ Name = 'T03_EuclidDivRem'; Code = "module T`nprove ok (n: int) (step: int) =`n    require (n >= 0 && step > 0)`n    ensure ((n / step) * step + (n % step) = n)`n" },
        @{ Name = 'T04_SymbolicBitAndMask'; Code = "module T`nprove ok (x: int) (m: int) =`n    require (m >= 0)`n    ensure (0 <= (x &&& m) && (x &&& m) <= m)`n" },
        @{ Name = 'T05_AlignUpGe'; Code = "module T`nprove ok (pos: int) (align: int) =`n    require (pos >= 0 && align > 0)`n    ensure (pos <= ((pos + align - 1) / align) * align)`n" },
        @{ Name = 'T06_AlignUpDivides'; Code = "module T`nprove ok (pos: int) (align: int) =`n    require (pos >= 0 && align > 0)`n    ensure ((((pos + align - 1) / align) * align) % align = 0)`n" },
        @{ Name = 'T07_ModRangeSymbolic'; Code = "module T`nprove ok (n: int) (k: int) =`n    require (n >= 0 && k > 0)`n    ensure (0 <= (n % k) && (n % k) < k)`n" },
        @{ Name = 'T08_MulDistSymbolic'; Code = "module T`nprove ok (m: int) (s: int) =`n    ensure ((m + 1) * s = s + m * s && 0 * s = 0)`n" },
        @{ Name = 'T09_NonLinearMonoPos'; Code = "module T`nprove ok (a: int) (b: int) (c: int) =`n    require (a <= b && c >= 0)`n    ensure (a * c <= b * c)`n" },
        @{ Name = 'T10_RecordFieldRoundtrip'; Code = "module T`ntype R = { a: int; b: int }`nprove ok (x: int) (y: int) =`n    require (x > 0 && y > 0)`n    let r = { a = x; b = y }`n    ensure (r.a + r.b >= 2)`n" },
        @{ Name = 'T11_Degree3PolyRing'; Code = "module T`nprove ok (num: int) (den: int) (k: int) =`n    ensure (((num * den + num * den) * den) = ((2 * num) * (den * den)) && (k * num) * den = num * (den * k))`n" },
        @{ Name = 'T12_BitwiseACIdemIdentity'; Code = "module T`nprove ok (a: int) (b: int) (c: int) =`n    ensure ((a ||| b) = (b ||| a) && ((a ||| b) ||| c) = (a ||| (b ||| c)) && (a ||| a) = a && (a &&& (-1)) = a && (a ^^^ a) = 0 && (a &&& 0) = 0)`n" },
        @{ Name = 'T13_ExactDivMulCancel'; Code = "module T`nprove ok (z: int) (d: int) =`n    require (d > 0)`n    ensure ((z * d) / d = z && (((2 * z - 1) + 1) / 2) = z)`n" },
        @{ Name = 'T14_StorageAlignUniversal'; Code = "module T`nprove ok (n: int) (e: int) (s: int) =`n    require (n >= 0 && e >= 0 && s >= 0)`n    prove let sz = 64 + n * 16 + e * 8 + s * 4`n    ensure ((((sz + 8 - 1) / 8) * 8) % 8 = 0 && sz <= (((sz + 8 - 1) / 8) * 8))`n" },
        @{ Name = 'T15_OrImplicationAndLem'; Code = "module T`nprove ok (x: int) (d: int) =`n    ensure ((not (x > 5) || x > 0) && (x >= 0 || x < 0) && (d = 0 || x / d = x / d))`n" },
        @{ Name = 'T16_SplitArmWfUniversal'; Code = "module T`nprove ok (d: int) (n: int) (k: int) =`n    require (d > 0 && n > 0 && n <= d && k >= 2)`n    ensure (d * k > 0 && n > 0 && n < d * k)`n" },
        @{ Name = 'T17_SplitArmBlocksStoreUniversal'; Code = "module T`nprove ok (d: int) (n: int) (k: int) (p: int) =`n    require (d > 0 && n > 0 && n <= d && k >= 2 && 0 <= p && p <= 3)`n    ensure (n < d * k && ((2 &&& (1 &&& p)) <> 2))`n" },
        @{ Name = 'T18_ZigzagRoundtripUniversal'; Code = "module T`nprove ok (z: int) =`n    if z >= 0 then`n        prove (((2 * z) % 2 = 0) && ((2 * z) / 2 = z))`n    else`n        prove (((2 * (-z) - 1) % 2 <> 0) && (-(((2 * (-z) - 1) + 1) / 2) = z))`n" },
        @{ Name = 'T19_BitAbsorptionUniversal'; Code = "module T`nprove ok (a: int) (b: int) =`n    ensure (((a ||| b) &&& a) = a && ((a &&& b) ||| a) = a)`n" },
        @{ Name = 'T20_SupAddSoundUniversal'; Code = "module T`nprove ok (a: int) (b: int) (bl: int) =`n    require (0 <= bl && bl <= 62)`n    ensure ((((a ||| b) >>> bl) &&& 1) = (((a >>> bl) &&& 1) ||| ((b >>> bl) &&& 1)))`n" },
        @{ Name = 'T21_BitSetExtractUniversal'; Code = "module T`nprove ok (acc: int) (k: int) =`n    require (0 <= k && k <= 62)`n    ensure ((((acc ||| (1 <<< k)) >>> k) &&& 1) = 1 && (((1 <<< k) >>> k) &&& 1) = 1)`n" },
        @{ Name = 'T22_CompoundNeqBranchDead'; Code = "module T`nprove ok (a: int) (b: int) (m: int) =`n    require (((a &&& b) &&& m) <> 0)`n    if ((a &&& b) &&& m) <> 0 then prove (0 = 0) else prove (0 = 1)`n" },
        @{ Name = 'T23_StrideAlignmentLem'; Code = "module T`nprove ok (sA: int) (sB: int) (stepA: int) (stepB: int) =`n    ensure ((not (sA > 0 && sB > 0 && stepA > 0 && stepB > 0 && sA * stepA = sB * stepB) || (sA > 0 && sB > 0 && stepA > 0 && stepB > 0 && sA * stepA = sB * stepB)) && ((sA > 0 && sB > 0 && stepA > 0 && stepB > 0 && sA * stepA = sB * stepB) || not (sA > 0 && sB > 0 && stepA > 0 && stepB > 0 && sA * stepA = sB * stepB)))`n" },
        @{ Name = 'T24_RangeAuxRoundtripUniversal'; Code = "module T`nprove ok (bits: int) =`n    require (0 <= bits && bits < 256)`n    ensure (((bits + 0) % 256 = bits) && (bits + 0 < 256) && ((bits + 256) % 256 = bits) && (bits + 256 >= 256))`n" },
        @{ Name = 'T25_CheckElseContinuationUniversal'; Code = "module T`nprove ok (p: int) (rest: int) (errVal: int) =`n    require (0 <= p && p <= 1)`n    if p = 1 then`n        prove (p * rest + (1 - p) * errVal = rest)`n    else`n        prove (p = 0 && p * rest + (1 - p) * errVal = errVal)`n" },
        @{ Name = 'T26_LaplaceCouplingUniversal'; Code = "module T`nprove ok (d: int) (s: int) (e: int) =`n    require (s > 0 && e >= 0)`n    if d >= 0 then`n        prove (not (d <= e * s) || (d <= e * s && (0 - d) <= e * s))`n    else`n        prove (not ((0 - d) <= e * s) || (d <= e * s && (0 - d) <= e * s))`n" },
        @{ Name = 'T27_SequentialLaplaceCompositionUniversal'; Code = "module T`nprove ok (ad1: int) (s1: int) (e1: int) (ad2: int) (s2: int) (e2: int) =`n    require (0 < s1 && 0 <= e1 && 0 <= ad1 && ad1 <= e1 * s1)`n    require (0 < s2 && 0 <= e2 && 0 <= ad2 && ad2 <= e2 * s2)`n    prove (ad1 * s2 <= (e1 * s1) * s2 && ad2 * s1 <= (e2 * s2) * s1)`n    prove (ad1 * s2 + ad2 * s1 <= (e1 * s1) * s2 + (e2 * s2) * s1)`n    prove ((e1 * s1) * s2 + (e2 * s2) * s1 = (e1 + e2) * (s1 * s2))`n    ensure (0 <= e1 + e2 && 0 < s1 * s2 && ad1 * s2 + ad2 * s1 <= (e1 + e2) * (s1 * s2))`n" },
        @{ Name = 'T28_NeqBoundaryTightenUniversal'; Code = "module T`nprove ok (x: int) =`n    require (0 <= x && x <= 2 && x <> 0 && x <> 2)`n    ensure (x = 1)`n" },
        @{ Name = 'T29_SumMonoNonLinearUniversal'; Code = "module T`nprove ok (a: int) (b: int) (c: int) (d: int) (e: int) (f: int) =`n    require (a <= b * c && d <= e * f)`n    ensure (a + d <= b * c + e * f)`n" }
    )

    foreach ($tc in $trueCases) {
        $fp = Join-Path $tmpDir ($tc.Name + '.clef')
        [System.IO.File]::WriteAllText($fp, $tc.Code, [System.Text.UTF8Encoding]::new($false))
        $out = (& $ClefExe compile $fp --check-only 2>&1) | Out-String
        if ($LASTEXITCODE -eq 0) {
            Pass $tc.Name
        } else {
            Fail $tc.Name "expected DIRECT proof, got rc=$LASTEXITCODE out=$($out.Trim())"
        }
    }
} finally {
    Remove-Item -Recurse -Force -ErrorAction SilentlyContinue $tmpDir
}

Write-Host "=== ROCQ-VS-CLEF DUEL SUITE: $passed GREEN / $failed RED ==="
if ($failed -gt 0) { exit 1 }
exit 0
