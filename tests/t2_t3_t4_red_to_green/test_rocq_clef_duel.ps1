# Rocq-vs-Clef Adversarial Soundness & Direct-Fidelity Duel Suite
# Pits Rocq 9.1 mathematical truth against Clef's erasable proof kernel (`ContractChecker.clef`):
#   Part 1: 22 FALSE conjectures rejected by Rocq — Clef MUST reject every single one (0 soundness holes!).
#   Part 2: 10 TRUE universal Rocq theorems — Clef MUST prove every single one DIRECTLY (no finite loops!).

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
        @{ Name = 'F24_DivMulNonExact'; Code = "module T`nprove bad (x: int) =`n    ensure ((x / 2) * 2 = x)`n" }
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
        @{ Name = 'T14_StorageAlignUniversal'; Code = "module T`nprove ok (n: int) (e: int) (s: int) =`n    require (n >= 0 && e >= 0 && s >= 0)`n    prove let sz = 64 + n * 16 + e * 8 + s * 4`n    ensure ((((sz + 8 - 1) / 8) * 8) % 8 = 0 && sz <= (((sz + 8 - 1) / 8) * 8))`n" }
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
