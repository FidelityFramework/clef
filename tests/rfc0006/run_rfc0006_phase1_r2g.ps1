param(
    [string]$ClefExe = "$env:LOCALAPPDATA\Clef\bin\clef.exe"
)
$ErrorActionPreference = 'Stop'
if (-not (Test-Path $ClefExe)) { throw "ClefExe not found: $ClefExe" }

$tmpRoot = Join-Path ([System.IO.Path]::GetTempPath()) ("clef_rfc0006_p1_" + [Guid]::NewGuid().ToString("N").Substring(0, 8))
New-Item -ItemType Directory -Path $tmpRoot -Force | Out-Null

$passed = 0
$failed = 0

function Run-Cmd([string]$ArgsStr) {
    $psi = New-Object System.Diagnostics.ProcessStartInfo
    $psi.FileName = $ClefExe
    $psi.Arguments = $ArgsStr
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    $psi.UseShellExecute = $false
    $p = [System.Diagnostics.Process]::Start($psi)
    $out = $p.StandardOutput.ReadToEnd() + "`n" + $p.StandardError.ReadToEnd()
    $p.WaitForExit()
    return @{ Code = $p.ExitCode; Output = $out }
}

function Run-Check([string]$Name, [string]$Code) {
    $file = Join-Path $tmpRoot ($Name + ".clef")
    [System.IO.File]::WriteAllText($file, $Code, (New-Object System.Text.UTF8Encoding($false)))
    return Run-Cmd "compile `"$file`" --check-only --analysis --no-cache"
}

function Expect-Fail([string]$Name, [string]$Code, [string]$ExpectedDiag) {
    $r = Run-Check $Name $Code
    $noSyntax = ($r.Output -notmatch 'CCS0010')
    $hasDiag = ($r.Output -match $ExpectedDiag)
    if ($r.Code -ne 0 -and $noSyntax -and $hasDiag) {
        Write-Host "  [PASS] $Name ($ExpectedDiag)" -ForegroundColor Green
        $script:passed++
    } else {
        Write-Host "  [FAIL] $Name (rc=$($r.Code), expected=$ExpectedDiag, noSyntax=$noSyntax)" -ForegroundColor Red
        $snip = ($r.Output -replace "`r?`n", " ")
        if ($snip.Length -gt 220) { $snip = $snip.Substring(0, 220) + "..." }
        Write-Host "         $snip"
        $script:failed++
    }
}

function Expect-PassAndRun([string]$Name, [string]$Code, [string]$ExpectedStdout, [string]$MlirMustNotMatch = "") {
    $file = Join-Path $tmpRoot ($Name + ".clef")
    $exe = Join-Path $tmpRoot ($Name + ".exe")
    $mlir = Join-Path $tmpRoot ($Name + ".mlir")
    $js = Join-Path $tmpRoot ($Name + ".mjs")
    [System.IO.File]::WriteAllText($file, $Code, (New-Object System.Text.UTF8Encoding($false)))

    $rc = Run-Cmd "compile `"$file`" --check-only --analysis --no-cache"
    if ($rc.Code -ne 0 -or $rc.Output -notmatch 'check: OK') {
        Write-Host "  [FAIL] $Name (check-only failed rc=$($rc.Code))" -ForegroundColor Red
        $snip = ($rc.Output -replace "`r?`n", " ")
        if ($snip.Length -gt 220) { $snip = $snip.Substring(0, 220) + "..." }
        Write-Host "         $snip"
        $script:failed++
        return
    }
    if ($MlirMustNotMatch -ne "") {
        $rm = Run-Cmd "compile `"$file`" --emit-mlir -o `"$mlir`" --no-cache"
        if ($rm.Code -ne 0 -or -not (Test-Path $mlir)) {
            Write-Host "  [FAIL] $Name (emit-mlir failed)" -ForegroundColor Red
            $script:failed++
            return
        }
        $mlirTxt = [System.IO.File]::ReadAllText($mlir)
        $fnMatch = [regex]::Match($mlirTxt, '(?s)func\.func @clef_safeDiv\b.*?\n  \}')
        $checkTxt = if ($fnMatch.Success) { $fnMatch.Value } else { $mlirTxt }
        if ($checkTxt -match $MlirMustNotMatch) {
            Write-Host "  [FAIL] $Name (MLIR unexpectedly matched '$MlirMustNotMatch')" -ForegroundColor Red
            $script:failed++
            return
        }
    }
    $rb = Run-Cmd "compile `"$file`" -o `"$exe`" --no-cache"
    if ($rb.Code -ne 0 -or -not (Test-Path $exe)) {
        Write-Host "  [FAIL] $Name (native compile failed rc=$($rb.Code))" -ForegroundColor Red
        $script:failed++
        return
    }
    $runOut = (& $exe | Out-String).Trim()
    if ($runOut -ne $ExpectedStdout) {
        Write-Host "  [FAIL] $Name (native stdout='$runOut', expected='$ExpectedStdout')" -ForegroundColor Red
        $script:failed++
        return
    }
    $rj = Run-Cmd "compile `"$file`" --target jsir -o `"$js`" --no-cache"
    if ($rj.Code -ne 0 -or -not (Test-Path $js)) {
        Write-Host "  [FAIL] $Name (JSIR compile failed rc=$($rj.Code))" -ForegroundColor Red
        $script:failed++
        return
    }
    $jsOut = (& node $js | Out-String).Trim()
    if ($jsOut -ne $ExpectedStdout) {
        Write-Host "  [FAIL] $Name (JSIR stdout='$jsOut', expected='$ExpectedStdout')" -ForegroundColor Red
        $script:failed++
        return
    }
    Write-Host "  [PASS] $Name (Check + Native + JSIR = '$runOut')" -ForegroundColor Green
    $script:passed++
}

Write-Host "=== RFC 0006 Phase 1 Expression-Oriented check P then A else B R2G ==="

# P1-01: Statically proved check elides to 0 scf.if ops + Native & JSIR parity
Expect-PassAndRun "P1_01_ProvedElisionZeroGuard" @"
module M
let safeDiv (a: int) (b: int) : int =
    require (b > 0)
    check (b <> 0) then a / b else 0
[<EntryPoint>]
let main () : int =
    Console.writeln (Format.int (safeDiv 20 4))
    0
"@ "5" "scf\.if"

# P1-02: Dynamic check in let, final block expr, chained else check, branch-local assumptions + Native & JSIR parity
Expect-PassAndRun "P1_02_DynamicCheckAndChained" @"
module M
let classify (x: int) (d: int) : int =
    let q = check (d <> 0) then x / d else -1
    check (q > 0) then q
    else check (q = 0) then 100
    else 200
[<EntryPoint>]
let main () : int =
    let r1 = classify 20 4
    let r2 = classify 0 5
    let r3 = classify 10 0
    Console.writeln (Format.int (r1 * 10000 + r2 * 100 + r3))
    0
"@ "60200"

# P1-03: Refuted check predicate -> CCS8482
Expect-Fail "P1_03_RefutedRejected" @"
module M
let bad (x: int) : int =
    require (x >= 0)
    check (x < 0) then 1 else 2
"@ "CCS8482"

# P1-04a: Legacy `check P else B` without `then` -> CCS8484
Expect-Fail "P1_04a_LegacyCheckElseRejected" @"
module M
let f (x: int) : int =
    check (x > 0) else 0
    x
"@ "CCS8484"

# P1-04b: Legacy bare `check P` without `then`/`else` -> CCS8484
Expect-Fail "P1_04b_LegacyBareCheckRejected" @"
module M
let f (x: int) : int =
    check (x > 0)
    x
"@ "CCS8484"

# P1-05: Nested check inside contract predicate -> CCS8484
Expect-Fail "P1_05_CheckInsideContractForbidden" @"
module M
let f (x: int) : int =
    require (check (x > 0) then true else false)
    x
"@ "CCS8484"

# P1-06: Unguarded div by zero in check predicate -> CCS8481
Expect-Fail "P1_06_CheckPredDefinedness" @"
module M
let f (x: int) : int =
    check (10 / x > 1) then 1 else 0
"@ "CCS8481"

# P1-07: Wrapping 64-bit arithmetic in check MUST NOT be elided via exact Z!
Expect-PassAndRun "P1_07_CheckWrappingArithNoElision" @"
module M
let testWrap (x: int) : int =
    check (x + 1 > x) then 1 else 99
[<EntryPoint>]
let main () : int =
    let maxI64 = 9223372036854775807
    Console.writeln (Format.int (testWrap maxI64))
    0
"@ "99"

# P1-08: Return-position ensure forwarded into BOTH then and else branches!
Expect-PassAndRun "P1_08_CheckReturnEnsureForwarding" @"
module M
let myAbs (x: int) : int =
    require (x > -1000000 && x < 1000000)
    ensure fun r -> r >= 0
    check (x >= 0) then x else -x
[<EntryPoint>]
let main () : int =
    Console.writeln (Format.int (myAbs (-7) + myAbs 3))
    0
"@ "10"

# P1-09: Elided check STILL checks dead else branch for AccessKinds (CCS8020)!
Expect-Fail "P1_09_ElidedCheckStillChecksElseAccess" @"
module M
let bad (x: int) : int =
    let ro = [ 1; 2; 3 ]
    check (1 = 1) then x else (ro.[0] <- 9; x)
"@ "CCS8020"

# P1-10: Check tier 2 forbids NK_FORALL (CCS8485)!
Expect-Fail "P1_10_CheckTier2ForbidsForall" @"
module M
let bad (x: int) : int =
    check (for i in 0 .. 3 -> i >= 0) then x else 0
"@ "CCS8485"

# P1-11: Post-check branch-join havoc (mutation in then branch invalidates stale bound!)
Expect-Fail "P1_11_PostCheckBranchJoinHavoc" @"
module M
let bad (x: int) : int =
    let mutable m = 1
    let _ = check (x > 0) then (m <- -5; 0) else 0
    prove (m = 1)
    m
"@ "CCS848[23]"

Remove-Item -Recurse -Force $tmpRoot -ErrorAction SilentlyContinue
Write-Host "=== Phase 1 R2G Summary: $passed passed, $failed failed ==="
if ($failed -gt 0) { exit 1 }
