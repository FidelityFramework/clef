param(
    [string]$ClefExe = "$env:LOCALAPPDATA\Clef\bin\clef.exe"
)
$ErrorActionPreference = 'Stop'
if (-not (Test-Path $ClefExe)) { throw "ClefExe not found: $ClefExe" }

$tmpRoot = Join-Path ([System.IO.Path]::GetTempPath()) ("clef_rfc0006_p2_" + [Guid]::NewGuid().ToString("N").Substring(0, 8))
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

function Expect-Pass([string]$Name, [string]$Code) {
    $r = Run-Check $Name $Code
    if ($r.Code -eq 0 -and $r.Output -match 'check: OK') {
        Write-Host "  [PASS] $Name" -ForegroundColor Green
        $script:passed++
    } else {
        Write-Host "  [FAIL] $Name (rc=$($r.Code))" -ForegroundColor Red
        $snip = ($r.Output -replace "`r?`n", " ")
        if ($snip.Length -gt 240) { $snip = $snip.Substring(0, 240) + "..." }
        Write-Host "         $snip"
        $script:failed++
    }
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
        if ($snip.Length -gt 240) { $snip = $snip.Substring(0, 240) + "..." }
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
        if ($snip.Length -gt 240) { $snip = $snip.Substring(0, 240) + "..." }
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
        if ($mlirTxt -match $MlirMustNotMatch) {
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

Write-Host "=== RFC 0006 Phase 2 require let / prove let + ANF R2G ==="

# P2-01: Module-level require let + require predicate, proved-elided AND dynamic ANF-unfolded, 0 emitted symbols!
Expect-PassAndRun "P2_01_ModuleRequireLetProvedAndDynamic" @"
module M
require let doubleVal (x: int) : int = x * 2
require inRange (x: int) (hi: int) = x >= 0 && doubleVal x <= hi
let testDyn (x: int) (hi: int) : int =
    check (inRange x hi) then x else -1
let testProved (x: int) : int =
    require (x >= 0 && x <= 10)
    check (inRange x 20) then x + 1 else 0
[<EntryPoint>]
let main () : int =
    let a = testDyn 4 10
    let b = testDyn 6 10
    let c = testProved 7
    Console.writeln (Format.int (a * 100 + (b + 2) * 10 + c))
    0
"@ "418" "@clef_doubleVal|@clef_inRange"

# P2-02: Module-level prove let + prove let rec with decreases, 0 emitted symbols!
Expect-PassAndRun "P2_02_ModuleProveLetAndRec" @"
module M
prove let specScale (n: int) : int = n * 2
prove let rec sumTo (n: int) : int =
    require (n >= 0)
    decreases n
    if n = 0 then 0 else n + sumTo (n - 1)
let doubleIt (x: int) : int =
    require (x >= 0 && x <= 100)
    ensure fun r -> r = specScale x
    x + x
prove checkSum3 () =
    ensure (sumTo 3 = 6)
    ()
[<EntryPoint>]
let main () : int =
    Console.writeln (Format.int (doubleIt 21))
    0
"@ "42" "@clef_specScale|@clef_sumTo"

# P2-03: Function-preamble interleaved require let + require + ensure (entry-state snapshot!)
Expect-PassAndRun "P2_03_PreambleRequireLetAndEnsure" @"
module M
let incSlot (arr: int array) (i: int) : int =
    require (0 <= i && i < arr.Length)
    require let v = arr.[i]
    require (v >= 0 && v < 1000)
    ensure fun r -> r = v + 1
    arr.[i] <- arr.[i] + 1
    arr.[i]
[<EntryPoint>]
let main () : int =
    let a = mutable [ 10; 20; 30 ]
    let r = incSlot a 1
    Console.writeln (Format.int r)
    0
"@ "21"

# P2-04: Local tuple require let & prove let
Expect-PassAndRun "P2_04_LocalTupleRequireLetAndProveLet" @"
module M
let f (x: int) : int =
    require (x >= 0 && x <= 100)
    require let (lo, hi) = (x, x + 10)
    prove let (a, b) = (lo + 1, hi + 1)
    prove (a < b)
    check (lo >= 0 && hi <= 110) then x + 5 else 0
let g (x: int) : int =
    require (x >= -100 && x <= 100)
    require let (lo, hi) = (x, x + 5)
    check (lo > 0 && hi > 5) then x else -1
[<EntryPoint>]
let main () : int =
    Console.writeln (Format.int (f 10 + g 3 + g (-2)))
    0
"@ "17"

# P2-05: Local erased function helpers (require let f x = ... & prove let g x = ...)
Expect-PassAndRun "P2_05_LocalErasedFnHelper" @"
module M
let compute (x: int) : int =
    require (x >= -50 && x <= 50)
    require let bumped (k: int) : int = k + 1
    prove let doubled (k: int) : int = k + k
    prove (doubled 5 = 10)
    check (bumped x > 0) then x else -1
[<EntryPoint>]
let main () : int =
    Console.writeln (Format.int (compute 4 + compute (-5)))
    0
"@ "3" "@clef_bumped|@clef_doubled"

# P2-06: Loop-preamble require let interleaved with invariant & decreases
Expect-Pass "P2_06_LoopPreambleRequireLet" @"
module M
let countUp (n: int) : int =
    require (n >= 0 && n <= 100)
    let mutable i = 0
    while i < n do
        require let rem = n - i
        invariant (0 <= i && i <= n && rem >= 0)
        decreases rem
        i <- i + 1
    i
"@

# P2-07: Runtime code cannot call require let or prove let -> CCS8485
Expect-Fail "P2_07_RuntimeCannotCallRequireLet" @"
module M
require let helper (x: int) : int = x + 1
let bad (x: int) : int = helper x
"@ "CCS8485"

# P2-08: check / require let (tier 2) forbids calling prove let -> CCS8485
Expect-Fail "P2_08_CheckTier2ForbidsProveLet" @"
module M
prove let ghost (x: int) : int = x + 1
let bad (x: int) : int =
    check (ghost x > 0) then 1 else 0
"@ "CCS8485"

# P2-09: require let rec is forbidden -> CCS8484
Expect-Fail "P2_09_RequireLetRecForbidden" @"
module M
require let rec bad (n: int) : int =
    if n <= 0 then 0 else bad (n - 1)
"@ "CCS8484"

# P2-10: prove let rec missing explicit return type -> CCS8484
Expect-Fail "P2_10_ProveLetRecMissingRetAnn" @"
module M
prove let rec bad (n: int) =
    decreases n
    if n <= 0 then 0 else bad (n - 1)
"@ "CCS8484"

# P2-11: require let mutable is forbidden -> CCS8480
Expect-Fail "P2_11_RequireLetMutableForbidden" @"
module M
let bad (x: int) : int =
    require let mutable y = x
    x
"@ "CCS8480"

# P2-12: Anti-divergence: mutable variable modified between require let and check -> CCS8484
Expect-Fail "P2_12_AntiDivergenceMutatedBeforeCheck" @"
module M
let bad (x: int) : int =
    let mutable m = x
    require let r = m + 1
    m <- 999
    check (r > 0) then 1 else 0
"@ "CCS8484"

# P2-13: Anti-shadowing: variable shadowed between require let and check -> CCS8484
Expect-Fail "P2_13_AntiShadowingBeforeCheck" @"
module M
let bad (x: int) : int =
    require let r = x + 1
    let x = 999
    check (r > 0) then 1 else 0
"@ "CCS8484"

# P2-14: Local require let wrapping arithmetic MUST NOT elide in check!
Expect-PassAndRun "P2_14_RequireLetWrappingArithNoElision" @"
module M
let testWrap (x: int) : int =
    require let y = x + 1
    check (y > x) then 1 else 99
[<EntryPoint>]
let main () : int =
    let maxI64 = 9223372036854775807
    Console.writeln (Format.int (testWrap maxI64))
    0
"@ "99"

# P2-15: Signature with require predicate, require let, and prove let
Expect-Pass "P2_15_SignatureRequireLetAndProveLet" @"
module M
signature S =
    require inBounds (x: int) : bool
    require let bump (x: int) : int
    prove let spec (x: int) : int
    val useIt : int -> int
end
module Impl : S =
    require inBounds (x: int) = x >= 0
    require let bump (x: int) : int = x + 1
    prove let spec (x: int) : int = x + 1
    let useIt (x: int) : int =
        require (inBounds x && x < 100)
        ensure fun r -> r = spec x
        x + 1
"@

# P2-16: Local erased helper calling enclosing owner -> CCS8486
Expect-Fail "P2_16_LocalErasedBackCallRejected" @"
module M
let outer (x: int) : int =
    prove let sneaky (y: int) : int = outer y
    prove (sneaky x = x)
    x
"@ "CCS8486"

Remove-Item -Recurse -Force $tmpRoot -ErrorAction SilentlyContinue
Write-Host "=== Phase 2 R2G Summary: $passed passed, $failed failed ==="
if ($failed -gt 0) { exit 1 }
