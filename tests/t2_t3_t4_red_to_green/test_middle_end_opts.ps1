$ErrorActionPreference = 'Stop'
$clef = 'C:\wk\ClefWorkspace\Composer\.artifacts\clef.exe'
$workDir = Join-Path $env:TEMP 'clef_p2b_middle_end'
New-Item -ItemType Directory -Force -Path $workDir | Out-Null

$pass = 0
$fail = 0

function Run-OptTest([string]$name, [string]$src, [int]$expectedExit, [string[]]$mustMatch, [string[]]$mustNotMatch) {
    $srcPath = Join-Path $workDir "$name.clef"
    $mlirPath = Join-Path $workDir "$name.mlir"
    $exePath = Join-Path $workDir "$name.exe"
    [System.IO.File]::WriteAllText($srcPath, $src, [System.Text.UTF8Encoding]::new($false))
    $irOut = & $clef compile $srcPath --emit-ir -o $mlirPath 2>&1
    if ($LASTEXITCODE -ne 0) {
        Write-Host "[RED] $name :: --emit-ir failed: $irOut" -ForegroundColor Red
        $script:fail++
        return
    }
    $mlir = [System.IO.File]::ReadAllText($mlirPath)
    foreach ($p in $mustMatch) {
        if ($mlir -notmatch $p) {
            Write-Host "[RED] $name :: MLIR missing expected pattern '$p'" -ForegroundColor Red
            $script:fail++
            return
        }
    }
    foreach ($p in $mustNotMatch) {
        if ($mlir -match $p) {
            Write-Host "[RED] $name :: MLIR unexpectedly matched '$p'" -ForegroundColor Red
            $script:fail++
            return
        }
    }
    $binOut = & $clef compile $srcPath -o $exePath 2>&1
    if ($LASTEXITCODE -ne 0) {
        Write-Host "[RED] $name :: native compile failed: $binOut" -ForegroundColor Red
        $script:fail++
        return
    }
    & $exePath
    $rc = $LASTEXITCODE
    if ($rc -ne $expectedExit) {
        Write-Host "[RED] $name :: exit=$rc expected=$expectedExit" -ForegroundColor Red
        $script:fail++
        return
    }
    Write-Host "[GREEN] $name (exit=$rc, MLIR verified)" -ForegroundColor Green
    $script:pass++
}

# 1. Soft-delete Reachable bitset dead-function elision: deadHelper elided, liveHelper & indirectTarget preserved!
Run-OptTest "P2B_01_ReachableDeadFnElision" @"
module T
let deadHelper (x: int) : int =
    x * 17 + 3

let indirectTarget (x: int) : int =
    x + 10

let applyFn (f: int -> int) (v: int) : int =
    f v

let liveHelper (x: int) : int =
    applyFn indirectTarget x

[<EntryPoint>]
let main (_: string array) : int =
    liveHelper 32
"@ 42 @('@clef_liveHelper', '@clef_indirectTarget') @('@clef_deadHelper')

# 2. SSA loop-carried induction variable for `for` loops (zero memref.alloca for loop counter!)
Run-OptTest "P2B_02_ForLoopSsaInduction" @"
module T
let sumFor (n: int) : int =
    let mutable acc = 0
    for i = 1 to n do
        acc <- acc + i
    for j = n downto 1 do
        acc <- acc + j
    acc

[<EntryPoint>]
let main (_: string array) : int =
    let r = sumFor 6
    if r = 42 then 42 else r
"@ 42 @('scf\.while\s+\(%v[0-9]+\s*=\s*%v[0-9]+\)\s*:\s*\(i64\)\s*->\s*\(i64\)') @()

# 3. Guarded power-of-2 `/` and `%` strength reduction on proved non-negative expressions!
Run-OptTest "P2B_03_Pow2DivRemNonNeg" @"
module T
let calc (x: int) : int =
    let m = x &&& 255
    let q = m / 8
    let r = m % 16
    q + r

[<EntryPoint>]
let main (_: string array) : int =
    let v = calc 199
    if v = (199 / 8) + (199 % 16) then 51 else v
"@ 51 @('arith\.shrui', 'arith\.andi') @('arith\.divsi', 'arith\.remsi')

# 4. Signed negative `/` and `%` MUST NOT be mis-reduced to shift/mask (preserves -3 / 4 = 0, -3 % 4 = -3)!
Run-OptTest "P2B_04_SignedNegDivRemSafe" @"
module T
let negDivRem (x: int) : int =
    let q = x / 4
    let r = x % 4
    q * 10 + r

[<EntryPoint>]
let main (_: string array) : int =
    let v = negDivRem (-3)
    if v = -3 then 63 else 1
"@ 63 @('arith\.divsi', 'arith\.remsi') @()

# 5. PHG_T4_NO_FASTMATH & PHG_T4_BRANCHLESS preserved (zero fastmath flags, Bits.select -> arith.select)
Run-OptTest "P2B_05_T4Preservation" @"
module T
let ctPick (cond: bool) (a: int) (b: int) : int =
    Bits.select cond a b

[<EntryPoint>]
let main (_: string array) : int =
    let r = ctPick true 40 99 + ctPick false 99 2
    if r = 42 then 74 else r
"@ 74 @('arith\.select') @('fastmath')

Write-Host "=== MIDDLE-END OPT SUITE: $pass GREEN / $fail RED ==="
if ($fail -gt 0) { exit 1 }
exit 0
