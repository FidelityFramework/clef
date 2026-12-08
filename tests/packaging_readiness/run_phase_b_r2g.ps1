param(
    [string]$ClefExe = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef.exe'),
    [switch]$SkipRanvierBaseline
)

$ErrorActionPreference = 'Stop'
$passed = 0
$failed = 0

function Pass([string]$id, [string]$msg) {
    Write-Host "[PASS] $id : $msg"
    $script:passed++
}
function Fail([string]$id, [string]$msg) {
    Write-Host "[FAIL] $id : $msg"
    $script:failed++
}

$tmpRoot = Join-Path $env:TEMP ("clef_phase_b_r2g_" + [guid]::NewGuid().ToString('N').Substring(0,8))
New-Item -ItemType Directory -Path $tmpRoot -Force | Out-Null
$gitCacheTestPrefix = Join-Path $env:LOCALAPPDATA 'Clef\packages\git\GreeterLibPB03-'

try {
    Write-Host "========================================================================"
    Write-Host "  Phase B Packaging & Workspace Lifecycle R2G Suite (PB_01 .. PB_06)"
    Write-Host "  Compiler: $ClefExe"
    Write-Host "========================================================================"

    if (-not (Test-Path $ClefExe)) {
        throw "Compiler not found at $ClefExe"
    }

    # ------------------------------------------------------------------------
    # PB_01: clef new --lib, clef new --bin, clef init, clef build, clef run, clef check
    # ------------------------------------------------------------------------
    $pb1 = Join-Path $tmpRoot 'pb01'
    New-Item -ItemType Directory -Path $pb1 -Force | Out-Null

    $libDir = Join-Path $pb1 'MathLib'
    $out = (& $ClefExe new --lib $libDir 2>&1 | Out-String)
    if ($LASTEXITCODE -eq 0 -and (Test-Path (Join-Path $libDir 'MathLib.fidproj')) -and (Test-Path (Join-Path $libDir 'src\Lib.clef'))) {
        $chkLib = (& $ClefExe check $libDir 2>&1 | Out-String)
        $bldLib = (& $ClefExe build $libDir 2>&1 | Out-String)
        if ($LASTEXITCODE -eq 0 -and $chkLib -match 'check: OK') {
            Pass 'PB_01a' 'clef new --lib + clef check + clef build succeeded'
        } else {
            Fail 'PB_01a' "lib check/build failed: chk=$chkLib bld=$bldLib"
        }
    } else {
        Fail 'PB_01a' "clef new --lib failed: rc=$LASTEXITCODE out=$out"
    }

    $binDir = Join-Path $pb1 'HelloApp'
    $out = (& $ClefExe new --bin $binDir 2>&1 | Out-String)
    if ($LASTEXITCODE -eq 0 -and (Test-Path (Join-Path $binDir 'HelloApp.fidproj')) -and (Test-Path (Join-Path $binDir 'src\Main.clef'))) {
        $bldBin = (& $ClefExe build $binDir 2>&1 | Out-String)
        $bldCode = $LASTEXITCODE
        $runBin = (& $ClefExe run $binDir 2>&1 | Out-String)
        $runCode = $LASTEXITCODE
        if ($bldCode -eq 0 -and $runCode -eq 0 -and (Test-Path (Join-Path $binDir 'build\HelloApp.exe')) -and $runBin -match 'Hello from HelloApp!') {
            Pass 'PB_01b' 'clef new --bin + clef build + clef run succeeded'
        } else {
            Fail 'PB_01b' "bin build/run failed: bldCode=$bldCode runCode=$runCode runOut=$runBin"
        }
        # Verify non-zero exit code propagation in clef run
        @"
module HelloApp

[<EntryPoint>]
let main (_: string array) : int =
    7
"@ | Set-Content (Join-Path $binDir 'src\Main.clef')
        $null = (& $ClefExe run $binDir 2>&1 | Out-String)
        if ($LASTEXITCODE -eq 7) {
            Pass 'PB_01c' 'clef run propagated child exit code 7 accurately'
        } else {
            Fail 'PB_01c' "Expected exit code 7 from clef run, got $LASTEXITCODE"
        }
    } else {
        Fail 'PB_01b' "clef new --bin failed: rc=$LASTEXITCODE out=$out"
    }

    $initDir = Join-Path $pb1 'InitProj'
    New-Item -ItemType Directory -Path $initDir -Force | Out-Null
    Push-Location $initDir
    try {
        $initOut = (& $ClefExe init --bin 2>&1 | Out-String)
        $initRc = $LASTEXITCODE
        $chkInit = (& $ClefExe check 2>&1 | Out-String)
        $chkInitRc = $LASTEXITCODE
        $runInit = (& $ClefExe run 2>&1 | Out-String)
        $runInitRc = $LASTEXITCODE
        if ($initRc -eq 0 -and $chkInitRc -eq 0 -and $runInitRc -eq 0 -and (Test-Path 'App.fidproj') -and (Test-Path 'src\Main.clef') -and $runInit -match 'Hello from App!') {
            Pass 'PB_01d' 'clef init + CWD auto-discovery clef check + clef run succeeded'
        } else {
            Fail 'PB_01d' "clef init flow failed: initRc=$initRc chkRc=$chkInitRc runRc=$runInitRc out=$initOut / $runInit"
        }
    } finally {
        Pop-Location
    }

    # ------------------------------------------------------------------------
    # PB_02: [workspace] root + [workspace.dependencies] ({ workspace = true })
    #        multi-package clef build, clef check, clef test
    # ------------------------------------------------------------------------
    $pb2 = Join-Path $tmpRoot 'pb02_ws'
    New-Item -ItemType Directory -Path (Join-Path $pb2 'packages\CoreLib'), (Join-Path $pb2 'packages\App'), (Join-Path $pb2 'packages\AppTests') -Force | Out-Null

    @"
[workspace]
name = "DemoWorkspace"
version = "0.1.0"
members = [
    "packages/App/App.fidproj",
    "packages/AppTests/AppTests.fidproj",
    "packages/CoreLib/CoreLib.fidproj"
]

[workspace.dependencies]
CoreLib = { path = "packages/CoreLib/CoreLib.fidproj" }
"@ | Set-Content (Join-Path $pb2 'clef.workspace.toml')

    @"
[package]
name = "CoreLib"
version = "0.2.0"
[compilation]
target = "library"
[build]
output_kind = "library"
sources = ["CoreLib.clef"]
"@ | Set-Content (Join-Path $pb2 'packages\CoreLib\CoreLib.fidproj')

    @"
module CoreLib

let triple (x: int) : int =
    require (x >= -100000 && x <= 100000)
    ensure fun r -> r = x * 3
    x * 3
"@ | Set-Content (Join-Path $pb2 'packages\CoreLib\CoreLib.clef')

    @"
[package]
name = "App"
version = "0.2.0"
[dependencies]
CoreLib = { workspace = true }
[build]
output_kind = "executable"
sources = ["App.clef"]
"@ | Set-Content (Join-Path $pb2 'packages\App\App.fidproj')

    @"
module App
open CoreLib

[<EntryPoint>]
let main (_: string array) : int =
    Console.writeln (Format.int (triple 14))
    0
"@ | Set-Content (Join-Path $pb2 'packages\App\App.clef')

    @"
[package]
name = "AppTests"
version = "0.2.0"
[dependencies]
CoreLib = { workspace = true }
[build]
output_kind = "executable"
sources = ["AppTests.clef"]
"@ | Set-Content (Join-Path $pb2 'packages\AppTests\AppTests.fidproj')

    @"
module AppTests
open CoreLib

[<EntryPoint>]
let main (_: string array) : int =
    if triple 14 = 42 && triple 0 = 0 then
        Console.writeln "PASSED: 2"
        0
    else
        Console.writeln "FAILED"
        1
"@ | Set-Content (Join-Path $pb2 'packages\AppTests\AppTests.clef')

    $wsChk = (& $ClefExe check $pb2 2>&1 | Out-String)
    $wsChkRc = $LASTEXITCODE
    $wsBld = (& $ClefExe build $pb2 2>&1 | Out-String)
    $wsBldRc = $LASTEXITCODE
    $wsTst = (& $ClefExe test $pb2 2>&1 | Out-String)
    $wsTstRc = $LASTEXITCODE
    if ($wsChkRc -eq 0 -and $wsBldRc -eq 0 -and $wsTstRc -eq 0 -and $wsChk -match 'workspace check: 3/3 passed' -and $wsBld -match 'workspace build: 3/3 succeeded' -and $wsTst -match 'test summary: 1/1 passed, 0 failed') {
        $appOut = (& (Join-Path $pb2 'packages\App\build\App.exe') 2>&1 | Out-String).Trim()
        if ($appOut -eq '42') {
            Pass 'PB_02a' 'Workspace check (3/3), build (3/3), test (1/1) & { workspace = true } dep resolution passed'
        } else {
            Fail 'PB_02a' "App.exe output mismatch: expected 42, got '$appOut'"
        }
    } else {
        Fail 'PB_02a' "Workspace commands failed: chkRc=$wsChkRc bldRc=$wsBldRc tstRc=$wsTstRc`nCHK=$wsChk`nBLD=$wsBld`nTST=$wsTst"
    }

    # Verify clef test fails non-zero when a test fails
    @"
module AppTests
open CoreLib

[<EntryPoint>]
let main (_: string array) : int =
    1
"@ | Set-Content (Join-Path $pb2 'packages\AppTests\AppTests.clef')
    $wsTstFail = (& $ClefExe test $pb2 2>&1 | Out-String)
    if ($LASTEXITCODE -ne 0 -and $wsTstFail -match '1 failed') {
        Pass 'PB_02b' 'clef test returned non-zero on failing test suite'
    } else {
        Fail 'PB_02b' "Expected non-zero test failure, rc=$LASTEXITCODE out=$wsTstFail"
    }

    # ------------------------------------------------------------------------
    # PB_03: Local bare Git repo { git = "...", rev = "..." } resolved via
    #        clef restore into offline cache + clef.lock SHA-256 + compile & run
    # ------------------------------------------------------------------------
    $pb3 = Join-Path $tmpRoot 'pb03_git'
    $bareRepo = Join-Path $pb3 'greeter_bare.git'
    $seedRepo = Join-Path $pb3 'greeter_seed'
    $consumerDir = Join-Path $pb3 'GitConsumer'
    New-Item -ItemType Directory -Path $bareRepo, $seedRepo, (Join-Path $consumerDir 'src') -Force | Out-Null

    git init --bare $bareRepo 2>&1 | Out-Null
    git init $seedRepo 2>&1 | Out-Null
    git -C $seedRepo config user.email "clef@example.invalid"
    git -C $seedRepo config user.name "Clef Test"

    @"
[package]
name = "GreeterLibPB03"
version = "0.3.0"
[compilation]
target = "library"
[build]
output_kind = "library"
sources = ["Greeter.clef"]
"@ | Set-Content (Join-Path $seedRepo 'GreeterLibPB03.fidproj')

    @"
module GreeterLibPB03

let magicAnswer () : int = 42
"@ | Set-Content (Join-Path $seedRepo 'Greeter.clef')

    git -C $seedRepo add . 2>&1 | Out-Null
    git -C $seedRepo commit -m "init GreeterLibPB03" 2>&1 | Out-Null
    $gitRev = (git -C $seedRepo rev-parse HEAD).Trim()
    git -C $seedRepo push $bareRepo HEAD:refs/heads/main 2>&1 | Out-Null

    $bareUrl = $bareRepo.Replace('\', '/')
    @"
[package]
name = "GitConsumer"
version = "0.1.0"
[dependencies]
GreeterLibPB03 = { git = "$bareUrl", rev = "$gitRev" }
[build]
output_kind = "executable"
sources = ["src/Main.clef"]
"@ | Set-Content (Join-Path $consumerDir 'GitConsumer.fidproj')

    @"
module GitConsumer
open GreeterLibPB03

[<EntryPoint>]
let main (_: string array) : int =
    Console.writeln (Format.int (magicAnswer ()))
    0
"@ | Set-Content (Join-Path $consumerDir 'src\Main.clef')

    $restOut = (& $ClefExe restore $consumerDir 2>&1 | Out-String)
    $restRc = $LASTEXITCODE
    $lockPath = Join-Path $consumerDir 'clef.lock'
    $cacheCheckout = "$gitCacheTestPrefix$gitRev"
    if ($restRc -eq 0 -and (Test-Path $lockPath) -and (Test-Path $cacheCheckout)) {
        $lockText = Get-Content $lockPath -Raw
        $cachedHead = (git -C $cacheCheckout rev-parse HEAD).Trim()
        if ($lockText -match 'version = 1' -and $lockText -match 'name = "GreeterLibPB03"' -and $lockText -match "rev = `"$gitRev`"" -and $lockText -match 'sha256 = "[0-9a-f]{64}"' -and $cachedHead -eq $gitRev) {
            Pass 'PB_03a' "clef restore fetched git dep to offline cache ($cacheCheckout) and wrote deterministic clef.lock"
        } else {
            Fail 'PB_03a' "clef.lock or git HEAD mismatch: head=$cachedHead want=$gitRev`nLOCK=$lockText"
        }
    } else {
        Fail 'PB_03a' "clef restore failed: rc=$restRc out=$restOut lockExists=$(Test-Path $lockPath) cacheExists=$(Test-Path $cacheCheckout)"
    }

    $gitRunOut = (& $ClefExe run $consumerDir 2>&1 | Out-String)
    if ($LASTEXITCODE -eq 0 -and $gitRunOut -match '42') {
        Pass 'PB_03b' 'GitConsumer compiled & executed using cached git dependency (output=42)'
    } else {
        Fail 'PB_03b' "GitConsumer run failed: rc=$LASTEXITCODE out=$gitRunOut"
    }

    # Determinism + FIPS 180-4 SHA-256 bit-exactness check against reference SHA-256
    $lockHash1 = (Get-FileHash $lockPath -Algorithm SHA256).Hash
    $null = (& $ClefExe restore $consumerDir 2>&1 | Out-String)
    $lockHash2 = (Get-FileHash $lockPath -Algorithm SHA256).Hash
    $lockTextRef = Get-Content $lockPath -Raw
    $greeterBlockOk = $false
    if ($lockTextRef -match 'name = "GreeterLibPB03"[\s\S]*?sha256 = "([0-9a-f]{64})"') {
        $clefSha = $Matches[1]
        $gFidBytes = [System.IO.File]::ReadAllBytes((Join-Path $cacheCheckout 'GreeterLibPB03.fidproj'))
        $gSrcBytes = [System.IO.File]::ReadAllBytes((Join-Path $cacheCheckout 'Greeter.clef'))
        $ms = New-Object System.IO.MemoryStream
        $enc = [System.Text.Encoding]::UTF8
        $h1 = $enc.GetBytes("clef-pkg-v1`nfidproj:GreeterLibPB03.fidproj`n")
        $ms.Write($h1, 0, $h1.Length)
        $ms.Write($gFidBytes, 0, $gFidBytes.Length)
        $h2 = $enc.GetBytes("`nsrc:Greeter.clef:$($gSrcBytes.Length)`n")
        $ms.Write($h2, 0, $h2.Length)
        $ms.Write($gSrcBytes, 0, $gSrcBytes.Length)
        $h3 = $enc.GetBytes("`n")
        $ms.Write($h3, 0, $h3.Length)
        $shaObj = [System.Security.Cryptography.SHA256]::Create()
        $refSha = ([BitConverter]::ToString($shaObj.ComputeHash($ms.ToArray())).Replace('-', '').ToLowerInvariant())
        $greeterBlockOk = ($clefSha -eq $refSha)
    }
    if ($lockHash1 -eq $lockHash2 -and $greeterBlockOk) {
        Pass 'PB_03c' "clef.lock is deterministic & FIPS 180-4 SHA-256 bit-exact (lock=$lockHash1)"
    } else {
        Fail 'PB_03c' "Lockfile determinism or FIPS 180-4 mismatch: h1=$lockHash1 h2=$lockHash2 fipsOk=$greeterBlockOk"
    }

    # ------------------------------------------------------------------------
    # PB_04: clef restore --frozen passes on clean tree and fails closed (CCS8602) on tamper
    # ------------------------------------------------------------------------
    $frzClean = (& $ClefExe restore $consumerDir --frozen 2>&1 | Out-String)
    $frzCleanRc = $LASTEXITCODE
    $chkLocked = (& $ClefExe check $consumerDir --locked 2>&1 | Out-String)
    $chkLockedRc = $LASTEXITCODE
    if ($frzCleanRc -eq 0 -and $chkLockedRc -eq 0) {
        Pass 'PB_04a' 'clef restore --frozen and clef check --locked passed on clean tree'
    } else {
        Fail 'PB_04a' "Clean --frozen/--locked failed: frzRc=$frzCleanRc chkRc=$chkLockedRc out=$frzClean / $chkLocked"
    }

    # Tamper source of locked package -> MUST fail closed with CCS8602!
    Add-Content (Join-Path $consumerDir 'src\Main.clef') "`n// tampered byte"
    $frzTamper = (& $ClefExe restore $consumerDir --frozen 2>&1 | Out-String)
    $frzTamperRc = $LASTEXITCODE
    $bldTamper = (& $ClefExe build $consumerDir --locked 2>&1 | Out-String)
    $bldTamperRc = $LASTEXITCODE
    if ($frzTamperRc -ne 0 -and $frzTamper -match 'CCS8602' -and $bldTamperRc -ne 0 -and $bldTamper -match 'CCS8602') {
        Pass 'PB_04b' 'Tampered source rejected fail-closed with CCS8602 on --frozen and --locked'
    } else {
        Fail 'PB_04b' "Expected CCS8602 on tamper: frzRc=$frzTamperRc bldRc=$bldTamperRc`nFRZ=$frzTamper`nBLD=$bldTamper"
    }

    # ------------------------------------------------------------------------
    # PB_05: clef cache clean wipes .clef/cache/v1/ cleanly
    # ------------------------------------------------------------------------
    $cacheDirCheck = Join-Path $consumerDir '.clef\cache\v1'
    $hadCacheBefore = (Test-Path $cacheDirCheck) -and ((Get-ChildItem $cacheDirCheck -File -ErrorAction SilentlyContinue).Count -gt 0)
    $cleanOut = (& $ClefExe cache clean $consumerDir 2>&1 | Out-String)
    $cleanRc = $LASTEXITCODE
    $cacheGone = (-not (Test-Path $cacheDirCheck)) -or ((Get-ChildItem $cacheDirCheck -Recurse -File -ErrorAction SilentlyContinue).Count -eq 0)
    if ($hadCacheBefore -and $cleanRc -eq 0 -and $cacheGone) {
        Pass 'PB_05' "clef cache clean wiped .clef/cache/v1 cleanly ($($cleanOut.Trim()))"
    } else {
        Fail 'PB_05' "Cache clean failed: hadBefore=$hadCacheBefore rc=$cleanRc gone=$cacheGone out=$cleanOut"
    }

    # ------------------------------------------------------------------------
    # PB_06: Ranvier/clef.workspace.toml changeover benchmark (cold & warm vs run_all_tests.ps1)
    # ------------------------------------------------------------------------
    $ranvierRoot = 'C:\wk\ClefWorkspace\Ranvier'
    $ranvierWs = Join-Path $ranvierRoot 'clef.workspace.toml'
    if (-not (Test-Path $ranvierWs)) {
        Fail 'PB_06' "Missing $ranvierWs"
    } else {
        $null = (& $ClefExe cache clean $ranvierRoot 2>&1 | Out-String)

        $swBaselineMs = -1
        if (-not $SkipRanvierBaseline) {
            $sw0 = [System.Diagnostics.Stopwatch]::StartNew()
            $baseOut = (& (Join-Path $ranvierRoot 'run_all_tests.ps1') 2>&1 | Out-String)
            $sw0.Stop()
            $swBaselineMs = $sw0.ElapsedMilliseconds
            if ($LASTEXITCODE -ne 0) {
                Fail 'PB_06_baseline' "Ranvier run_all_tests.ps1 failed: $baseOut"
            }
        }

        # Clean cache again before cold clef check/test benchmark
        $null = (& $ClefExe cache clean $ranvierRoot 2>&1 | Out-String)

        $sw1 = [System.Diagnostics.Stopwatch]::StartNew()
        $rChkCold = (& $ClefExe check $ranvierRoot 2>&1 | Out-String)
        $sw1.Stop()
        $rChkColdRc = $LASTEXITCODE

        $sw2 = [System.Diagnostics.Stopwatch]::StartNew()
        $rChkWarm = (& $ClefExe check $ranvierRoot 2>&1 | Out-String)
        $sw2.Stop()
        $rChkWarmRc = $LASTEXITCODE

        # Clean cache before cold clef test
        $null = (& $ClefExe cache clean $ranvierRoot 2>&1 | Out-String)

        $sw3 = [System.Diagnostics.Stopwatch]::StartNew()
        $rTstCold = (& $ClefExe test $ranvierRoot 2>&1 | Out-String)
        $sw3.Stop()
        $rTstColdRc = $LASTEXITCODE

        $sw4 = [System.Diagnostics.Stopwatch]::StartNew()
        $rTstWarm = (& $ClefExe test $ranvierRoot 2>&1 | Out-String)
        $sw4.Stop()
        $rTstWarmRc = $LASTEXITCODE

        if ($rChkColdRc -eq 0 -and $rChkWarmRc -eq 0 -and $rTstColdRc -eq 0 -and $rTstWarmRc -eq 0 -and $rChkCold -match 'workspace check: 37/37 passed' -and $rTstCold -match 'test summary: 19/19 passed, 0 failed' -and $rTstWarm -match 'test summary: 19/19 passed, 0 failed') {
            $chkSpeedup = if ($sw2.ElapsedMilliseconds -gt 0) { [math]::Round($sw1.ElapsedMilliseconds / $sw2.ElapsedMilliseconds, 2) } else { 0 }
            $tstSpeedup = if ($sw4.ElapsedMilliseconds -gt 0) { [math]::Round($sw3.ElapsedMilliseconds / $sw4.ElapsedMilliseconds, 2) } else { 0 }
            Pass 'PB_06' ("Ranvier workspace 37/37 check & 19/19 test PASS | baseline={0}ms | check cold={1}ms warm={2}ms ({3}x) | test cold={4}ms warm={5}ms ({6}x)" -f $swBaselineMs, $sw1.ElapsedMilliseconds, $sw2.ElapsedMilliseconds, $chkSpeedup, $sw3.ElapsedMilliseconds, $sw4.ElapsedMilliseconds, $tstSpeedup)
        } else {
            Fail 'PB_06' "Ranvier workspace check/test failed: chkCold=$rChkColdRc chkWarm=$rChkWarmRc tstCold=$rTstColdRc tstWarm=$rTstWarmRc`nCHKCOLD=$rChkCold`nTSTCOLD=$rTstCold"
        }

        # Clean Ranvier workspace cache & generated package build folders so repo stays clean
        $null = (& $ClefExe cache clean $ranvierRoot 2>&1 | Out-String)
        Get-ChildItem (Join-Path $ranvierRoot 'packages') -Directory | ForEach-Object {
            $bd = Join-Path $_.FullName 'build'
            if (Test-Path $bd) { Remove-Item $bd -Recurse -Force -ErrorAction SilentlyContinue }
        }
    }

    Write-Host "========================================================================"
    Write-Host "  PHASE B R2G SUMMARY: $passed PASSED, $failed FAILED"
    Write-Host "========================================================================"
    if ($failed -gt 0) { exit 1 } else { exit 0 }
} finally {
    if (Test-Path $tmpRoot) {
        Remove-Item $tmpRoot -Recurse -Force -ErrorAction SilentlyContinue
    }
    Get-ChildItem (Join-Path $env:LOCALAPPDATA 'Clef\packages\git') -Directory -Filter 'GreeterLibPB03-*' -ErrorAction SilentlyContinue | Remove-Item -Recurse -Force -ErrorAction SilentlyContinue
}
