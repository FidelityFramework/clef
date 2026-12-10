param(
    [string]$ClefExe = "$env:LOCALAPPDATA\Clef\bin\clef.exe"
)
$ErrorActionPreference = 'Continue'
$dir = Split-Path -Parent $MyInvocation.MyCommand.Path
$outDir = Join-Path $env:TEMP ("clef_cbn_r2g_" + [Guid]::NewGuid().ToString('N').Substring(0,8))
New-Item -ItemType Directory -Force -Path $outDir | Out-Null

$passed = 0
$failed = 0

function Check-Lines($label, $actualText, [string[]]$expectedLines) {
    $actualLines = @($actualText -split "`r?`n" | Where-Object { $_ -ne '' })
    $ok = ($actualLines.Count -eq $expectedLines.Count)
    if ($ok) {
        for ($i = 0; $i -lt $expectedLines.Count; $i++) {
            if ($actualLines[$i] -ne $expectedLines[$i]) { $ok = $false; break }
        }
    }
    if ($ok) {
        Write-Host "  [PASS] $label" -ForegroundColor Green
        $script:passed++
    } else {
        Write-Host "  [FAIL] $label" -ForegroundColor Red
        Write-Host "    Expected: $($expectedLines -join ' | ')"
        Write-Host "    Actual:   $($actualLines -join ' | ')"
        $script:failed++
    }
}

function Run-Both($name, [string[]]$expectedLines) {
    $src = Join-Path $dir "$name.clef"
    $exe = Join-Path $outDir "$name.exe"
    $mjs = Join-Path $outDir "$name.mjs"
    Remove-Item -Force -ErrorAction SilentlyContinue $exe, $mjs

    # Native MLIR
    $cOut = & $ClefExe compile $src -o $exe 2>&1
    if ($LASTEXITCODE -ne 0 -or -not (Test-Path $exe)) {
        Write-Host "  [FAIL] $name (Native compile failed: $($cOut -join ' '))" -ForegroundColor Red
        $script:failed++
    } else {
        $rOut = (& $exe 2>&1) -join "`n"
        if ($LASTEXITCODE -ne 0) {
            Write-Host "  [FAIL] $name (Native exit=$LASTEXITCODE out=$rOut)" -ForegroundColor Red
            $script:failed++
        } else {
            Check-Lines "$name (Native)" $rOut $expectedLines
        }
    }

    # JSIR -> Node.js
    $jOut = & $ClefExe compile $src --target jsir -o $mjs 2>&1
    if ($LASTEXITCODE -ne 0 -or -not (Test-Path $mjs)) {
        Write-Host "  [FAIL] $name (JSIR compile failed: $($jOut -join ' '))" -ForegroundColor Red
        $script:failed++
    } else {
        $nOut = (& node $mjs 2>&1) -join "`n"
        if ($LASTEXITCODE -ne 0) {
            Write-Host "  [FAIL] $name (JSIR exit=$LASTEXITCODE out=$nOut)" -ForegroundColor Red
            $script:failed++
        } else {
            Check-Lines "$name (JSIR)" $nOut $expectedLines
        }
    }
}

Write-Host "=== Call-by-Need Globals & Eager Frontiers R2G Suite ===" -ForegroundColor Cyan
Run-Both "CBN_01_UnusedNeverRuns" @("OK_MAIN")
Run-Both "CBN_02_MemoizedExactOnce" @("INIT_INT","INIT_FLOAT","INIT_BOOL","INIT_STR","INIT_ARR","INIT_DU","INIT_FN","INIT_CFG","ALL_OK")
Run-Both "CBN_03_DemandOrderChain" @("START","INIT_SECOND","INIT_FIRST","END")
Run-Both "CBN_04_EagerStartupOrder" @("EAGER_A","EAGER_UNUSED","EAGER_B","EAGER_C","MAIN","DEFERRED","OK")
Run-Both "CBN_05_LocalEagerFrontiers" @("W1","W2","W3","W4","W5","LOCAL_EAGER_OK")
Run-Both "CBN_06_TrivialConstsZeroMemo" @("CONST_OK")
Run-Both "CBN_07_AdversarialEdgeCases" @("BOOT_UNIT","MAIN_START","INIT_OPS_MUL","INIT_INF","LOOP_1","LOOP_2","LOOP_3","EDGE_OK")

# MLIR inspection: CBN_06 must have ZERO memo globals
$mlir06 = Join-Path $outDir "CBN_06.mlir"
Remove-Item -Force -ErrorAction SilentlyContinue $mlir06
$mOut = & $ClefExe compile (Join-Path $dir "CBN_06_TrivialConstsZeroMemo.clef") --emit-mlir -o $mlir06 2>&1
if ($LASTEXITCODE -ne 0 -or -not (Test-Path $mlir06)) {
    Write-Host "  [FAIL] CBN_06 MLIR emit failed" -ForegroundColor Red
    $failed++
} else {
    $txt = Get-Content -Raw $mlir06
    if ($txt -match '__clef_memo_') {
        Write-Host "  [FAIL] CBN_06 MLIR unexpectedly contains __clef_memo_ globals" -ForegroundColor Red
        $failed++
    } else {
        Write-Host "  [PASS] CBN_06 MLIR has zero memo globals for trivial constants" -ForegroundColor Green
        $passed++
    }
}

Write-Host "=== Summary: $passed passed, $failed failed ===" -ForegroundColor Cyan
if ($failed -gt 0) { exit 1 } else { exit 0 }
