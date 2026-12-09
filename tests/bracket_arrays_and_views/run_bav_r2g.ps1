param(
    [string]$ClefExe = "$env:LOCALAPPDATA\Clef\bin\clef.exe"
)
$ErrorActionPreference = 'Continue'
$dir = Split-Path -Parent $MyInvocation.MyCommand.Path
$outDir = Join-Path $env:TEMP ("clef_bav_r2g_" + [Guid]::NewGuid().ToString('N').Substring(0,8))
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

function Run-Both($name, [string[]]$expectedLines, [switch]$CheckAnalysis) {
    $src = Join-Path $dir "$name.clef"
    $exe = Join-Path $outDir "$name.exe"
    $mjs = Join-Path $outDir "$name.mjs"
    Remove-Item -Force -ErrorAction SilentlyContinue $exe, $mjs

    if ($CheckAnalysis) {
        $aOut = (& $ClefExe compile $src --check-only --analysis 2>&1) -join "`n"
        if ($LASTEXITCODE -ne 0 -or ($aOut -match 'violated:\s*[1-9]')) {
            Write-Host "  [FAIL] $name (Analysis failed: $aOut)" -ForegroundColor Red
            $script:failed++
        } else {
            Write-Host "  [PASS] $name (Analysis 0 violated)" -ForegroundColor Green
            $script:passed++
        }
    }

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

function Run-Neg($name, [string]$expectedCode) {
    $src = Join-Path $dir "$name.clef"
    $out = (& $ClefExe compile $src --check-only --analysis 2>&1) -join "`n"
    $rc = $LASTEXITCODE
    if ($rc -eq 0) {
        Write-Host "  [FAIL] $name (Expected $expectedCode error, got exit 0!)" -ForegroundColor Red
        $script:failed++
    } elseif ($out -match 'CCS0010') {
        Write-Host "  [FAIL] $name (Unexpected syntax error CCS0010 instead of $expectedCode`: $out)" -ForegroundColor Red
        $script:failed++
    } elseif ($out -notmatch [regex]::Escape($expectedCode)) {
        Write-Host "  [FAIL] $name (Expected $expectedCode, got exit=${rc}: $out)" -ForegroundColor Red
        $script:failed++
    } else {
        Write-Host "  [PASS] $name ($expectedCode)" -ForegroundColor Green
        $script:passed++
    }
}

Write-Host "=== RFC 0005 Bracket Native Array & View Literals R2G Suite ===" -ForegroundColor Cyan

# Positive E2E + Analysis
Run-Both "BAV_01_LiteralsReadOnlyAndMutable" @(
    "const=40 empty=0 names=beta w=2",
    "ro=2 a1=3 a2=hi a3=66 mapE=0",
    "rebind=8 mutE=99 both=12 nE=0 nF=2"
) -CheckAnalysis

Run-Both "BAV_03_ZeroCopySlicingAndViews" @(
    "s1=3 s2=3 s3=3 sAll=5 sEmpty=0 ch=300",
    "owned=300,10,40,300,300 live=333",
    "boxed=3 sv1=BB strSum=6 fvLen=3 b1=98 bv=97 gm=77"
) -CheckAnalysis

Run-Both "BAV_05_HeadTailViewDestructuringAndProofs" @(
    "sum=15 f=0,7,60 n=109,202,9 cs=22 mut=99"
) -CheckAnalysis

Run-Both "BAV_07_ComprehensionsAndAmbientBounds" @(
    "r1=5:5 r2=5:8 r3=6:0",
    "d=40 fv=31 idx=11 ifb=1,0 ev=3",
    "cy=42 ly=60 yb=5:9 cap=102 mc=88 ea=9"
) -CheckAnalysis

Run-Both "BAV_08_ListsEmptyAndListOf" @(
    "s1=6 s2=63 len=2 le=0 em=0 sm=3",
    "eq=True,True,True ch=1 box=7 bi=1"
) -CheckAnalysis

Run-Both "BAV_09_LegacyPipeDeprecation" @(
    "legacy=24"
)

Run-Both "BAV_10_ClosedSetAndCeIntegration" @(
    "h=12,2,11,98 l=3,2,3,3,1",
    "a=ok,0 m=30,200 bag=2232"
) -CheckAnalysis

# Structural MLIR & Warning Assertions
$mlir01 = Join-Path $outDir "BAV_01.mlir"
$m01Out = & $ClefExe compile (Join-Path $dir "BAV_01_LiteralsReadOnlyAndMutable.clef") --emit-mlir -o $mlir01 2>&1
if ($LASTEXITCODE -eq 0 -and (Test-Path $mlir01)) {
    $txt01 = Get-Content -Raw $mlir01
    if (($txt01 -match 'memref\.global "private" constant @__clef_arr_') -and ($txt01 -notmatch '__clef_memo_.*constTable')) {
        Write-Host "  [PASS] BAV_01 MLIR Flash constant array & zero constTable memo" -ForegroundColor Green
        $passed++
    } else {
        Write-Host "  [FAIL] BAV_01 MLIR missing Flash constant array or unexpected memo" -ForegroundColor Red
        $failed++
    }
} else {
    Write-Host "  [FAIL] BAV_01 MLIR emit failed" -ForegroundColor Red
    $failed++
}

$mlir03 = Join-Path $outDir "BAV_03.mlir"
$m03Out = & $ClefExe compile (Join-Path $dir "BAV_03_ZeroCopySlicingAndViews.clef") --emit-mlir -o $mlir03 2>&1
if ($LASTEXITCODE -eq 0 -and (Test-Path $mlir03) -and ((Get-Content -Raw $mlir03) -match 'memref\.subview')) {
    Write-Host "  [PASS] BAV_03 MLIR emits zero-copy memref.subview" -ForegroundColor Green
    $passed++
} else {
    Write-Host "  [FAIL] BAV_03 MLIR missing memref.subview" -ForegroundColor Red
    $failed++
}

$w09Out = (& $ClefExe compile (Join-Path $dir "BAV_09_LegacyPipeDeprecation.clef") --check-only 2>&1) -join "`n"
if ($LASTEXITCODE -eq 0 -and ($w09Out -match 'CCS8520')) {
    Write-Host "  [PASS] BAV_09 emits non-fatal CCS8520 warning" -ForegroundColor Green
    $passed++
} else {
    Write-Host "  [FAIL] BAV_09 expected exit 0 + CCS8520 warning (rc=$LASTEXITCODE out=$w09Out)" -ForegroundColor Red
    $failed++
}

# Negative Exact-Code Matrix (22 cases)
Run-Neg "BAV_02a_Neg_LocalRoWrite" "CCS8020"
Run-Neg "BAV_02b_Neg_ImmutRebind" "CCS8020"
Run-Neg "BAV_02c_Neg_ShadowedRoWrite" "CCS8020"
Run-Neg "BAV_02d_Neg_ModuleGlobalRoWrite" "CCS8020"
Run-Neg "BAV_02e_Neg_PassRoToMutateFn" "CCS8022"
Run-Neg "BAV_02f_Neg_PassRoToMutateLambda" "CCS8022"
Run-Neg "BAV_02g_Neg_BlitIntoRo" "CCS8020"
Run-Neg "BAV_02h_Neg_RecFieldThroughRoArr" "CCS8022"
Run-Neg "BAV_04a_Neg_WriteRoSlice" "CCS8020"
Run-Neg "BAV_04b_Neg_WriteRoView" "CCS8020"
Run-Neg "BAV_04c_Neg_WidenRoViewToView" "CCS8022"
Run-Neg "BAV_04d_Neg_StaticOobSlice" "CCS8350"
Run-Neg "BAV_04e_Neg_NegativeSlice" "CCS8350"
Run-Neg "BAV_06a_Neg_WriteConsTailOfRo" "CCS8020"
Run-Neg "BAV_06b_Neg_NonExhaustiveContiguous" "CCS8521"
Run-Neg "BAV_06c_Neg_AmbiguousUnannotatedCons" "CCS8522"
Run-Neg "BAV_06d_Neg_EmptyBracketOnList" "CCS0001"
Run-Neg "BAV_07n_Neg_ZeroStepRange" "CCS8350"
Run-Neg "BAV_08n1_Neg_BracketAsList" "CCS0001"
Run-Neg "BAV_08n2_Neg_ConsOnArray" "CCS0001"
Run-Neg "BAV_10n1_Neg_UnconstrainedEmptyClosedSet" "CCS8506"
Run-Neg "BAV_10n2_Neg_OuterEmptyUntouchable" "CCS8505"

Write-Host "=== Summary: $passed passed, $failed failed ===" -ForegroundColor Cyan
if ($failed -gt 0) { exit 1 } else { exit 0 }
