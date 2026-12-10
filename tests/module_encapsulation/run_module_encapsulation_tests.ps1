param(
    [string]$ClefExe = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef.exe')
)

$ErrorActionPreference = 'Continue'
$suiteDir = Split-Path -Parent $MyInvocation.MyCommand.Path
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

$tmpDir = Join-Path $env:TEMP ("clef_me_r2g_" + [guid]::NewGuid().ToString('N').Substring(0, 8))
New-Item -ItemType Directory -Path $tmpDir -Force | Out-Null

try {
    Write-Host "========================================================================"
    Write-Host "  Module Encapsulation & DeclOpen R2G Suite (ME_01 .. ME_07)"
    Write-Host "  Compiler: $ClefExe"
    Write-Host "========================================================================"

    # ME_01: open nested module & execute native binary
    $me1Exe = Join-Path $tmpDir 'me01.exe'
    $me1Src = Join-Path $suiteDir 'ME_01_OpenNestedModule.clef'
    $me1Out = (& $ClefExe compile $me1Src --no-cache -o $me1Exe 2>&1 | Out-String)
    if ($LASTEXITCODE -eq 0 -and (Test-Path $me1Exe)) {
        & $me1Exe
        if ($LASTEXITCODE -eq 0) {
            Pass 'ME_01' 'open MathOps unqualified add1 41 = 42 compiled and exited 0'
        } else {
            Fail 'ME_01' "Binary exited with code $LASTEXITCODE"
        }
    } else {
        Fail 'ME_01' "Compile failed (rc=$LASTEXITCODE): $($me1Out.Trim())"
    }

    # ME_02: open sealed module must still block private member with CCS8460
    $me2Src = Join-Path $suiteDir 'ME_02_Neg_PrivateMemberBlocked.clef'
    $me2Out = (& $ClefExe compile $me2Src --check-only --no-cache 2>&1 | Out-String)
    if ($LASTEXITCODE -ne 0 -and $me2Out -match 'CCS8460') {
        Pass 'ME_02' 'open Secret still rejects secretHelper with CCS8460'
    } else {
        Fail 'ME_02' "Expected non-zero exit + CCS8460, rc=$LASTEXITCODE out=$($me2Out.Trim())"
    }

    # ME_03: open sealed module must still enforce abstract type opacity with CCS8461
    $me3Src = Join-Path $suiteDir 'ME_03_Neg_OpaqueTypeBlocked.clef'
    $me3Out = (& $ClefExe compile $me3Src --check-only --no-cache 2>&1 | Out-String)
    if ($LASTEXITCODE -ne 0 -and $me3Out -match 'CCS8461') {
        Pass 'ME_03' 'open HandleMod still rejects direct field access on abstract Handle with CCS8461'
    } else {
        Fail 'ME_03' "Expected non-zero exit + CCS8461, rc=$LASTEXITCODE out=$($me3Out.Trim())"
    }

    # ME_04: open in FileA must work while not leaking past DeclModHdr into FileB
    $me4Proj = Join-Path $suiteDir 'ME_04_OpenDoesNotLeakAcrossFile\ME_04.fidproj'
    $me4Out = (& $ClefExe compile $me4Proj --check-only --no-cache 2>&1 | Out-String)
    if ($LASTEXITCODE -ne 0 -and ($me4Out -match 'FileB') -and ($me4Out -match 'helperFn') -and -not ($me4Out -match 'FileA')) {
        Pass 'ME_04' 'open LocalMod works in FileA and does not leak past DeclModHdr into FileB'
    } else {
        Fail 'ME_04' "Expected unresolved helperFn ONLY in FileB, rc=$LASTEXITCODE out=$($me4Out.Trim())"
    }

    # ME_05: leaf inline across module (both qualified FastLeaf.inc and open FastLeaf; inc)
    $me5Src = Join-Path $suiteDir 'ME_05_LeafInlineAcrossModule.clef'
    $me5Ir  = (& $ClefExe compile $me5Src --emit-ir --no-cache 2>&1 | Out-String)
    $me5Rc  = $LASTEXITCODE
    if ($me5Rc -eq 0) {
        $modCalls = ([regex]::Matches($me5Ir, 'func\.call @clef_m\d+_')).Count
        $me5Exe = Join-Path $tmpDir 'me05.exe'
        $me5BinOut = (& $ClefExe compile $me5Src --no-cache -o $me5Exe 2>&1 | Out-String)
        $binOk = ($LASTEXITCODE -eq 0 -and (Test-Path $me5Exe))
        $runRc = -1
        if ($binOk) {
            & $me5Exe
            $runRc = $LASTEXITCODE
        }
        if ($modCalls -eq 0 -and $runRc -eq 0) {
            Pass 'ME_05' '0 func.call @clef_m<id>_ in emitted MLIR and native exec returned 0'
        } else {
            Fail 'ME_05' "modCalls=$modCalls binOk=$binOk runRc=$runRc"
        }
    } else {
        Fail 'ME_05' "Compile --emit-ir failed (rc=$me5Rc): $($me5Ir.Trim())"
    }

    # ME_06: hidden enum and hidden generic record in opened sealed module must not shadow public types
    $me6Exe = Join-Path $tmpDir 'me06.exe'
    $me6Src = Join-Path $suiteDir 'ME_06_HiddenEnumAndGenericNoShadow.clef'
    $me6Out = (& $ClefExe compile $me6Src --no-cache -o $me6Exe 2>&1 | Out-String)
    if ($LASTEXITCODE -eq 0 -and (Test-Path $me6Exe)) {
        & $me6Exe
        if ($LASTEXITCODE -eq 0) {
            Pass 'ME_06' 'hidden enum and generic record in opened sealed module do not shadow public types'
        } else {
            Fail 'ME_06' "Binary exited with code $LASTEXITCODE"
        }
    } else {
        Fail 'ME_06' "Compile failed (rc=$LASTEXITCODE): $($me6Out.Trim())"
    }

    # ME_07: signature unit val (`val f () : R` and `val f : unit -> R`) with `ensure`
    $me7Exe = Join-Path $tmpDir 'me07.exe'
    $me7Src = Join-Path $suiteDir 'ME_07_SigUnitValAndEnsure.clef'
    $me7Out = (& $ClefExe compile $me7Src --check-only --analysis --no-cache 2>&1 | Out-String)
    $me7ChkRc = $LASTEXITCODE
    $me7BinOut = (& $ClefExe compile $me7Src --no-cache -o $me7Exe 2>&1 | Out-String)
    if ($me7ChkRc -eq 0 -and $LASTEXITCODE -eq 0 -and (Test-Path $me7Exe)) {
        & $me7Exe
        if ($LASTEXITCODE -eq 0) {
            Pass 'ME_07' 'val f () : R and val f : unit -> R with ensure both compile, verify, and exit 0'
        } else {
            Fail 'ME_07' "Binary exited with code $LASTEXITCODE"
        }
    } else {
        Fail 'ME_07' "chkRc=$me7ChkRc binRc=$LASTEXITCODE chk=$($me7Out.Trim()) bin=$($me7BinOut.Trim())"
    }
}
finally {
    if (Test-Path $tmpDir) {
        Remove-Item -Path $tmpDir -Recurse -Force -ErrorAction SilentlyContinue
    }
}

Write-Host "Summary: $passed PASSED, $failed FAILED"
if ($failed -gt 0) { exit 1 } else { exit 0 }
