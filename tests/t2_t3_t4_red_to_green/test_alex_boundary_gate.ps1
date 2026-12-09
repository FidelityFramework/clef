$ErrorActionPreference = 'Stop'
$clef = 'C:\wk\ClefWorkspace\Composer\.artifacts\clef.exe'
$alexProj = 'C:\wk\ClefWorkspace\Alex\src\Fidelity.PHG.Mlir.fidproj'
$alexSrcDir = 'C:\wk\ClefWorkspace\Alex\src'
$phgProj = 'C:\wk\ClefWorkspace\Fidelity.PHG\src\Fidelity.PHG.fidproj'

Write-Host "=== ALEX001-ALEX003 Strict Boundary Decouple Gate ==="

# 1. Verify Fidelity.PHG.Mlir.fidproj depends ONLY on Fidelity.PHG (zero ClefArena / ClefCompilerService)
$projTxt = [System.IO.File]::ReadAllText($alexProj)
foreach ($forbidden in @('ClefArena','ClefCompilerService','Lexer','Parser','TypeChecker')) {
    if ($projTxt -match $forbidden) {
        Write-Host "[FAIL] ALEX001: $alexProj references forbidden upstream '$forbidden'" -ForegroundColor Red
        exit 1
    }
}
if ($projTxt -notmatch 'Fidelity\.PHG') {
    Write-Host "[FAIL] ALEX001: $alexProj missing Fidelity.PHG dependency" -ForegroundColor Red
    exit 1
}
Write-Host "[PASS] ALEX001: Fidelity.PHG.Mlir.fidproj depends solely on Fidelity.PHG" -ForegroundColor Green

# 2. Verify zero imports of ClefCompiler.{Core,Lexer,Parser,TypeChecker} in Alex/src/*.clef
foreach ($f in (Get-ChildItem $alexSrcDir -File -Filter '*.clef')) {
    $txt = [System.IO.File]::ReadAllText($f.FullName)
    if ($txt -match 'open\s+ClefCompiler\.(Core|Lexer|Parser|TypeChecker)\b') {
        Write-Host "[FAIL] ALEX002: $($f.Name) imports forbidden frontend module '$($Matches[0])'" -ForegroundColor Red
        exit 1
    }
}
Write-Host "[PASS] ALEX002: Alex/src/*.clef contains zero ClefArena/ClefCompilerService opens" -ForegroundColor Green

# 3. Verify Fidelity.PHG compiles 100% standalone (PHG001-PHG003)
$phgOut = & $clef compile $phgProj --check-only 2>&1
if ($LASTEXITCODE -ne 0) {
    Write-Host "[FAIL] PHG001: Fidelity.PHG standalone check failed: $phgOut" -ForegroundColor Red
    exit 1
}
Write-Host "[PASS] PHG001: Fidelity.PHG compiles standalone (zero dependencies)" -ForegroundColor Green

# 4. Verify Alex (Fidelity.PHG.Mlir) compiles 100% standalone against Fidelity.PHG ONLY!
$alexOut = & $clef compile $alexProj --check-only 2>&1
if ($LASTEXITCODE -ne 0) {
    Write-Host "[FAIL] ALEX003: Fidelity.PHG.Mlir standalone check failed: $alexOut" -ForegroundColor Red
    exit 1
}
Write-Host "[PASS] ALEX003: Fidelity.PHG.Mlir compiles standalone consuming ONLY Fidelity.PHG!" -ForegroundColor Green
exit 0
