$ErrorActionPreference = 'Stop'
$clef = 'C:\wk\ClefWorkspace\Composer\.artifacts\clef.exe'
$alexProj = 'C:\wk\ClefWorkspace\Alex\src\Alex\Alex.fidproj'
$alexSrcDir = 'C:\wk\ClefWorkspace\Alex\src'
$phgProj = 'C:\wk\ClefWorkspace\Fidelity.PHG\src\Fidelity.PHG\Fidelity.PHG.fidproj'

Write-Host "=== ALEX001-ALEX004 Strict Boundary Decouple Gate ==="

# 1. Verify Alex.fidproj depends ONLY on Fidelity.PHG (zero Clef.Arena / Clef.Compiler.Service)
$projTxt = [System.IO.File]::ReadAllText($alexProj)
foreach ($forbidden in @('ClefArena','Clef\.Arena','ClefCompilerService','Clef\.Compiler','Clef\.LSP','Clef\.Interactive','Composer','Lexer','Parser','TypeChecker')) {
    if ($projTxt -match $forbidden) {
        Write-Host "[FAIL] ALEX001: $alexProj references forbidden upstream '$forbidden'" -ForegroundColor Red
        exit 1
    }
}
if ($projTxt -notmatch 'Fidelity\.PHG') {
    Write-Host "[FAIL] ALEX001: $alexProj missing Fidelity.PHG dependency" -ForegroundColor Red
    exit 1
}
Write-Host "[PASS] ALEX001: Alex.fidproj depends solely on Fidelity.PHG" -ForegroundColor Green

$alexClefFiles = @(
    Get-ChildItem $alexSrcDir -Recurse -File -Filter '*.clef' |
        Where-Object { $_.FullName -notmatch '[\\/]\.clef([\\/]|$)' } |
        Sort-Object FullName
)

# 2. Verify zero imports of ClefCompiler.{Core,Lexer,Parser,TypeChecker} or Clef.{Arena,Compiler,LSP,Interactive} in Alex/src/**/*.clef
foreach ($f in $alexClefFiles) {
    $txt = [System.IO.File]::ReadAllText($f.FullName)
    if ($txt -match 'open\s+(?:ClefCompiler\.(Core|Lexer|Parser|TypeChecker)|Clef\.(Arena|Compiler|LSP|Interactive))\b') {
        Write-Host "[FAIL] ALEX002: $($f.FullName) imports forbidden frontend module '$($Matches[0])'" -ForegroundColor Red
        exit 1
    }
}
Write-Host "[PASS] ALEX002: Alex/src/**/*.clef contains zero Clef.Arena/Clef.Compiler.Service opens" -ForegroundColor Green

# 3. Verify Fidelity.PHG compiles 100% standalone (PHG001-PHG003)
$phgOut = & $clef compile $phgProj --check-only --no-cache 2>&1
if ($LASTEXITCODE -ne 0) {
    Write-Host "[FAIL] PHG001: Fidelity.PHG standalone check failed: $phgOut" -ForegroundColor Red
    exit 1
}
Write-Host "[PASS] PHG001: Fidelity.PHG compiles standalone (zero dependencies)" -ForegroundColor Green

# 4. Verify Alex compiles 100% standalone against Fidelity.PHG ONLY!
$alexOut = & $clef compile $alexProj --check-only --no-cache 2>&1
if ($LASTEXITCODE -ne 0) {
    Write-Host "[FAIL] ALEX003: Alex standalone check failed: $alexOut" -ForegroundColor Red
    exit 1
}
Write-Host "[PASS] ALEX003: Alex compiles standalone consuming ONLY Fidelity.PHG!" -ForegroundColor Green

# 5. Verify zero target-committing backend dialects or emitters under Alex/src/**/*.clef (ALEX004)
$targetDialectPattern = 'jsir\.|jshir\.|llvm\.|!llvm\.ptr|unrealized_conversion_cast|gpu\.func|gpu\.module|hw\.module|aie\.device|aie\.tile|emitJsirFile|emitGpuFile|emitFpgaFile|emitNpuFile'
foreach ($f in $alexClefFiles) {
    $txt = [System.IO.File]::ReadAllText($f.FullName)
    if ($txt -match $targetDialectPattern) {
        Write-Host "[FAIL] ALEX004: $($f.FullName) contains forbidden target-committing emitter/dialect '$($Matches[0])' (must live in Composer/src/BackEnd/)" -ForegroundColor Red
        exit 1
    }
}
Write-Host "[PASS] ALEX004: Alex/src/**/*.clef contains zero target-committing dialects or emitters" -ForegroundColor Green
exit 0
