param(
    [string]$OutDir = "$PSScriptRoot\..\artifacts\release",
    [string]$BinDir = "$env:LOCALAPPDATA\Clef\bin"
)
$ErrorActionPreference = 'Stop'

New-Item -ItemType Directory -Force -Path $OutDir | Out-Null
$stage = Join-Path $OutDir "clef-win-x64"
if (Test-Path $stage) { Remove-Item $stage -Recurse -Force }
New-Item -ItemType Directory -Force -Path (Join-Path $stage "bin") | Out-Null

foreach ($exe in @("clef.exe", "clefx.exe", "clef-lsp.exe")) {
    $src = Join-Path $BinDir $exe
    if (-not (Test-Path $src)) {
        throw "Missing installed NativeAOT binary: $src (run Composer\scripts\install-clef.ps1 first)"
    }
    Copy-Item -LiteralPath $src -Destination (Join-Path $stage "bin\$exe") -Force
}

$editorsSrc = Join-Path $PSScriptRoot "..\editors"
if (Test-Path $editorsSrc) {
    Copy-Item -Path $editorsSrc -Destination (Join-Path $stage "editors") -Recurse -Force
}

$zipPath = Join-Path $OutDir "clef-win-x64.zip"
if (Test-Path $zipPath) { Remove-Item $zipPath -Force }
Compress-Archive -Path (Join-Path $stage "*") -DestinationPath $zipPath -CompressionLevel Optimal

$checksums = @()
foreach ($file in @(
    (Join-Path $stage "bin\clef.exe"),
    (Join-Path $stage "bin\clefx.exe"),
    (Join-Path $stage "bin\clef-lsp.exe"),
    $zipPath
)) {
    $h = (Get-FileHash -LiteralPath $file -Algorithm SHA256).Hash.ToLowerInvariant()
    $sz = (Get-Item -LiteralPath $file).Length
    $checksums += "$h  $(Split-Path $file -Leaf) ($sz bytes)"
}
$checksumPath = Join-Path $OutDir "SHA256SUMS.txt"
Set-Content -LiteralPath $checksumPath -Value $checksums -Encoding Ascii
Write-Host "Packaged Clef release bundle -> $zipPath"
$checksums | ForEach-Object { Write-Host "  $_" }
