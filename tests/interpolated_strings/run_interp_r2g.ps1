param(
    [string]$ClefExe = "$env:LOCALAPPDATA\Clef\bin\clef.exe"
)
$ErrorActionPreference = 'Continue'
$dir = Split-Path -Parent $MyInvocation.MyCommand.Path
$tmpDir = Join-Path $env:TEMP ("clef_interp_r2g_" + [Guid]::NewGuid().ToString('N').Substring(0,8))
New-Item -ItemType Directory -Force -Path $tmpDir | Out-Null

$pass = 0
$fail = 0

function Run-Native([string]$file, [string]$tag) {
    $src = Join-Path $dir $file
    $exe = Join-Path $tmpDir "$tag.exe"
    $out = & $ClefExe compile $src -o $exe 2>&1 | Out-String
    $cc = $LASTEXITCODE
    if ($cc -ne 0) { return @{ CompileCode = $cc; RunCode = -1; Stdout = ''; Raw = $out } }
    $runOut = & $exe 2>&1 | Out-String
    return @{ CompileCode = 0; RunCode = $LASTEXITCODE; Stdout = $runOut.Trim(); Raw = $out }
}

function Run-Jsir([string]$file, [string]$tag) {
    $src = Join-Path $dir $file
    $mjs = Join-Path $tmpDir "$tag.mjs"
    $out = (& $ClefExe compile $src --target jsir -o $mjs 2>&1) -join "`n"
    $cc = $LASTEXITCODE
    if ($cc -ne 0 -or -not (Test-Path $mjs) -or (Get-Item $mjs).Length -eq 0) { return @{ CompileCode = $cc; RunCode = -1; Stdout = ''; Raw = $out } }
    $runOut = (& node $mjs 2>&1) -join "`n"
    return @{ CompileCode = 0; RunCode = $LASTEXITCODE; Stdout = $runOut.Trim(); Raw = $out }
}

function Run-Check([string]$file) {
    $src = Join-Path $dir $file
    $out = (& $ClefExe compile $src --check-only --analysis 2>&1) -join "`n"
    return @{ Code = $LASTEXITCODE; Raw = $out }
}

function Assert-Test([string]$name, [bool]$ok, [string]$detail) {
    if ($ok) {
        $script:pass++
        Write-Host "  [PASS] $name ($detail)"
    } else {
        $script:fail++
        Write-Host "  [FAIL] $name ($detail)"
    }
}

Write-Host "=== Clef Interpolated Strings & [<InterpolatedHandler>] R2G Suite ==="
Write-Host "Compiler: $ClefExe"

$n1 = Run-Native 'INTERP_01_PlainBasic.clef' 'i01'
$j1 = Run-Jsir 'INTERP_01_PlainBasic.clef' 'i01'
$exp1 = 'hi Clef #42 ok=true ch=Z f=3 | static-only |  | {key=Clef}'
Assert-Test 'INTERP_01_PlainBasic' ($n1.CompileCode -eq 0 -and $n1.RunCode -eq 0 -and $n1.Stdout -eq $exp1 -and $j1.CompileCode -eq 0 -and $j1.RunCode -eq 0 -and $j1.Stdout -eq $exp1) "nat=$($n1.CompileCode)/'$($n1.Stdout)' js=$($j1.CompileCode)/'$($j1.Stdout)'"

$n2 = Run-Native 'INTERP_02_TripleQuotedAndNested.clef' 'i02'
$j2 = Run-Jsir 'INTERP_02_TripleQuotedAndNested.clef' 'i02'
$exp2 = 'box=10;outer-[inner-14];say "hi" {x}=7'
Assert-Test 'INTERP_02_TripleQuotedAndNested' ($n2.CompileCode -eq 0 -and $n2.RunCode -eq 0 -and $n2.Stdout -eq $exp2 -and $j2.CompileCode -eq 0 -and $j2.RunCode -eq 0 -and $j2.Stdout -eq $exp2) "nat=$($n2.CompileCode)/'$($n2.Stdout)' js=$($j2.CompileCode)/'$($j2.Stdout)'"

$n3 = Run-Native 'INTERP_03_ProofKernelBounds.clef' 'i03'
$j3 = Run-Jsir 'INTERP_03_ProofKernelBounds.clef' 'i03'
$c3b = Run-Check 'INTERP_03_Neg_ProofKernelOob.clef'
$oobPending = ($c3b.Raw -match 'pending' -and $c3b.Raw -notmatch '0 pending') -or ($c3b.Code -ne 0 -and ($c3b.Raw -match 'CCS8350|CCS8482|CCS8483'))
Assert-Test 'INTERP_03_ProofKernelBoundsInsideHole' ($n3.CompileCode -eq 0 -and $n3.RunCode -eq 0 -and $n3.Stdout -eq 'at[1]=20' -and $j3.CompileCode -eq 0 -and $j3.RunCode -eq 0 -and $j3.Stdout -eq 'at[1]=20' -and $oobPending) "nat='$($n3.Stdout)' js='$($j3.Stdout)' oobDetected=$oobPending"

$c4 = Run-Check 'INTERP_04_Neg_UnsupportedRecord.clef'
Assert-Test 'INTERP_04_Neg_UnsupportedAggregateType' ($c4.Code -ne 0 -and $c4.Raw -match 'CCS0001') "code=$($c4.Code) hasCCS0001=$($c4.Raw -match 'CCS0001')"

$n5 = Run-Native 'INTERP_05_StructuredCmdHandler.clef' 'i05'
$j5 = Run-Jsir 'INTERP_05_StructuredCmdHandler.clef' 'i05'
$exp5 = '4/3:L<dotnet build >S<my app; rm -rf />L< -r >I<3>L< >A<-c>A<Release>'
Assert-Test 'INTERP_05_StructuredCmdHandler' ($n5.CompileCode -eq 0 -and $n5.RunCode -eq 0 -and $n5.Stdout -eq $exp5 -and $j5.CompileCode -eq 0 -and $j5.RunCode -eq 0 -and $j5.Stdout -eq $exp5) "nat=$($n5.CompileCode)/'$($n5.Stdout)' js=$($j5.CompileCode)/'$($j5.Stdout)'"

$c6 = Run-Check 'INTERP_06_Neg_AmbiguousHandler.clef'
Assert-Test 'INTERP_06_Neg_AmbiguousHandler' ($c6.Code -ne 0 -and $c6.Raw -match 'CCS8493') "code=$($c6.Code) hasCCS8493=$($c6.Raw -match 'CCS8493')"

Remove-Item -Recurse -Force $tmpDir -ErrorAction SilentlyContinue
Write-Host "SUMMARY: PASSED=$pass FAILED=$fail"
if ($fail -gt 0) { exit 1 } else { exit 0 }
