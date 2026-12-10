[CmdletBinding()]
param(
    [string]$ClefExe = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef.exe'),
    [string]$LspExe = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef-lsp.exe')
)
$ErrorActionPreference = 'Stop'

$clefRepo = Split-Path -Parent (Split-Path -Parent $PSScriptRoot)
$coreDir = Join-Path $clefRepo 'src\Clef.Core'
$coreProj = Join-Path $coreDir 'Clef.Core.fidproj'
$typeResFile = Join-Path $clefRepo 'src\Clef.Compiler.Service\Frontend\TypeChecker\TypeResolution.clef'
$parserFile = Join-Path $clefRepo 'src\Clef.Arena\ClefParser.clef'

$fail = 0

# 1. Extract all [<ClefIntrinsic("...")>] and [<ClefAttribute("...")>] from Clef.Core/*.clef
$coreIntrinsics = [System.Collections.Generic.HashSet[string]]::new()
$coreAttributes = [System.Collections.Generic.HashSet[string]]::new()
foreach ($f in (Get-ChildItem -LiteralPath $coreDir -Filter '*.clef')) {
    $txt = [System.IO.File]::ReadAllText($f.FullName)
    foreach ($m in [regex]::Matches($txt, '\[<ClefIntrinsic\("([^"]+)"\)>\]')) {
        $null = $coreIntrinsics.Add($m.Groups[1].Value)
    }
    foreach ($m in [regex]::Matches($txt, '\[<ClefAttribute\("([^"]+)"\)>\]')) {
        $null = $coreAttributes.Add($m.Groups[1].Value)
    }
}

# 2. Parse classifyBuiltinQName & classifyCastName from TypeResolution.clef
$trLines = [System.IO.File]::ReadAllLines($typeResFile)
$compilerIntrinsics = [System.Collections.Generic.HashSet[string]]::new()
$inQName = $false
$curMod = ''
foreach ($line in $trLines) {
    if ($line -match '^let classifyBuiltinQName\b') { $inQName = $true; $curMod = ''; continue }
    if ($inQName -and $line -match '^let ') { $inQName = $false; break }
    if ($inQName) {
        if ($line -match 'tokEqLit src tok modT "([^"]+)"') {
            $curMod = $Matches[1]
        } elseif ($curMod -ne '' -and $line -match 'tokEqLit src tok memT "([^"]+)"') {
            $null = $compilerIntrinsics.Add("$curMod.$($Matches[1])")
        }
    }
}

$inCast = $false
foreach ($line in $trLines) {
    if ($line -match '^let classifyCastName\b') { $inCast = $true; continue }
    if ($inCast -and $line -match '^let ') { $inCast = $false; break }
    if ($inCast) {
        foreach ($m in [regex]::Matches($line, 'tokEqLit src tok t "([^"]+)"')) {
            $null = $compilerIntrinsics.Add($m.Groups[1].Value)
        }
    }
}
# Add builtin DU ctors and Platform compile-time properties
foreach ($extra in @('Some', 'None', 'Ok', 'Error', 'Empty', 'Platform.wordSize', 'Platform.is64Bit')) {
    $null = $compilerIntrinsics.Add($extra)
}

$missingIntrinsics = @($compilerIntrinsics | Where-Object { -not $coreIntrinsics.Contains($_) } | Sort-Object)
$orphanIntrinsics = @($coreIntrinsics | Where-Object { -not $compilerIntrinsics.Contains($_) } | Sort-Object)
if ($missingIntrinsics.Count -gt 0 -or $orphanIntrinsics.Count -gt 0) {
    Write-Host "FAIL Intrinsic Parity: missing=[$($missingIntrinsics -join ', ')] orphan=[$($orphanIntrinsics -join ', ')]" -ForegroundColor Red
    $fail++
} else {
    Write-Host "PASS Intrinsic Parity: $($coreIntrinsics.Count)/$($compilerIntrinsics.Count) 1:1 match"
}

# 3. Parse all recognized attributes from ClefParser.clef
$pLines = [System.IO.File]::ReadAllLines($parserFile)
$compilerAttrs = [System.Collections.Generic.HashSet[string]]::new()
$inExtra = $false
$inCoreRes = $false
foreach ($line in $pLines) {
    if ($line -match '^let isKnownExtraDeclAttr\b') { $inExtra = $true; continue }
    if ($inExtra -and $line -match '^let ') { $inExtra = $false }
    if ($line -match '^let isCoreRestrictedAttr\b') { $inCoreRes = $true; continue }
    if ($inCoreRes -and $line -match '^let ') { $inCoreRes = $false }
    if ($inExtra -or $inCoreRes) {
        foreach ($m in [regex]::Matches($line, 'tokEqLit src tok t "([^"]+)"')) {
            $null = $compilerAttrs.Add($m.Groups[1].Value)
        }
    }
    foreach ($m in [regex]::Matches($line, 'tokEqLit src tok atok "([^"]+)"')) {
        $name = $m.Groups[1].Value
        if ($name -ne 'AutoOpen') {
            $null = $compilerAttrs.Add($name)
        }
    }
}
if ($compilerAttrs.Contains('CLIMutable') -or $compilerAttrs.Contains('AllowNullLiteral')) {
    Write-Host "FAIL Retired attributes CLIMutable/AllowNullLiteral still present in ClefParser.clef" -ForegroundColor Red
    $fail++
}
$missingAttrs = @($compilerAttrs | Where-Object { -not $coreAttributes.Contains($_) } | Sort-Object)
$orphanAttrs = @($coreAttributes | Where-Object { -not $compilerAttrs.Contains($_) } | Sort-Object)
if ($missingAttrs.Count -gt 0 -or $orphanAttrs.Count -gt 0) {
    Write-Host "FAIL Attribute Parity: missing=[$($missingAttrs -join ', ')] orphan=[$($orphanAttrs -join ', ')]" -ForegroundColor Red
    $fail++
} else {
    Write-Host "PASS Attribute Parity: $($coreAttributes.Count)/$($compilerAttrs.Count) 1:1 match"
}

# 4. Negative user-code enforcement + Format.char runtime test
function Check-Neg([string]$file, [string]$expected) {
    $full = Join-Path $PSScriptRoot $file
    $out = (& $ClefExe compile $full --check-only --no-cache 2>&1) -join "`n"
    if ($LASTEXITCODE -eq 0 -or ($out -notlike "*$expected*")) {
        Write-Host "FAIL $file (expected '$expected'): $out" -ForegroundColor Red
        $script:fail++
    } else {
        Write-Host "PASS $file ($expected)"
    }
}
Check-Neg 'CC_01a_Neg_ClefCorePrelude.clef' 'CoreRestrictedAttribute'
Check-Neg 'CC_01b_Neg_ClefIntrinsic.clef' 'CoreRestrictedAttribute'
Check-Neg 'CC_01c_Neg_ClefAttribute.clef' 'CoreRestrictedAttribute'
Check-Neg 'CC_01d_Neg_RetiredCLIMutable.clef' 'UnknownAttribute'
Check-Neg 'CC_01e_Neg_RetiredAllowNullLiteral.clef' 'UnknownAttribute'
Check-Neg 'CC_01f_Neg_AutoOpenStillForbidden.clef' 'ForbiddenAttribute'

$cc02Exe = Join-Path $env:TEMP 'cc02_parity_fmt_char.exe'
$cc02Out = (& $ClefExe compile (Join-Path $PSScriptRoot 'CC_02_FormatCharIntrinsic.clef') -o $cc02Exe --no-cache 2>&1) -join "`n"
if ($LASTEXITCODE -ne 0) {
    Write-Host "FAIL CC_02_FormatCharIntrinsic compile: $cc02Out" -ForegroundColor Red
    $fail++
} else {
    $runOut = (& $cc02Exe 2>&1) -join "`n"
    if ($LASTEXITCODE -ne 0 -or $runOut -notlike '*FORMAT_CHAR_OK*') {
        Write-Host "FAIL CC_02_FormatCharIntrinsic run: $runOut" -ForegroundColor Red
        $fail++
    } else {
        Write-Host "PASS CC_02_FormatCharIntrinsic (FORMAT_CHAR_OK)"
    }
    Remove-Item $cc02Exe -ErrorAction SilentlyContinue
}

# 5. Clef.Core.fidproj verification + zero-warning doc generation + installed copy check
$coreCheck = (& $ClefExe compile $coreProj --check-only --analysis --no-cache 2>&1) -join "`n"
if ($LASTEXITCODE -ne 0 -or $coreCheck -notlike '*sat: 0*') {
    Write-Host "FAIL Clef.Core.fidproj check-only analysis:`n$coreCheck" -ForegroundColor Red
    $fail++
} else {
    Write-Host "PASS Clef.Core.fidproj --check-only --analysis (sat: 0)"
}

$docTmp = Join-Path $env:TEMP 'clef_core_parity_doc.json'
$docOut = (& $ClefExe doc $coreProj --emit-json $docTmp --deny-warnings 2>&1) -join "`n"
if ($LASTEXITCODE -ne 0 -or -not (Test-Path -LiteralPath $docTmp)) {
    Write-Host "FAIL Clef.Core.fidproj clef doc --deny-warnings:`n$docOut" -ForegroundColor Red
    $fail++
} else {
    $dj = Get-Content -LiteralPath $docTmp -Raw | ConvertFrom-Json
    $itemCnt = $dj.modules[0].items.Count
    $diagCnt = $dj.diagnostics.Count
    if ($diagCnt -ne 0 -or $itemCnt -lt 180) {
        Write-Host "FAIL Clef.Core doc JSON: items=$itemCnt diagnostics=$diagCnt" -ForegroundColor Red
        $fail++
    } else {
        Write-Host "PASS Clef.Core clef doc --deny-warnings (items=$itemCnt, diagnostics=0)"
    }
    Remove-Item $docTmp -ErrorAction SilentlyContinue
}

$instCoreDir = Join-Path (Split-Path -Parent (Split-Path -Parent $ClefExe)) 'core'
if (-not (Test-Path -LiteralPath (Join-Path $instCoreDir 'Clef.Core.fidproj'))) {
    Write-Host "FAIL installed Clef.Core missing at $instCoreDir" -ForegroundColor Red
    $fail++
} else {
    $srcCount = (Get-ChildItem -LiteralPath $coreDir -Filter '*.clef').Count
    $instCount = (Get-ChildItem -LiteralPath $instCoreDir -Filter '*.clef').Count
    if ($srcCount -ne $instCount) {
        Write-Host "FAIL installed Clef.Core file count mismatch: src=$srcCount installed=$instCount" -ForegroundColor Red
        $fail++
    } else {
        Write-Host "PASS installed Clef.Core present ($instCoreDir, $instCount .clef files)"
    }
}

# 6. End-to-end LSP Go-to-Definition, Hover, Completion, & didOpen zero-diags suite
& (Join-Path $PSScriptRoot 'test_clef_core_lsp.ps1') -LspExe $LspExe
if ($LASTEXITCODE -ne 0) {
    Write-Host "FAIL test_clef_core_lsp.ps1" -ForegroundColor Red
    $fail++
}

if ($fail -gt 0) {
    Write-Host "CLEF CORE PARITY GATE FAILED ($fail failure(s))" -ForegroundColor Red
    exit 1
}
Write-Host "CLEF CORE PARITY GATE PASSED (100%)" -ForegroundColor Green
exit 0
