[CmdletBinding()]
param(
    [string]$ClefExe = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef.exe'),
    [string]$LspExe = ''
)
$ErrorActionPreference = 'Stop'
if ([string]::IsNullOrEmpty($LspExe)) {
    # Prefer the clef-lsp that ships beside the compiler under test, falling back to the installed one.
    $sibling = Join-Path (Split-Path -Parent $ClefExe) 'clef-lsp.exe'
    $LspExe = if (Test-Path -LiteralPath $sibling) { $sibling } else { Join-Path $env:LOCALAPPDATA 'Clef\bin\clef-lsp.exe' }
}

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
            foreach ($mm in [regex]::Matches($line, 'tokEqLit src tok memT "([^"]+)"')) {
                $null = $compilerIntrinsics.Add("$curMod.$($mm.Groups[1].Value)")
            }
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
# Add builtin DU ctors, builtin constants, and Platform compile-time properties
foreach ($extra in @('Some', 'None', 'Ok', 'Error', 'Empty', 'pi', 'Platform.wordSize', 'Platform.is64Bit')) {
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
# RFC 0008: names in isRfc0008RemovedOrVestigialAttr are still matched by the parser only to reject them (CCS0040).
$removedAttrs = [System.Collections.Generic.HashSet[string]]::new()
$inRemoved = $false
foreach ($line in $pLines) {
    if ($line -match '^let isRfc0008RemovedOrVestigialAttr\b') { $inRemoved = $true; continue }
    if ($inRemoved -and $line -match '^let ') { $inRemoved = $false }
    if ($inRemoved) {
        foreach ($m in [regex]::Matches($line, 'tokEqLit src tok t "([^"]+)"')) { $null = $removedAttrs.Add($m.Groups[1].Value) }
    }
}
if ($removedAttrs.Count -lt 40) {
    Write-Host "FAIL could not read isRfc0008RemovedOrVestigialAttr from ClefParser.clef ($($removedAttrs.Count) names)" -ForegroundColor Red
    $fail++
}
$compilerAttrs.ExceptWith($removedAttrs)
$leakedCore = @($coreAttributes | Where-Object { $removedAttrs.Contains($_) } | Sort-Object)
if ($leakedCore.Count -gt 0) {
    Write-Host "FAIL Clef.Core still declares removed/vestigial RFC 0008 attributes: [$($leakedCore -join ', ')]" -ForegroundColor Red
    $fail++
}
# The RFC 0008 + RFC 0011 attribute table: 14 user attributes + 3 Clef.Core-reserved markers ([<Measure>] retired by RFC 0011).
$rfc0008Attrs = @('MustUse', 'EntryPoint', 'FidelityExtern', 'Abi', 'NullTerminated', 'CountedBy', 'Callback',
    'JsExtern', 'JsAsync', 'JsExportDefault', 'JsHostClass', 'JsBridge', 'CeOp', 'CustomOperation',
    'ClefCorePrelude', 'ClefIntrinsic', 'ClefAttribute')
$tableMissing = @($rfc0008Attrs | Where-Object { -not $coreAttributes.Contains($_) })
$tableExtra = @($coreAttributes | Where-Object { $rfc0008Attrs -notcontains $_ } | Sort-Object)
if ($coreAttributes.Count -ne 17 -or $tableMissing.Count -gt 0 -or $tableExtra.Count -gt 0) {
    Write-Host "FAIL RFC 0008/0011 attribute table: Clef.Core declares $($coreAttributes.Count) (expected 17) missing=[$($tableMissing -join ', ')] extra=[$($tableExtra -join ', ')]" -ForegroundColor Red
    $fail++
} else {
    Write-Host "PASS RFC 0008/0011 attribute table: 17 = 14 user + 3 Clef.Core-reserved"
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
    # RFC 0008 prunes 37 moved/vestigial attribute declarations from Clef.Core/Attributes.clef (148 items remain).
    if ($diagCnt -ne 0 -or $itemCnt -lt 145) {
        Write-Host "FAIL Clef.Core doc JSON: items=$itemCnt diagnostics=$diagCnt" -ForegroundColor Red
        $fail++
    } else {
        Write-Host "PASS Clef.Core clef doc --deny-warnings (items=$itemCnt, diagnostics=0)"
    }
    Remove-Item $docTmp -ErrorAction SilentlyContinue
}

# Mirror hostResolveClefCoreDir: CLEF_CORE_DIR, <exe>\..\core, <exe>\core, then the source tree beside the workspace.
$exeDir = Split-Path -Parent (Get-Item -LiteralPath $ClefExe).FullName
$instCoreDir = @($env:CLEF_CORE_DIR, (Join-Path (Split-Path -Parent $exeDir) 'core'), (Join-Path $exeDir 'core'),
    (Join-Path (Split-Path -Parent (Split-Path -Parent $exeDir)) 'clef\src\Clef.Core')) |
    Where-Object { $_ -and (Test-Path -LiteralPath (Join-Path $_ 'Clef.Core.fidproj')) } | Select-Object -First 1
if (-not $instCoreDir) {
    Write-Host "FAIL Clef.Core not resolvable for $ClefExe" -ForegroundColor Red
    $fail++
} elseif ((Get-Item -LiteralPath $instCoreDir).FullName.TrimEnd('\') -eq (Get-Item -LiteralPath $coreDir).FullName.TrimEnd('\')) {
    Write-Host "PASS Clef.Core resolves to the source tree ($instCoreDir)"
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
