param(
    [string]$ClefExe = "$env:LOCALAPPDATA\Clef\bin\clef.exe",
    [string]$LspExe  = "$env:LOCALAPPDATA\Clef\bin\clef-lsp.exe",
    [switch]$ExpectAllGreen
)

$ErrorActionPreference = 'Continue'
$root = Split-Path -Parent $MyInvocation.MyCommand.Path
$tmpDir = Join-Path $env:TEMP "clef_r2g_scorecard"
if (Test-Path $tmpDir) { Remove-Item -Recurse -Force $tmpDir }
New-Item -ItemType Directory -Force -Path $tmpDir | Out-Null

$cases = @(
    @{ Id = 'R2G_T2_01'; Group = 'T2';  File = 'R2G_T2_01_TransitiveDiffChain.clef';       Mode = 'check' }
    @{ Id = 'R2G_T2_02'; Group = 'T2';  File = 'R2G_T2_02_MultiVarSimplex.clef';         Mode = 'check' }
    @{ Id = 'R2G_T2_03'; Group = 'T2';  File = 'R2G_T2_03_LinearElimBounds.clef';        Mode = 'check' }
    @{ Id = 'R2G_T2_04'; Group = 'T2';  File = 'R2G_T2_04_BitvectorPackRoundtrip.clef';  Mode = 'check' }
    @{ Id = 'R2G_T2_05'; Group = 'T2';  File = 'R2G_T2_05_BitvectorMaskMonotone.clef';   Mode = 'check' }
    @{ Id = 'R2G_T2_06'; Group = 'T2';  File = 'R2G_T2_06_NiaMonotonicity.clef';         Mode = 'check' }
    @{ Id = 'R2G_T2_07'; Group = 'T2';  File = 'R2G_T2_07_ForAllAssumeInstantiate.clef'; Mode = 'check' }
    @{ Id = 'R2G_T2_08'; Group = 'T2';  File = 'R2G_T2_08_CollectionForAll.clef';        Mode = 'check' }

    @{ Id = 'R2G_T3_01'; Group = 'T3';  File = 'R2G_T3_01_AdtLenAppend.clef';            Mode = 'check' }
    @{ Id = 'R2G_T3_02'; Group = 'T3';  File = 'R2G_T3_02_AppendRightId.clef';           Mode = 'check' }
    @{ Id = 'R2G_T3_03'; Group = 'T3';  File = 'R2G_T3_03_AppendAssociativeMono.clef';   Mode = 'check' }
    @{ Id = 'R2G_T3_04'; Group = 'T3';  File = 'R2G_T3_04_RevInvolution.clef';           Mode = 'check' }
    @{ Id = 'R2G_T3_05'; Group = 'T3';  File = 'R2G_T3_05_OptionMapFusion.clef';         Mode = 'check' }
    @{ Id = 'R2G_T3_06'; Group = 'T3';  File = 'R2G_T3_06_TreeMirrorInvolution.clef';    Mode = 'check' }
    @{ Id = 'R2G_T3_07'; Group = 'T3';  File = 'R2G_T3_07_CongruenceClosureNested.clef'; Mode = 'check' }
    @{ Id = 'R2G_T3_08'; Group = 'T3';  File = 'R2G_T3_08_PolymorphicAppendAssoc.clef';  Mode = 'check' }
    @{ Id = 'R2G_T3_09'; Group = 'T3';  File = 'R2G_T3_09_SignatureMonoidGeneric.clef';  Mode = 'check' }
    @{ Id = 'R2G_T3_10'; Group = 'T3';  File = 'R2G_T3_10_ConstructiveWitness.clef';     Mode = 'check' }
    @{ Id = 'R2G_T3_11'; Group = 'T3';  File = 'R2G_T3_11_FiniteDerivationInduction.clef'; Mode = 'check' }
    @{ Id = 'R2G_T3_12'; Group = 'T3';  File = 'R2G_T3_12_BareWireRoundtripInduction.clef'; Mode = 'check' }

    @{ Id = 'R2G_T4_01'; Group = 'T4';  File = 'R2G_T4_01_FuncEqSymbolic.clef';          Mode = 'check' }
    @{ Id = 'R2G_T4_02'; Group = 'T4';  File = 'R2G_T4_02_TriangleInequalityAbs.clef';   Mode = 'mlir_nofastmath' }
    @{ Id = 'R2G_T4_03'; Group = 'T4';  File = 'R2G_T4_03_ArraySimdVsScalar.clef';       Mode = 'check' }
    @{ Id = 'R2G_T4_04'; Group = 'T4';  File = 'R2G_T4_04_AlignLoopsNamedRecordState.clef'; Mode = 'check' }
    @{ Id = 'R2G_T4_05'; Group = 'T4';  File = 'R2G_T4_05_ConstTimeMacArrayLoop.clef';   Mode = 'mlir_branchless_mac' }
    @{ Id = 'R2G_T4_06'; Group = 'T4';  File = 'R2G_T4_06_SymbolicLaplacePrivacy.clef';  Mode = 'mlir_nofastmath' }
    @{ Id = 'R2G_T4_07'; Group = 'T4';  File = 'R2G_T4_07_SequentialPrivacyComposition.clef'; Mode = 'check' }
    @{ Id = 'R2G_T4_08'; Group = 'T4';  File = 'R2G_T4_08_ConstTimeSelectBranchlessMlir.clef'; Mode = 'mlir_ct_bitwise' }
    @{ Id = 'R2G_T4_09'; Group = 'T4';  File = 'R2G_T4_09_ProductPhgMultiLoop.clef';     Mode = 'check' }
    @{ Id = 'R2G_T4_10'; Group = 'T4';  File = 'R2G_T4_10_LspDiagnosticsAndBadges.clef'; Mode = 'lsp' }

    @{ Id = 'R2G_PHG_01'; Group = 'PHG'; File = 'R2G_PHG_01_BitsetWordAndScanOps.clef';  Mode = 'mlir_simd_phg' }
    @{ Id = 'R2G_PHG_02'; Group = 'PHG'; File = 'R2G_PHG_02_SimdCollectMatchesScalar.clef'; Mode = 'check' }
)

function Send-LspMessage([System.IO.StreamWriter]$w, [string]$json) {
    $bytes = [System.Text.Encoding]::UTF8.GetByteCount($json)
    $w.Write("Content-Length: $bytes`r`n`r`n$json")
    $w.Flush()
}

$green = 0
$red = 0
$groupStats = @{ T2 = @(0,0); T3 = @(0,0); T4 = @(0,0); PHG = @(0,0) }

foreach ($c in $cases) {
    $filePath = Join-Path $root $c.File
    $ok = $false
    $reason = ""

    if ($c.Mode -eq 'check') {
        $out = & $ClefExe compile $filePath --check-only 2>&1 | Out-String
        $rc = $LASTEXITCODE
        if ($rc -eq 0) {
            $ok = $true
            $reason = "check-only PASS"
        } else {
            $firstLine = ($out -split "`r?`n" | Where-Object { $_.Trim() -ne '' } | Select-Object -First 2) -join ' | '
            $reason = "rc=$rc :: $firstLine"
        }
    } elseif ($c.Mode -like 'mlir_*') {
        $mlirPath = Join-Path $tmpDir "$($c.Id).mlir"
        $out = & $ClefExe compile $filePath --emit-mlir -o $mlirPath 2>&1 | Out-String
        $rc = $LASTEXITCODE
        if ($rc -ne 0 -or -not (Test-Path $mlirPath)) {
            $firstLine = ($out -split "`r?`n" | Where-Object { $_.Trim() -ne '' } | Select-Object -First 2) -join ' | '
            $reason = "compile rc=$rc :: $firstLine"
        } else {
            $mlir = [System.IO.File]::ReadAllText($mlirPath)
            if ($c.Mode -eq 'mlir_nofastmath') {
                if ($mlir -match 'clef\.t4_no_fastmath\s*=\s*true') {
                    $ok = $true
                    $reason = "PASS + clef.t4_no_fastmath=true"
                } else {
                    $reason = "MLIR missing clef.t4_no_fastmath=true"
                }
            } elseif ($c.Mode -eq 'mlir_branchless_mac') {
                if ($mlir -match 'clef\.t4_branchless') {
                    $ok = $true
                    $reason = "PASS + clef.t4_branchless"
                } else {
                    $reason = "MLIR missing clef.t4_branchless"
                }
            } elseif ($c.Mode -eq 'mlir_ct_bitwise') {
                $hasAttr = $mlir -match 'clef\.t4_branchless'
                $ctFnBlock = if ($mlir -match '(?s)func\.func\s+@(?:clef_)?ctChoose\b.*?\n  \}') { $Matches[0] } else { "" }
                $hasRawSelect = $ctFnBlock -match 'arith\.select'
                $hasBitMask = ($ctFnBlock -match 'arith\.andi') -and ($ctFnBlock -match 'arith\.ori')
                if ($hasAttr -and (-not $hasRawSelect) -and $hasBitMask) {
                    $ok = $true
                    $reason = "PASS + clef.t4_branchless + bitwise mask (0 arith.select)"
                } else {
                    $reason = "MLIR ct_bitwise failed: attr=$hasAttr rawSelect=$hasRawSelect bitMask=$hasBitMask"
                }
            } elseif ($c.Mode -eq 'mlir_simd_phg') {
                $hasVec4 = $mlir -match 'vector<4xi64>'
                $hasCtz  = $mlir -match 'llvm\.intr\.cttz'
                $hasPop  = $mlir -match 'llvm\.intr\.ctpop'
                if ($hasVec4 -and $hasCtz -and $hasPop) {
                    $ok = $true
                    $reason = "PASS + vector<4xi64> + llvm.intr.cttz + llvm.intr.ctpop"
                } else {
                    $reason = "MLIR missing intrinsics: vec4=$hasVec4 ctz=$hasCtz pop=$hasPop"
                }
            }
        }
    } elseif ($c.Mode -eq 'lsp') {
        $chkOut = & $ClefExe compile $filePath --check-only 2>&1 | Out-String
        if ($LASTEXITCODE -ne 0) {
            $firstLine = ($chkOut -split "`r?`n" | Where-Object { $_.Trim() -ne '' } | Select-Object -First 2) -join ' | '
            $reason = "compile rc=$LASTEXITCODE :: $firstLine"
        } else {
            $psi = [System.Diagnostics.ProcessStartInfo]::new($LspExe)
            $psi.UseShellExecute = $false
            $psi.RedirectStandardInput = $true
            $psi.RedirectStandardOutput = $true
            $psi.RedirectStandardError = $true
            $psi.CreateNoWindow = $true
            $proc = [System.Diagnostics.Process]::Start($psi)
            $srcText = [System.IO.File]::ReadAllText($filePath)
            $uri = "file:///" + ($filePath -replace '\\', '/')
            $initJson = '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":null,"rootUri":null,"capabilities":{}}}'
            $openObj = @{ jsonrpc='2.0'; method='textDocument/didOpen'; params=@{ textDocument=@{ uri=$uri; languageId='clef'; version=1; text=$srcText } } } | ConvertTo-Json -Depth 6 -Compress
            $lensJson = "{`"jsonrpc`":`"2.0`",`"id`":2,`"method`":`"textDocument/codeLens`",`"params`":{`"textDocument`":{`"uri`":`"$uri`"}}}"
            $shutJson = '{"jsonrpc":"2.0","id":3,"method":"shutdown","params":null}'
            $exitJson = '{"jsonrpc":"2.0","method":"exit","params":null}'
            Send-LspMessage $proc.StandardInput $initJson
            Send-LspMessage $proc.StandardInput $openObj
            Send-LspMessage $proc.StandardInput $lensJson
            Send-LspMessage $proc.StandardInput $shutJson
            Send-LspMessage $proc.StandardInput $exitJson
            $proc.StandardInput.Close()
            $null = $proc.WaitForExit(10000)
            if (-not $proc.HasExited) { $proc.Kill() }
            $lspOut = $proc.StandardOutput.ReadToEnd()
            $hasT3 = $lspOut -match 'T3 kernel-proved'
            $hasT4 = $lspOut -match 'T4 product-proved'
            $hasErr = $lspOut -match '"severity":1'
            if ($hasT3 -and $hasT4 -and (-not $hasErr)) {
                $ok = $true
                $reason = "LSP PASS (T3+T4 badges, 0 error diagnostics)"
            } else {
                $reason = "LSP failed: hasT3=$hasT3 hasT4=$hasT4 hasErr=$hasErr"
            }
        }
    }

    if ($ok) {
        $green++
        $groupStats[$c.Group][0]++
        Write-Host ("[GREEN] {0,-10} ({1,-3}) {2}" -f $c.Id, $c.Group, $reason)
    } else {
        $red++
        $groupStats[$c.Group][1]++
        Write-Host ("[RED]   {0,-10} ({1,-3}) {2}" -f $c.Id, $c.Group, $reason)
    }
}

Write-Host ""
Write-Host ("=== R2G SCORECARD: {0}/32 GREEN, {1}/32 RED ===" -f $green, $red)
foreach ($g in @('T2','T3','T4','PHG')) {
    Write-Host ("  {0,-3}: {1} GREEN / {2} RED" -f $g, $groupStats[$g][0], $groupStats[$g][1])
}

if ($ExpectAllGreen -and $red -gt 0) {
    exit 1
}
exit 0
