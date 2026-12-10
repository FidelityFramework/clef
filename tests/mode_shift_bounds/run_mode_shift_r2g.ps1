param(
    [string]$ClefExe = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef.exe'),
    [string]$LspExe  = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef-lsp.exe')
)
$ErrorActionPreference = 'Stop'
$dir = Split-Path -Parent $MyInvocation.MyCommand.Path

$pass = 0
$fail = 0

function Check-Analysis([string]$name, [string]$file) {
    $out = (& $ClefExe compile (Join-Path $dir $file) --check-only --analysis 2>&1) -join "`n"
    $code = $LASTEXITCODE
    $dis = -1; $tot = -1; $viol = -1; $pend = -1
    if ($out -match 'obligations:\s*(\d+)/(\d+)\s*discharged\s*\((\d+)\s*violated,\s*(\d+)\s*pending\)') {
        $dis = [int]$Matches[1]; $tot = [int]$Matches[2]; $viol = [int]$Matches[3]; $pend = [int]$Matches[4]
    } elseif ($out -match 'obligations:\s*(\d+)/(\d+)\s*discharged') {
        $dis = [int]$Matches[1]; $tot = [int]$Matches[2]; $viol = 0; $pend = $tot - $dis
    }
    return @{ Code = $code; Discharged = $dis; Total = $tot; Violated = $viol; Pending = $pend; Raw = $out }
}

function Assert-Test([string]$name, [bool]$cond, [string]$detail) {
    if ($cond) {
        Write-Host "[PASS] $name ($detail)"
        $script:pass++
    } else {
        Write-Host "[FAIL] $name ($detail)"
        $script:fail++
    }
}

Write-Host "=== Conditional Bounds Mode-Shift Red-to-Green Battery ==="

# 1. Closed executable: 0 pending obligations! (All 12+ OB_ARR_BOUNDS across bytesEqLit + classifyKeyword + lexAll discharged)
$r1 = Check-Analysis 'MS_01' 'MS_01_ClosedLexerDischarged.clef'
Assert-Test 'MS_01_ClosedLexerDischarged' ($r1.Code -eq 0 -and $r1.Violated -eq 0 -and $r1.Total -ge 10 -and $r1.Pending -eq 0) "exit=$($r1.Code) ob=$($r1.Discharged)/$($r1.Total) pending=$($r1.Pending) viol=$($r1.Violated)"

# 2. Closed executable with mutable-storage root blocker (`n = st.[0]`): MUST NOT falsely discharge!
$r2 = Check-Analysis 'MS_02' 'MS_02_ClosedLexerMutableBlocker.clef'
Assert-Test 'MS_02_ClosedLexerMutableBlocker_NoFalseDischarge' ($r2.Code -eq 0 -and $r2.Violated -eq 0 -and $r2.Pending -ge 5) "exit=$($r2.Code) ob=$($r2.Discharged)/$($r2.Total) pending=$($r2.Pending)"

# 3. Open library boundary: MUST NOT promote from local caller!
$r3 = Check-Analysis 'MS_03' 'MS_03_OpenLibraryRollup.clef'
Assert-Test 'MS_03_OpenLibrary_NeverPromotes' ($r3.Code -eq 0 -and $r3.Violated -eq 0 -and $r3.Pending -ge 6) "exit=$($r3.Code) ob=$($r3.Discharged)/$($r3.Total) pending=$($r3.Pending)"

# 4. Negative off-by-one: `src.[s + 2]` under `| 2 ->` MUST NOT promote!
$r4 = Check-Analysis 'MS_04' 'MS_04_NegativeOffByOne.clef'
Assert-Test 'MS_04_NegativeOffByOne_Blocked' ($r4.Code -eq 0 -and $r4.Pending -ge 1) "exit=$($r4.Code) ob=$($r4.Discharged)/$($r4.Total) pending=$($r4.Pending)"

# 5. Negative mixed callers: MUST NOT promote!
$r5 = Check-Analysis 'MS_05' 'MS_05_NegativeMixedCallers.clef'
Assert-Test 'MS_05_NegativeMixedCallers_Blocked' ($r5.Code -eq 0 -and $r5.Violated -eq 0 -and $r5.Pending -ge 2) "exit=$($r5.Code) ob=$($r5.Discharged)/$($r5.Total) pending=$($r5.Pending)"

# 6. Negative escaped higher-order closure: MUST NOT promote!
$r6 = Check-Analysis 'MS_06' 'MS_06_NegativeEscapedClosure.clef'
Assert-Test 'MS_06_NegativeEscapedClosure_Blocked' ($r6.Code -eq 0 -and $r6.Violated -eq 0 -and $r6.Pending -ge 2) "exit=$($r6.Code) ob=$($r6.Discharged)/$($r6.Total) pending=$($r6.Pending)"

# 7. Negative nonlinear index: MUST NOT promote!
$r7 = Check-Analysis 'MS_07' 'MS_07_NegativeNonlinear.clef'
Assert-Test 'MS_07_NegativeNonlinear_Blocked' ($r7.Code -eq 0 -and $r7.Violated -eq 0 -and $r7.Pending -ge 1) "exit=$($r7.Code) ob=$($r7.Discharged)/$($r7.Total) pending=$($r7.Pending)"

# 8. LSP Rollup + missingPremises + Quick Fix + Incremental didChange flip!
function Send-LspSession([string]$filePath, [string]$editedText) {
    $uri = 'file:///' + ($filePath -replace '\\','/')
    $text = [System.IO.File]::ReadAllText($filePath)
    function Frame([string]$json) {
        $bytes = [System.Text.Encoding]::UTF8.GetBytes($json)
        return "Content-Length: $($bytes.Length)`r`n`r`n$json"
    }
    $esc1 = ($text | ConvertTo-Json)
    $msgs = @(
        '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":null,"rootUri":null,"capabilities":{}}}'
        '{"jsonrpc":"2.0","method":"initialized","params":{}}'
        ('{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"' + $uri + '","languageId":"clef","version":1,"text":' + $esc1 + '}}}')
        ('{"jsonrpc":"2.0","id":2,"method":"clef/gutter","params":{"uri":"' + $uri + '"}}')
        ('{"jsonrpc":"2.0","id":3,"method":"clef/obligations","params":{"uri":"' + $uri + '"}}')
        ('{"jsonrpc":"2.0","id":4,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"' + $uri + '"},"range":{"start":{"line":8,"character":0},"end":{"line":8,"character":1}},"context":{"diagnostics":[]}}}')
    )
    if ($editedText -ne '') {
        $esc2 = ($editedText | ConvertTo-Json)
        $msgs += ('{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"' + $uri + '","version":2},"contentChanges":[{"text":' + $esc2 + '}]}}')
        $msgs += ('{"jsonrpc":"2.0","id":5,"method":"clef/gutter","params":{"uri":"' + $uri + '"}}')
        $msgs += ('{"jsonrpc":"2.0","id":6,"method":"clef/obligations","params":{"uri":"' + $uri + '"}}')
    }
    $msgs += '{"jsonrpc":"2.0","id":99,"method":"shutdown","params":null}'
    $msgs += '{"jsonrpc":"2.0","method":"exit","params":null}'
    $payload = ($msgs | ForEach-Object { Frame $_ }) -join ''
    $psi = New-Object System.Diagnostics.ProcessStartInfo
    $psi.FileName = $LspExe
    $psi.RedirectStandardInput = $true
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    $psi.UseShellExecute = $false
    $proc = [System.Diagnostics.Process]::Start($psi)
    $proc.StandardInput.Write($payload)
    $proc.StandardInput.Close()
    $stdout = $proc.StandardOutput.ReadToEnd()
    $proc.WaitForExit(15000) | Out-Null
    return $stdout
}

if (Test-Path $LspExe) {
    # Open library rollup + Quick Fix check
    $lspOpen = Send-LspSession (Join-Path $dir 'MS_03_OpenLibraryRollup.clef') ''
    $hasRollupHint = $lspOpen -match 'require \(0 <= s && s \+ l <= src\.Length\)'
    $hasMissingPrem = $lspOpen -match '"missingPremises":\["0 <= s && s \+ l <= src\.Length"\]'
    $hasQuickFix = $lspOpen -match 'Insert require \(0 <= s && s \+ l <= src\.Length\)'
    Assert-Test 'MS_08_LspOpenLibraryRollupAndQuickFix' ($hasRollupHint -and $hasMissingPrem -and $hasQuickFix) "rollup=$hasRollupHint missingPremises=$hasMissingPrem quickFix=$hasQuickFix"

    # Incremental didChange flip: MS_02 blocked -> add `n <= src.Length` guard -> flips to discharged!
    $ms02Path = Join-Path $dir 'MS_02_ClosedLexerMutableBlocker.clef'
    $ms02Text = [System.IO.File]::ReadAllText($ms02Path)
    $ms02Fixed = $ms02Text.Replace('let n = st.[0]', 'let rawN = if st.Length > 0 then st.[0] else 0' + "`n" + '    let n = if rawN < 0 then 0 elif rawN <= src.Length then rawN else src.Length')
    $lspInc = Send-LspSession $ms02Path $ms02Fixed
    $hasBlockedBefore = $lspInc -match '"modeShift":"closed_blocked"'
    $hasDischargedAfter = $lspInc -match '"id":6.*"pending":0'
    Assert-Test 'MS_09_LspIncrementalModeShiftFlip' ($hasBlockedBefore -and $hasDischargedAfter) "blockedBefore=$hasBlockedBefore dischargedAfter=$hasDischargedAfter"
} else {
    Assert-Test 'MS_08_LspPresent' $false "clef-lsp.exe missing at $LspExe"
}

Write-Host "=========================================================="
Write-Host "  Mode-Shift R2G Summary: $pass PASSED / $fail FAILED"
Write-Host "=========================================================="
if ($fail -gt 0) { exit 1 } else { exit 0 }
