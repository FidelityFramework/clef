[CmdletBinding()]
param(
    [string]$LspExe = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef-lsp.exe')
)
$ErrorActionPreference = 'Stop'

if (-not (Test-Path -LiteralPath $LspExe)) {
    throw "clef-lsp executable not found at $LspExe"
}

$sampleLines = @(
    'module ClefCoreLspSample',
    '',
    '[<Struct; StructLayout(LayoutKind.BitPacked)>]',
    'type PackedFlag = { Val: int }',
    '',
    '[<EntryPoint>]',
    'let main (_argv: string array) : int =',
    '    let arr = Array.zeroCreate 4',
    '    let s = Bits.shrUnsigned 16 2',
    '    let c = Format.char ''A''',
    '    let xs = List.of arr',
    '    let a = abs (-5)',
    '    let ws = Platform.wordSize',
    '    let v = View.ofArray arr',
    '    StructOfArrays.fillColumn v 1',
    '    let _ = (s, c, xs, a, ws)',
    '    0'
)
$sampleText = ($sampleLines -join "`n") + "`n"
$tmpFile = Join-Path $env:TEMP 'clef_core_lsp_test_sample.clef'
[System.IO.File]::WriteAllText($tmpFile, $sampleText, [System.Text.UTF8Encoding]::new($false))
$sampleUri = 'file:///' + ($tmpFile -replace '\\', '/')

$psi = [System.Diagnostics.ProcessStartInfo]::new()
$psi.FileName = $LspExe
$psi.UseShellExecute = $false
$psi.RedirectStandardInput = $true
$psi.RedirectStandardOutput = $true
$psi.RedirectStandardError = $true
$psi.CreateNoWindow = $true

$proc = [System.Diagnostics.Process]::Start($psi)
$stdin = $proc.StandardInput.BaseStream
$stdout = $proc.StandardOutput.BaseStream

function Send-LspMessage([hashtable]$payload) {
    $json = $payload | ConvertTo-Json -Depth 12 -Compress
    $bytes = [System.Text.Encoding]::UTF8.GetBytes($json)
    $hdr = [System.Text.Encoding]::ASCII.GetBytes("Content-Length: $($bytes.Length)`r`n`r`n")
    $stdin.Write($hdr, 0, $hdr.Length)
    $stdin.Write($bytes, 0, $bytes.Length)
    $stdin.Flush()
}

function Read-LspMessage() {
    $hdrBuf = [System.Collections.Generic.List[byte]]::new()
    while ($true) {
        $b = $stdout.ReadByte()
        if ($b -lt 0) { throw "Unexpected EOF from clef-lsp stdout" }
        $hdrBuf.Add([byte]$b)
        $n = $hdrBuf.Count
        if ($n -ge 4 -and $hdrBuf[$n-4] -eq 13 -and $hdrBuf[$n-3] -eq 10 -and $hdrBuf[$n-2] -eq 13 -and $hdrBuf[$n-1] -eq 10) {
            break
        }
    }
    $hdrStr = [System.Text.Encoding]::ASCII.GetString($hdrBuf.ToArray())
    if ($hdrStr -notmatch 'Content-Length:\s*(\d+)') {
        throw "Invalid LSP header: $hdrStr"
    }
    $len = [int]$Matches[1]
    $body = New-Object byte[] $len
    $read = 0
    while ($read -lt $len) {
        $r = $stdout.Read($body, $read, $len - $read)
        if ($r -le 0) { throw "Unexpected EOF reading LSP body" }
        $read += $r
    }
    $jsonStr = [System.Text.Encoding]::UTF8.GetString($body)
    return ($jsonStr | ConvertFrom-Json)
}

function Request-Lsp([int]$id, [string]$method, [hashtable]$params) {
    Send-LspMessage @{ jsonrpc = '2.0'; id = $id; method = $method; params = $params }
    while ($true) {
        $msg = Read-LspMessage
        if ($null -ne $msg.id -and ([int]$msg.id) -eq $id) {
            return $msg
        }
    }
}

function Wait-Diagnostics([string]$wantUri) {
    for ($k = 0; $k -lt 20; $k++) {
        $msg = Read-LspMessage
        if ($msg.method -eq 'textDocument/publishDiagnostics') {
            if ($msg.params.uri.ToLowerInvariant() -eq $wantUri.ToLowerInvariant()) {
                return $msg.params.diagnostics
            }
        }
    }
    throw "Did not receive publishDiagnostics for $wantUri"
}

function Find-Pos([int]$lineIdx, [string]$needle) {
    $col = $sampleLines[$lineIdx].IndexOf($needle)
    if ($col -lt 0) { throw "Could not find '$needle' on line $lineIdx" }
    return @{ line = $lineIdx; character = $col + 1 }
}

$failed = 0
$nextId = 1

try {
    $initResp = Request-Lsp ($nextId++) 'initialize' @{ processId = $PID; rootUri = $null; capabilities = @{} }
    Send-LspMessage @{ jsonrpc = '2.0'; method = 'initialized'; params = @{} }
    Send-LspMessage @{
        jsonrpc = '2.0'
        method = 'textDocument/didOpen'
        params = @{
            textDocument = @{ uri = $sampleUri; languageId = 'clef'; version = 1; text = $sampleText }
        }
    }
    $null = Wait-Diagnostics $sampleUri

    $defChecks = @(
        @{ Name = 'Array.zeroCreate'; Line = 7; Token = 'zeroCreate'; ExpectFile = 'Collections.clef'; ExpectLineText = 'val zeroCreate' },
        @{ Name = 'Bits.shrUnsigned'; Line = 8; Token = 'shrUnsigned'; ExpectFile = 'BitsAndSimd.clef'; ExpectLineText = 'val shrUnsigned' },
        @{ Name = 'Format.char'; Line = 9; Token = 'char'; ExpectFile = 'TextAndIO.clef'; ExpectLineText = 'val char' },
        @{ Name = 'List.of'; Line = 10; Token = 'of'; ExpectFile = 'Collections.clef'; ExpectLineText = 'val of' },
        @{ Name = 'abs'; Line = 11; Token = 'abs'; ExpectFile = 'Primitives.clef'; ExpectLineText = 'val abs' },
        @{ Name = 'Platform.wordSize'; Line = 12; Token = 'wordSize'; ExpectFile = 'Verification.clef'; ExpectLineText = 'val wordSize' },
        @{ Name = 'StructOfArrays.fillColumn'; Line = 14; Token = 'fillColumn'; ExpectFile = 'StructOfArrays.clef'; ExpectLineText = 'let inline fillColumn' },
        @{ Name = 'EntryPoint attr'; Line = 5; Token = 'EntryPoint'; ExpectFile = 'Attributes.clef'; ExpectLineText = 'val EntryPoint' },
        @{ Name = 'StructLayout attr'; Line = 2; Token = 'StructLayout'; ExpectFile = 'Attributes.clef'; ExpectLineText = 'val StructLayout' },
        @{ Name = 'LayoutKind enum'; Line = 2; Token = 'LayoutKind'; ExpectFile = 'Attributes.clef'; ExpectLineText = 'type LayoutKind' },
        @{ Name = 'LayoutKind.BitPacked'; Line = 2; Token = 'BitPacked'; ExpectFile = 'Attributes.clef'; ExpectLineText = 'BitPacked = 2' }
    )

    $collectionsUri = $null
    foreach ($chk in $defChecks) {
        $pos = Find-Pos $chk.Line $chk.Token
        $resp = Request-Lsp ($nextId++) 'textDocument/definition' @{
            textDocument = @{ uri = $sampleUri }
            position = $pos
        }
        $res = $resp.result
        if ($null -eq $res -or [string]::IsNullOrEmpty($res.uri)) {
            Write-Host "FAIL def $($chk.Name): null result" -ForegroundColor Red
            $failed++
            continue
        }
        $uri = [string]$res.uri
        $lineNum = [int]$res.range.start.line
        $fsPath = ([System.Uri]::UnescapeDataString(($uri -replace '^file:///', ''))) -replace '/', '\'
        if (-not $uri.EndsWith("/$($chk.ExpectFile)") -or -not (Test-Path -LiteralPath $fsPath)) {
            Write-Host "FAIL def $($chk.Name): uri='$uri' (expected ending /$($chk.ExpectFile) and existing on disk)" -ForegroundColor Red
            $failed++
            continue
        }
        $targetLines = [System.IO.File]::ReadAllLines($fsPath)
        $actualLine = if ($lineNum -ge 0 -and $lineNum -lt $targetLines.Length) { $targetLines[$lineNum] } else { '' }
        if ($actualLine -notlike "*$($chk.ExpectLineText)*") {
            Write-Host "FAIL def $($chk.Name): line $lineNum was '$actualLine', expected '*$($chk.ExpectLineText)*'" -ForegroundColor Red
            $failed++
        } else {
            Write-Host "PASS def $($chk.Name) -> $($chk.ExpectFile):$($lineNum + 1)"
            if ($chk.ExpectFile -eq 'Collections.clef' -and $null -eq $collectionsUri) {
                $collectionsUri = $uri
            }
        }
    }

    $hoverChecks = @(
        @{ Name = 'Array.zeroCreate hover'; Line = 7; Token = 'zeroCreate'; MustContain = @('val zeroCreate', 'ZeroInhabited') },
        @{ Name = 'Bits.shrUnsigned hover'; Line = 8; Token = 'shrUnsigned'; MustContain = @('val shrUnsigned', 'zero-filling') },
        @{ Name = 'abs hover'; Line = 11; Token = 'abs'; MustContain = @('val abs', 'absolute value') },
        @{ Name = 'EntryPoint attr hover'; Line = 5; Token = 'EntryPoint'; MustContain = @('val EntryPoint', 'entry point') }
    )
    foreach ($hc in $hoverChecks) {
        $pos = Find-Pos $hc.Line $hc.Token
        $resp = Request-Lsp ($nextId++) 'textDocument/hover' @{
            textDocument = @{ uri = $sampleUri }
            position = $pos
        }
        $val = if ($null -ne $resp.result -and $null -ne $resp.result.contents) { [string]$resp.result.contents.value } else { '' }
        $ok = $true
        foreach ($mc in $hc.MustContain) {
            if ($val -notlike "*$mc*") { $ok = $false }
        }
        if (-not $ok) {
            Write-Host "FAIL $($hc.Name): got '$val'" -ForegroundColor Red
            $failed++
        } else {
            Write-Host "PASS $($hc.Name)"
        }
    }

    # Test Bits. completion (verifying shrUnsigned present and stale shrU absent!)
    $compLines = @(
        'module CompTest',
        'let f (x: int) : int = Bits.',
        '[<',
        'let y = 1'
    )
    $compText = ($compLines -join "`n") + "`n"
    $compFile = Join-Path $env:TEMP 'clef_core_lsp_comp.clef'
    [System.IO.File]::WriteAllText($compFile, $compText, [System.Text.UTF8Encoding]::new($false))
    $compUri = 'file:///' + ($compFile -replace '\\', '/')
    Send-LspMessage @{
        jsonrpc = '2.0'
        method = 'textDocument/didOpen'
        params = @{
            textDocument = @{ uri = $compUri; languageId = 'clef'; version = 1; text = $compText }
        }
    }
    $null = Wait-Diagnostics $compUri

    $bitsComp = Request-Lsp ($nextId++) 'textDocument/completion' @{
        textDocument = @{ uri = $compUri }
        position = @{ line = 1; character = $compLines[1].Length }
    }
    $bitsLabels = @($bitsComp.result | ForEach-Object { $_.label })
    if (($bitsLabels -contains 'shrUnsigned') -and ($bitsLabels -contains 'divUnsigned') -and -not ($bitsLabels -contains 'shrU')) {
        Write-Host "PASS Bits. completion ($($bitsLabels.Count) items, shrUnsigned present, stale shrU gone)"
    } else {
        Write-Host "FAIL Bits. completion: labels=$($bitsLabels -join ',')" -ForegroundColor Red
        $failed++
    }

    $attrComp = Request-Lsp ($nextId++) 'textDocument/completion' @{
        textDocument = @{ uri = $compUri }
        position = @{ line = 2; character = 2 }
    }
    $attrLabels = @($attrComp.result | ForEach-Object { $_.label })
    if (($attrLabels -contains 'EntryPoint') -and ($attrLabels -contains 'StructLayout') -and ($attrLabels -contains 'FidelityExtern')) {
        Write-Host "PASS [< attribute completion ($($attrLabels.Count) items)"
    } else {
        Write-Host "FAIL [< attribute completion: labels=$($attrLabels -join ',')" -ForegroundColor Red
        $failed++
    }

    # Test didOpen on installed Clef.Core/Collections.clef -> MUST produce 0 diagnostics!
    if ($null -ne $collectionsUri) {
        $collPath = ([System.Uri]::UnescapeDataString(($collectionsUri -replace '^file:///', ''))) -replace '/', '\'
        $collText = [System.IO.File]::ReadAllText($collPath)
        Send-LspMessage @{
            jsonrpc = '2.0'
            method = 'textDocument/didOpen'
            params = @{
                textDocument = @{ uri = $collectionsUri; languageId = 'clef'; version = 1; text = $collText }
            }
        }
        $collDiags = Wait-Diagnostics $collectionsUri
        if ($collDiags.Count -eq 0) {
            Write-Host "PASS didOpen installed Collections.clef -> 0 diagnostics"
        } else {
            Write-Host "FAIL didOpen installed Collections.clef -> $($collDiags.Count) diagnostic(s): $($collDiags | ConvertTo-Json -Compress)" -ForegroundColor Red
            $failed++
        }
    } else {
        Write-Host "FAIL didOpen Collections.clef skipped (no URI)" -ForegroundColor Red
        $failed++
    }

    $null = Request-Lsp ($nextId++) 'shutdown' @{}
    Send-LspMessage @{ jsonrpc = '2.0'; method = 'exit'; params = @{} }
    $null = $proc.WaitForExit(3000)
} finally {
    if (-not $proc.HasExited) { try { $proc.Kill() } catch {} }
    Remove-Item $tmpFile -ErrorAction SilentlyContinue
    if ($compFile) { Remove-Item $compFile -ErrorAction SilentlyContinue }
}

if ($failed -gt 0) {
    Write-Host "CLEF CORE LSP SUITE FAILED ($failed failure(s))" -ForegroundColor Red
    exit 1
}
Write-Host "ALL CLEF CORE LSP TESTS PASSED!" -ForegroundColor Green
exit 0
