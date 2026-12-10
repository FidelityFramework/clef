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
    if ($null -eq $initResp.result.capabilities.signatureHelpProvider) {
        Write-Host "FAIL initialize: signatureHelpProvider not advertised" -ForegroundColor Red
        $failed++
    } else {
        Write-Host "PASS initialize advertises signatureHelpProvider"
    }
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
    $shrItem = $bitsComp.result | Where-Object { $_.label -eq 'shrUnsigned' } | Select-Object -First 1
    if (($bitsLabels -contains 'shrUnsigned') -and ($bitsLabels -contains 'divUnsigned') -and -not ($bitsLabels -contains 'shrU') -and
        $null -ne $shrItem.documentation -and $null -ne $shrItem.data -and $null -ne $shrItem.data.clefDoc -and $shrItem.data.clefDoc.params.Count -eq 2) {
        Write-Host "PASS Bits. completion ($($bitsLabels.Count) items, structured data.clefDoc + docs present, stale shrU gone)"
    } else {
        Write-Host "FAIL Bits. completion: labels=$($bitsLabels -join ',') shrItem=$($shrItem | ConvertTo-Json -Depth 6 -Compress)" -ForegroundColor Red
        $failed++
    }

    # Test structured clefDoc with indented block tags, user & Clef.Core Hover, SignatureHelp, and Module Completion
    $docLines = @(
        'module DocTagTest',
        '',
        'module DocMod =',
        '    /// Combines two bounded integers.',
        '    ///',
        '    /// @param a:',
        '    ///     First non-negative input.',
        '    ///     - Must satisfy `a >= 0`.',
        '    ///       - Nested sub-item.',
        '    ///',
        '    ///     Second paragraph in block.',
        '    /// @param b: Second inline input.',
        '    /// @returns:',
        '    ///     Sum `a + b` guaranteed non-negative.',
        '    /// @safety bounds:',
        '    ///     Checked statically by ProofKernel.',
        '    /// @example:',
        '    ///     ```clef',
        '    ///     let r = DocMod.boundedCombine 1 2',
        '    ///     ```',
        '    let boundedCombine (a: int) (b: int) : int =',
        '        require (a >= 0 && b >= 0)',
        '        let res = a + b',
        '        ensure (res >= 0)',
        '        res',
        '',
        '    /// Only documents the divisor.',
        '    /// @param divisor: Non-zero divisor.',
        '    let partialDocDiv (num: int) (divisor: int) : int =',
        '        require (divisor <> 0)',
        '        num / divisor',
        '',
        '    /// Summary only, no param tags.',
        '    let untaggedAdd (x: int) (y: int) : int = x + y',
        '',
        'let runDocTest () : int =',
        '    let xs = Array.zeroCreate 4',
        '    let sub = Array.slice 1 2 xs',
        '    let c = DocMod.boundedCombine 10 20',
        '    let d = DocMod.partialDocDiv 10 2',
        '    let u = DocMod.untaggedAdd 3 4',
        '    let _ = DocMod.',
        '    sub.Length + c + d + u'
    )
    $docText = ($docLines -join "`n") + "`n"
    $docFile = Join-Path $env:TEMP 'clef_core_lsp_doctags.clef'
    [System.IO.File]::WriteAllText($docFile, $docText, [System.Text.UTF8Encoding]::new($false))
    $docUri = 'file:///' + ($docFile -replace '\\', '/')
    Send-LspMessage @{
        jsonrpc = '2.0'
        method = 'textDocument/didOpen'
        params = @{
            textDocument = @{ uri = $docUri; languageId = 'clef'; version = 1; text = $docText }
        }
    }
    $null = Wait-Diagnostics $docUri

    $sliceLine = [Array]::FindIndex($docLines, [Predicate[string]]{ param($l) $l.Contains('Array.slice 1 2 xs') })
    $bcLine    = [Array]::FindIndex($docLines, [Predicate[string]]{ param($l) $l.Contains('DocMod.boundedCombine 10 20') })
    $partLine  = [Array]::FindIndex($docLines, [Predicate[string]]{ param($l) $l.Contains('DocMod.partialDocDiv 10 2') })
    $untagLine = [Array]::FindIndex($docLines, [Predicate[string]]{ param($l) $l.Contains('DocMod.untaggedAdd 3 4') })
    $dotLine   = [Array]::FindIndex($docLines, [Predicate[string]]{ param($l) $l.Contains('let _ = DocMod.') })

    # 1. Hover on Clef.Core Array.slice (indented @param start: + @example: + contracts)
    $sliceCol = $docLines[$sliceLine].IndexOf('slice') + 1
    $sliceHover = Request-Lsp ($nextId++) 'textDocument/hover' @{
        textDocument = @{ uri = $docUri }
        position = @{ line = $sliceLine; character = $sliceCol }
    }
    $scd = $sliceHover.result.clefDoc
    if ($null -ne $scd -and $scd.params.Count -eq 3 -and $scd.params[0].name -eq 'start' -and $scd.params[0].isBlock -eq $true -and
        $scd.params[0].doc.Contains("`n") -and $scd.params[1].isBlock -eq $false -and
        ($scd.tags | Where-Object { $_.tag -eq 'example' -and $_.isBlock -eq $true -and $_.markdown.Contains('```clef') }).Count -ge 1 -and
        $scd.contracts.requires.Count -ge 1 -and $scd.contracts.ensures.Count -ge 1) {
        Write-Host "PASS Array.slice structured hover (indented @param + @example block + contracts)"
    } else {
        Write-Host "FAIL Array.slice structured hover: $($sliceHover.result | ConvertTo-Json -Depth 8 -Compress)" -ForegroundColor Red
        $failed++
    }

    # 2. Hover on user function DocMod.boundedCombine (indented blocks, nested lists, internal blank line, targeted @safety bounds:, contracts)
    $bcCol = $docLines[$bcLine].IndexOf('boundedCombine') + 2
    $bcHover = Request-Lsp ($nextId++) 'textDocument/hover' @{
        textDocument = @{ uri = $docUri }
        position = @{ line = $bcLine; character = $bcCol }
    }
    $bcd = $bcHover.result.clefDoc
    $expectedParamA = "First non-negative input.`n- Must satisfy ``a >= 0``.`n  - Nested sub-item.`n`nSecond paragraph in block."
    $safetyTag = $bcd.tags | Where-Object { $_.tag -eq 'safety' } | Select-Object -First 1
    $exTag = $bcd.tags | Where-Object { $_.tag -eq 'example' } | Select-Object -First 1
    if ($null -ne $bcd -and $bcd.params.Count -eq 2 -and
        $bcd.params[0].name -eq 'a' -and $bcd.params[0].isBlock -eq $true -and $bcd.params[0].doc -eq $expectedParamA -and
        $bcd.params[1].name -eq 'b' -and $bcd.params[1].isBlock -eq $false -and $bcd.params[1].doc -eq 'Second inline input.' -and
        $bcd.returnsIsBlock -eq $true -and $bcd.returns -eq 'Sum `a + b` guaranteed non-negative.' -and
        $null -ne $safetyTag -and $safetyTag.target -eq 'bounds' -and $safetyTag.isBlock -eq $true -and
        $null -ne $exTag -and $exTag.isBlock -eq $true -and $exTag.markdown.Contains('```clef') -and
        $bcd.contracts.requires.Count -ge 1 -and $bcd.contracts.ensures.Count -ge 1) {
        Write-Host "PASS user fn structured hover (exact dedented block + nested indent + blank line + targeted tag + contracts)"
    } else {
        Write-Host "FAIL user fn structured hover: $($bcHover.result | ConvertTo-Json -Depth 8 -Compress)" -ForegroundColor Red
        $failed++
    }

    # 2b. Only @param-tagged parameters are forwarded in clefDoc.params (partialDocDiv -> 1 param; untaggedAdd -> 0 params)
    $partHover = Request-Lsp ($nextId++) 'textDocument/hover' @{
        textDocument = @{ uri = $docUri }
        position = @{ line = $partLine; character = ($docLines[$partLine].IndexOf('partialDocDiv') + 2) }
    }
    $untagHover = Request-Lsp ($nextId++) 'textDocument/hover' @{
        textDocument = @{ uri = $docUri }
        position = @{ line = $untagLine; character = ($docLines[$untagLine].IndexOf('untaggedAdd') + 2) }
    }
    $pcd = $partHover.result.clefDoc
    $ucd = $untagHover.result.clefDoc
    if ($null -ne $pcd -and $pcd.params.Count -eq 1 -and $pcd.params[0].name -eq 'divisor' -and $pcd.params[0].type -eq 'int' -and
        $null -ne $ucd -and $ucd.params.Count -eq 0) {
        Write-Host "PASS clefDoc.params forwards ONLY @param-tagged parameters (partial=1, untagged=0)"
    } else {
        Write-Host "FAIL tagged-only params check: partial=$($pcd | ConvertTo-Json -Depth 6 -Compress) untagged=$($ucd | ConvertTo-Json -Depth 6 -Compress)" -ForegroundColor Red
        $failed++
    }

    # 3. SignatureHelp on Array.slice 1 2 xs across arg positions 0, 1, 2
    $sh0 = Request-Lsp ($nextId++) 'textDocument/signatureHelp' @{
        textDocument = @{ uri = $docUri }
        position = @{ line = $sliceLine; character = ($docLines[$sliceLine].IndexOf(' 1 ') + 2) }
    }
    $sh1 = Request-Lsp ($nextId++) 'textDocument/signatureHelp' @{
        textDocument = @{ uri = $docUri }
        position = @{ line = $sliceLine; character = ($docLines[$sliceLine].IndexOf(' 2 ') + 2) }
    }
    $sh2 = Request-Lsp ($nextId++) 'textDocument/signatureHelp' @{
        textDocument = @{ uri = $docUri }
        position = @{ line = $sliceLine; character = ($docLines[$sliceLine].IndexOf(' xs') + 2) }
    }
    if ($null -ne $sh0.result -and $sh0.result.activeParameter -eq 0 -and
        $null -ne $sh1.result -and $sh1.result.activeParameter -eq 1 -and
        $null -ne $sh2.result -and $sh2.result.activeParameter -eq 2 -and
        $sh0.result.signatures[0].parameters.Count -eq 3 -and
        $sh0.result.signatures[0].parameters[0].documentation.value.Contains('Zero-based') -and
        $null -ne $sh0.result.signatures[0].clefDoc) {
        Write-Host "PASS Array.slice signatureHelp (activeParameter 0/1/2 + param docs + clefDoc)"
    } else {
        Write-Host "FAIL Array.slice signatureHelp: sh0=$($sh0.result | ConvertTo-Json -Depth 6 -Compress) sh1=$($sh1.result.activeParameter) sh2=$($sh2.result.activeParameter)" -ForegroundColor Red
        $failed++
    }

    # 4. SignatureHelp on user function DocMod.boundedCombine 10 20 (arg 1) and partialDocDiv 10 2
    $shUser = Request-Lsp ($nextId++) 'textDocument/signatureHelp' @{
        textDocument = @{ uri = $docUri }
        position = @{ line = $bcLine; character = ($docLines[$bcLine].IndexOf(' 20') + 2) }
    }
    $shPart = Request-Lsp ($nextId++) 'textDocument/signatureHelp' @{
        textDocument = @{ uri = $docUri }
        position = @{ line = $partLine; character = ($docLines[$partLine].IndexOf(' 2') + 2) }
    }
    if ($null -ne $shUser.result -and $shUser.result.activeParameter -eq 1 -and
        $shUser.result.signatures[0].parameters.Count -eq 2 -and
        $shUser.result.signatures[0].parameters[0].documentation.value -eq $expectedParamA -and
        $shUser.result.signatures[0].parameters[1].documentation.value -eq 'Second inline input.' -and
        $null -ne $shUser.result.signatures[0].clefDoc -and
        $null -ne $shPart.result -and $shPart.result.signatures[0].parameters.Count -eq 2 -and
        $null -eq $shPart.result.signatures[0].parameters[0].documentation -and
        $shPart.result.signatures[0].parameters[1].documentation.value -eq 'Non-zero divisor.' -and
        $shPart.result.signatures[0].clefDoc.params.Count -eq 1) {
        Write-Host "PASS user fn signatureHelp (activeParameter=1 + indented block + partial param docs only on tagged params)"
    } else {
        Write-Host "FAIL user fn signatureHelp: user=$($shUser.result | ConvertTo-Json -Depth 6 -Compress) partial=$($shPart.result | ConvertTo-Json -Depth 6 -Compress)" -ForegroundColor Red
        $failed++
    }

    # 5. User module dot-completion (`DocMod.`) carries structured data.clefDoc
    $modComp = Request-Lsp ($nextId++) 'textDocument/completion' @{
        textDocument = @{ uri = $docUri }
        position = @{ line = $dotLine; character = $docLines[$dotLine].Length }
    }
    $bcItem = $modComp.result | Where-Object { $_.label -eq 'boundedCombine' } | Select-Object -First 1
    $untagItem = $modComp.result | Where-Object { $_.label -eq 'untaggedAdd' } | Select-Object -First 1
    if ($null -ne $bcItem -and $null -ne $bcItem.documentation -and $null -ne $bcItem.data -and $null -ne $bcItem.data.clefDoc -and
        $bcItem.data.clefDoc.params.Count -eq 2 -and $bcItem.data.clefDoc.params[0].isBlock -eq $true -and
        $null -ne $untagItem -and $untagItem.data.clefDoc.params.Count -eq 0) {
        Write-Host "PASS DocMod. user module completion carries structured data.clefDoc (tagged-only params)"
    } else {
        Write-Host "FAIL DocMod. completion: $($modComp.result | ConvertTo-Json -Depth 6 -Compress)" -ForegroundColor Red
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
    if ($docFile) { Remove-Item $docFile -ErrorAction SilentlyContinue }
}

if ($failed -gt 0) {
    Write-Host "CLEF CORE LSP SUITE FAILED ($failed failure(s))" -ForegroundColor Red
    exit 1
}
Write-Host "ALL CLEF CORE LSP TESTS PASSED!" -ForegroundColor Green
exit 0
