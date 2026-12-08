$ErrorActionPreference = 'Stop'
$clef = Join-Path $env:LOCALAPPDATA 'Clef\bin\clef.exe'
$lsp = Join-Path $env:LOCALAPPDATA 'Clef\bin\clef-lsp.exe'
$tmpRoot = Join-Path $env:TEMP ("clef_doc_r2g_" + [Guid]::NewGuid().ToString('N').Substring(0, 8))
New-Item -ItemType Directory -Path $tmpRoot -Force | Out-Null

$passed = 0
$failed = 0
function Assert-Case([string]$name, [scriptblock]$body) {
    try {
        & $body
        Write-Host "[PASS] $name" -ForegroundColor Green
        $script:passed++
    } catch {
        Write-Host "[FAIL] $name : $_" -ForegroundColor Red
        $script:failed++
    }
}

try {
    # =========================================================================
    # DOC_01: Unified // comment family (//, ///, ////, nested //{ }//, ///{ }///,
    #         apostrophes & """ inside block comments, and (*) free as non-comment!)
    # =========================================================================
    Assert-Case 'DOC_01_UnifiedCommentsAndRetiredParenStar' {
        $f = Join-Path $tmpRoot 'doc01.clef'
        $exe = Join-Path $tmpRoot 'doc01.exe'
        @'
module Doc01

//// Section divider comment (not a doc comment)

//{ Outer block comment with apostrophe's and """triple quotes"""
   //{ Nested inner block comment with "unterminated string and 'c
   }//
   Still inside outer block comment!
}//

///{ Multi-line doc comment with apostrophe's and nested block:
     ///{ nested doc block }// not closing yet
     }///
     Computes a product using `(*)` freedom!
}///
/// Adds two ints.
let addPair (a: int) (b: int) : int = a + b

[<EntryPoint>]
let main (_argv: string array) : int =
    // Verify `(` `*` `)` is no longer a comment opener: `2 * (3 + 4)` and `((2) * (5))`
    let x = addPair 10 32
    let y = (2) * (3)
    Console.writeln (Format.int (x + y))
    0
'@ | Set-Content -Path $f -Encoding UTF8
        $out = & $clef compile $f -o $exe --no-cache 2>&1
        if ($LASTEXITCODE -ne 0) { throw "compile failed: $out" }
        $runOut = (& $exe 2>&1 | Out-String).Trim()
        if ($runOut -ne '48') { throw "expected 48, got '$runOut'" }

        # Verify legacy `(* ... *)` is now rejected as syntax error (no longer a comment!)
        $fBad = Join-Path $tmpRoot 'doc01_legacy.clef'
        @'
module Doc01Legacy
(* legacy comment should fail *)
let x = 1
'@ | Set-Content -Path $fBad -Encoding UTF8
        $badOut = & $clef compile $fBad --check-only --no-cache 2>&1
        if ($LASTEXITCODE -eq 0) { throw "legacy (* ... *) unexpectedly succeeded!" }
    }

    # =========================================================================
    # DOC_02: [<MustUse>], [<Experimental>], [<Obsolete>] non-fatal warnings
    #         (CCS8900, CCS8901, CCS8902) + suppression via `let _ =` / `ignore`
    # =========================================================================
    Assert-Case 'DOC_02_MustUseExperimentalObsoleteWarnings' {
        $f = Join-Path $tmpRoot 'doc02.clef'
        @'
module Doc02

[<MustUse("Check this handle before discarding")>]
let openHandle (n: int) : int = n + 1

[<Experimental("API may change before 1.0")>]
let betaOp (x: int) : int = x * 2

[<Obsolete("Use addNew instead")>]
let oldAdd (a: int) (b: int) : int = a + b

let demo () : int =
    openHandle 10
    let _ = openHandle 20
    let r1 = betaOp 5
    let r2 = oldAdd r1 3
    r2

[<EntryPoint>]
let main (_argv: string array) : int =
    let v = demo ()
    if v = 13 then 0 else 1
'@ | Set-Content -Path $f -Encoding UTF8
        $jOut = (& $clef compile $f --check-only --diag-format json --no-cache 2>&1 | Out-String)
        if ($LASTEXITCODE -ne 0) { throw "warnings should be non-fatal (exit 0), got exit $LASTEXITCODE : $jOut" }
        if ($jOut -notmatch '"ok":true') { throw "expected ok:true in JSON: $jOut" }
        if ($jOut -notmatch 'CCS8900') { throw "missing CCS8900 MustUse warning: $jOut" }
        if ($jOut -notmatch 'CCS8901') { throw "missing CCS8901 Experimental warning: $jOut" }
        if ($jOut -notmatch 'CCS8902') { throw "missing CCS8902 Obsolete warning: $jOut" }
        if ($jOut -notmatch '"severity":"warning"') { throw "missing severity:warning: $jOut" }
        # Ensure `let _ = openHandle 20` did NOT trigger a second CCS8900
        $c8900 = ([regex]::Matches($jOut, 'CCS8900')).Count
        if ($c8900 -ne 1) { throw "expected exactly 1 CCS8900 (let _ must suppress), got $c8900 : $jOut" }
    }

    # =========================================================================
    # DOC_03: `clef doc --emit-json` (`clef.doc.v1` schema, /// + ///{ }///,
    #         @param, unknown @hardware extension tag, [`Symbol`] links,
    #         CE builder table, ProofKernel proved badge, visibility/lifecycle)
    # =========================================================================
    Assert-Case 'DOC_03_ClefDocEmitJsonProjection' {
        $f = Join-Path $tmpRoot 'doc03.clef'
        $jPath = Join-Path $tmpRoot 'doc03.doc.json'
        @'
module Doc03

[<CeBuilder>]
module IdCe =
    let Return (x: int) : int = x
    let Bind (x: int) (f: int -> int) : int = f x

/// Safely adds two non-negative numbers.
///
/// See also [`helperVal`].
/// @param a: First non-negative operand.
/// @param b: Second non-negative operand.
/// @hardware: Executes in 1 cycle on x86-64.
[<DocGroup("Arithmetic")>]
[<MustUse("Result should not be discarded")>]
let safeAdd (a: int) (b: int) : int =
    require (a >= 0 && b >= 0)
    ensure (fun r -> r >= a)
    a + b

///{ Returns a helper constant.
}///
[<Advanced>]
let helperVal () : int = 42

[<Unlisted>]
let internalSecret () : int = 99

prove safe_add_comm (x: int) (y: int) =
    require (x >= 0 && y >= 0)
    ensure (x + y = y + x)
'@ | Set-Content -Path $f -Encoding UTF8
        $dOut = & $clef doc $f --emit-json $jPath --show-pending --deny-warnings 2>&1
        if ($LASTEXITCODE -ne 0) { throw "clef doc failed: $dOut" }
        $raw = Get-Content $jPath -Raw
        $doc = $raw | ConvertFrom-Json
        if ($doc.schema -ne 'clef.doc.v1') { throw "bad schema: $($doc.schema)" }
        if ($doc.diagnostics.Count -ne 0) { throw "unexpected doc lints: $raw" }
        $mod = $doc.modules[0]
        if ($mod.laws.Count -lt 1 -or $mod.laws[0].name -ne 'safe_add_comm') { throw "missing proved law in clef.doc.v1: $raw" }
        if ($mod.ceBuilders.Count -lt 1 -or $mod.ceBuilders[0].module -ne 'IdCe') { throw "missing CE builder table: $raw" }
        $sa = $mod.items | Where-Object { $_.name -eq 'safeAdd' }
        if ($null -eq $sa) { throw "missing safeAdd item" }
        if ($sa.docGroup -ne 'Arithmetic') { throw "expected docGroup Arithmetic, got $($sa.docGroup)" }
        if ($sa.mustUse -notmatch 'Result should not be discarded') { throw "missing mustUse message" }
        if ($sa.docs.params.Count -ne 2) { throw "expected 2 @param entries, got $($sa.docs.params.Count)" }
        if ($sa.docs.extensions.Count -ne 1 -or $sa.docs.extensions[0].tag -ne 'hardware') { throw "unknown @hardware extension tag not preserved: $raw" }
        if ($sa.docs.links.Count -ne 1 -or $sa.docs.links[0].target -ne 'helperVal' -or -not $sa.docs.links[0].resolved) { throw "intra-doc link not resolved: $raw" }
        if ($sa.projection.requiresCount -lt 1 -or $sa.projection.ensuresCount -lt 1 -or $sa.projection.badge -ne 'proved') { throw "bad projection: $($sa.projection | ConvertTo-Json)" }
        $hv = $mod.items | Where-Object { $_.name -eq 'helperVal' }
        if ($hv.visibility -ne 'advanced') { throw "expected advanced visibility" }
        $sec = $mod.items | Where-Object { $_.name -eq 'internalSecret' }
        if ($sec.visibility -ne 'unlisted') { throw "expected unlisted visibility" }
    }

    # =========================================================================
    # DOC_04: `clef doc --llms` & `--html` ([<Unlisted>] omitted, [<Advanced>] grouped)
    # =========================================================================
    Assert-Case 'DOC_04_LlmsTxtAndHtmlGeneration' {
        $f = Join-Path $tmpRoot 'doc03.clef'
        $llmsPath = Join-Path $tmpRoot 'llms.txt'
        $htmlPath = Join-Path $tmpRoot 'docs.html'
        $dOut = & $clef doc $f --llms $llmsPath --html $htmlPath 2>&1
        if ($LASTEXITCODE -ne 0) { throw "clef doc --llms/--html failed: $dOut" }
        $llms = Get-Content $llmsPath -Raw
        $html = Get-Content $htmlPath -Raw
        if ($llms -notmatch 'safeAdd') { throw "llms.txt missing safeAdd" }
        if ($llms -notmatch '## Advanced API' -or $llms -notmatch 'helperVal') { throw "llms.txt missing Advanced API section" }
        if ($llms -match 'internalSecret') { throw "llms.txt leaked [<Unlisted>] internalSecret!" }
        if ($html -notmatch 'Contracts, Permissions &amp; Proofs:') { throw "HTML missing Contracts & Proofs panel" }
        if ($html -match 'internalSecret') { throw "HTML leaked [<Unlisted>] internalSecret!" }
    }

    # =========================================================================
    # DOC_05: Doc diagnostics & `--deny-warnings` (DOC0001, DOC0002, DOC0004, DOC0010)
    # =========================================================================
    Assert-Case 'DOC_05_DocDiagnosticsAndDenyWarnings' {
        $f = Join-Path $tmpRoot 'doc05_bad.clef'
        $jPath = Join-Path $tmpRoot 'doc05.doc.json'
        @'
module Doc05Bad

/// Detached doc comment with blank line below!

/// <summary>Legacy XML tag</summary>
/// Bad param and broken link [`DoesNotExist`].
/// @param wrongName: Not a real param.
let realFn (x: int) : int = x + 1
'@ | Set-Content -Path $f -Encoding UTF8
        $dOut = & $clef doc $f --emit-json $jPath --deny-warnings 2>&1
        if ($LASTEXITCODE -eq 0) { throw "expected --deny-warnings to exit non-zero!" }
        $raw = Get-Content $jPath -Raw
        if ($raw -notmatch 'DOC0001') { throw "missing DOC0001 LegacyXmlDocTag: $raw" }
        if ($raw -notmatch 'DOC0002') { throw "missing DOC0002 DetachedDocComment: $raw" }
        if ($raw -notmatch 'DOC0004') { throw "missing DOC0004 UnknownDocParam: $raw" }
        if ($raw -notmatch 'DOC0010') { throw "missing DOC0010 UnresolvedDocLink: $raw" }
    }

    # =========================================================================
    # DOC_06: `clef doc --diff` contract-aware semantic diff
    # =========================================================================
    Assert-Case 'DOC_06_ContractAwareDocDiff' {
        $v1 = Join-Path $tmpRoot 'diff_v1.clef'
        $v2Compat = Join-Path $tmpRoot 'diff_v2_compat.clef'
        $v2Break = Join-Path $tmpRoot 'diff_v2_break.clef'
        $j1 = Join-Path $tmpRoot 'diff_v1.json'
        $j2c = Join-Path $tmpRoot 'diff_v2c.json'
        $j2b = Join-Path $tmpRoot 'diff_v2b.json'
        @'
module DiffApi
/// Computes a positive result.
let compute (x: int) : int =
    require (x >= 0)
    ensure (fun r -> r > 0)
    x + 1
/// Kept function.
let keepMe (a: int) : int = a
'@ | Set-Content -Path $v1 -Encoding UTF8
        @'
module DiffApi
/// Computes a positive result.
let compute (x: int) : int =
    require (x >= 0)
    ensure (fun r -> r > 0)
    x + 1
/// Kept function.
let keepMe (a: int) : int = a
/// Additive new function.
let addedFn (b: int) : int = b * 2
'@ | Set-Content -Path $v2Compat -Encoding UTF8
        @'
module DiffApi
/// Strengthened require + weakened ensure, and removed keepMe!
let compute (x: int) : int =
    require (x >= 0)
    require (x < 100)
    x + 1
'@ | Set-Content -Path $v2Break -Encoding UTF8
        & $clef doc $v1 --emit-json $j1 | Out-Null
        & $clef doc $v2Compat --emit-json $j2c | Out-Null
        & $clef doc $v2Break --emit-json $j2b | Out-Null

        $cOut = (& $clef doc --diff $j1 $j2c 2>&1 | Out-String)
        if ($LASTEXITCODE -ne 0 -or $cOut -notmatch 'COMPATIBLE') { throw "expected COMPATIBLE diff: $cOut" }

        $bOut = (& $clef doc --diff $j1 $j2b 2>&1 | Out-String)
        if ($LASTEXITCODE -eq 0) { throw "expected breaking diff to exit non-zero: $bOut" }
        if ($bOut -notmatch 'StrengthenedRequire') { throw "missing StrengthenedRequire: $bOut" }
        if ($bOut -notmatch 'WeakenedEnsure') { throw "missing WeakenedEnsure: $bOut" }
        if ($bOut -notmatch 'RemovedItem') { throw "missing RemovedItem: $bOut" }
    }

    # =========================================================================
    # DOC_07: `clef test --doc` (clef run, check, prove, compile_fail, ignore, `# ` setup)
    # =========================================================================
    Assert-Case 'DOC_07_ClefTestDocExecutableDoctests' {
        $f = Join-Path $tmpRoot 'doc07.clef'
        @'
module Doc07

/// Doubles a non-negative integer.
///
/// ```clef
/// # let seed = 21
/// let v = doublePos seed
/// if v <> 42 then
///     Console.ewriteln "bad"
/// ```
///
/// ```clef,check
/// let _ = doublePos 5
/// ```
///
/// ```clef,prove
/// prove double_pos_ge (n: int) =
///     require (n >= 0 && n <= 1000000)
///     ensure (n + n >= n)
/// ```
///
/// ```clef,compile_fail(CCS8482)
/// let _ = doublePos (-5)
/// ```
///
/// ```clef,ignore
/// this is intentionally not valid clef syntax !!!
/// ```
let doublePos (n: int) : int =
    require (n >= 0 && n <= 1000000)
    ensure (fun r -> r >= n)
    n + n
'@ | Set-Content -Path $f -Encoding UTF8
        $tOut = (& $clef test --doc $f 2>&1 | Out-String)
        if ($LASTEXITCODE -ne 0) { throw "clef test --doc failed: $tOut" }
        if ($tOut -notmatch 'doctests: 4/4 passed, 0 failed') { throw "expected 4/4 passed doctests: $tOut" }
    }

    # =========================================================================
    # DOC_08: `clef-lsp` live hover (`///` + badges), completion (`[<Unlisted>]`
    #         omitted, `[<Advanced>]` demoted `sortText: "z_..."`), warning severity 2
    # =========================================================================
    Assert-Case 'DOC_08_LspHoverCompletionAndWarningSeverity' {
        $f = Join-Path $tmpRoot 'doc08_lsp.clef'
        $code = @"
module Doc08Lsp

/// Computes the magic sum of two numbers.
[<Experimental("Preview API")>]
[<MustUse("Bind the sum")>]
let magicSum (a: int) (b: int) : int = a + b

[<Unlisted>]
let hiddenInternal () : int = 0

[<Advanced>]
let expertHook () : int = 1

let caller () : int =
    magicSum 1 2
    magicSum 3 4
"@
        Set-Content -Path $f -Value $code -Encoding UTF8
        $uri = 'file:///' + ($f -replace '\\', '/')

        function Make-LspMsg([string]$json) {
            $bytes = [System.Text.Encoding]::UTF8.GetBytes($json)
            return "Content-Length: $($bytes.Length)`r`n`r`n$json"
        }

        $initReq = '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":null,"rootUri":null,"capabilities":{}}}'
        $openNotif = (@{
            jsonrpc = '2.0'; method = 'textDocument/didOpen'
            params = @{ textDocument = @{ uri = $uri; languageId = 'clef'; version = 1; text = $code } }
        } | ConvertTo-Json -Depth 6 -Compress)
        # Hover over `magicSum` on line 14 (0-indexed: line 14 col 6)
        $hoverReq = (@{
            jsonrpc = '2.0'; id = 2; method = 'textDocument/hover'
            params = @{ textDocument = @{ uri = $uri }; position = @{ line = 14; character = 6 } }
        } | ConvertTo-Json -Depth 6 -Compress)
        $compReq = (@{
            jsonrpc = '2.0'; id = 3; method = 'textDocument/completion'
            params = @{ textDocument = @{ uri = $uri }; position = @{ line = 14; character = 4 } }
        } | ConvertTo-Json -Depth 6 -Compress)
        $shutReq = '{"jsonrpc":"2.0","id":4,"method":"shutdown","params":null}'
        $exitNotif = '{"jsonrpc":"2.0","method":"exit","params":null}'

        $stream = (Make-LspMsg $initReq) + (Make-LspMsg $openNotif) + (Make-LspMsg $hoverReq) + (Make-LspMsg $compReq) + (Make-LspMsg $shutReq) + (Make-LspMsg $exitNotif)
        $psi = [System.Diagnostics.ProcessStartInfo]::new($lsp)
        $psi.RedirectStandardInput = $true
        $psi.RedirectStandardOutput = $true
        $psi.RedirectStandardError = $true
        $psi.UseShellExecute = $false
        $proc = [System.Diagnostics.Process]::Start($psi)
        $proc.StandardInput.Write($stream)
        $proc.StandardInput.Close()
        if (-not $proc.WaitForExit(15000)) {
            $proc.Kill()
            throw "clef-lsp timed out!"
        }
        $lspOut = $proc.StandardOutput.ReadToEnd()
        if ($lspOut -notmatch 'Computes the magic sum') { throw "LSP hover missing /// doc prose: $lspOut" }
        if ($lspOut -notmatch 'Experimental') { throw "LSP hover missing Experimental banner: $lspOut" }
        if ($lspOut -notmatch 'MustUse') { throw "LSP hover missing MustUse banner: $lspOut" }
        if ($lspOut -notmatch '"severity":2') { throw "LSP diagnostics missing warning severity 2 (CCS8900/CCS8901): $lspOut" }
        if ($lspOut -match 'hiddenInternal') { throw "LSP completion leaked [<Unlisted>] hiddenInternal!" }
        if ($lspOut -notmatch '"label":"expertHook"[^}]*"sortText":"z_expertHook"') { throw "LSP completion did not demote [<Advanced>] expertHook with sortText z_*: $lspOut" }
    }
}
finally {
    Remove-Item $tmpRoot -Recurse -Force -ErrorAction SilentlyContinue
}

Write-Host ""
Write-Host "Source Documentation R2G Summary: $passed passed, $failed failed"
if ($failed -ne 0) { exit 1 } else { exit 0 }
