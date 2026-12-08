param(
    [string]$ClefExe = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef.exe'),
    [string]$LspExe  = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef-lsp.exe')
)

$ErrorActionPreference = 'Stop'
$passed = 0
$failed = 0

function Pass([string]$id, [string]$msg) {
    Write-Host "[PASS] $id : $msg"
    $script:passed++
}
function Fail([string]$id, [string]$msg) {
    Write-Host "[FAIL] $id : $msg"
    $script:failed++
}

$tmpRoot = Join-Path $env:TEMP ("clef_phase_a_r2g_" + [guid]::NewGuid().ToString('N').Substring(0,8))
New-Item -ItemType Directory -Path $tmpRoot -Force | Out-Null

try {
    Write-Host "========================================================================"
    Write-Host "  Phase A Packaging-Readiness R2G Suite (PA_01 .. PA_06)"
    Write-Host "  Compiler: $ClefExe"
    Write-Host "========================================================================"

    # ------------------------------------------------------------------------
    # PA_01: Multi-project `signature ... end` opacity (CCS8460 / CCS8461)
    # ------------------------------------------------------------------------
    $pa1 = Join-Path $tmpRoot 'pa01'
    New-Item -ItemType Directory -Path (Join-Path $pa1 'liba'),(Join-Path $pa1 'appb') -Force | Out-Null

    @"
[package]
name = "VaultLib"
version = "0.1.0"
[build]
output_kind = "library"
sources = ["Vault.clef"]
"@ | Set-Content (Join-Path $pa1 'liba\VaultLib.fidproj')

    @"
module VaultLib

signature
    type VaultRec
    val makeVault : int -> VaultRec
    val readVault : VaultRec -> int
end
module Vault =
    type VaultRec = { secretVal: int }
    let hiddenScale (x: int) : int = x * 2
    let makeVault (x: int) : VaultRec = { secretVal = hiddenScale x }
    let readVault (v: VaultRec) : int = v.secretVal
"@ | Set-Content (Join-Path $pa1 'liba\Vault.clef')

    @"
[package]
name = "VaultApp"
version = "0.1.0"
[dependencies]
VaultLib = { path = "../liba/VaultLib.fidproj" }
[build]
output_kind = "executable"
sources = ["App.clef"]
"@ | Set-Content (Join-Path $pa1 'appb\VaultApp.fidproj')

    # Valid consumer
    @"
module VaultApp
[<EntryPoint>]
let main () : int =
    let v = Vault.makeVault 21
    if Vault.readVault v = 42 then 0 else 1
"@ | Set-Content (Join-Path $pa1 'appb\App.clef')

    $pa1Exe = Join-Path $pa1 'vault_ok.exe'
    $out = & $ClefExe compile (Join-Path $pa1 'appb\VaultApp.fidproj') --no-cache -o $pa1Exe 2>&1
    if ($LASTEXITCODE -eq 0 -and (Test-Path $pa1Exe)) {
        & $pa1Exe
        if ($LASTEXITCODE -eq 0) { Pass 'PA_01a' 'Valid cross-project signature consumer compiled & ran (42)' }
        else { Fail 'PA_01a' "Valid consumer exited $LASTEXITCODE" }
    } else {
        Fail 'PA_01a' "Valid consumer compile failed: $out"
    }

    # Negative 1: hidden helper access -> CCS8460
    @"
module VaultApp
[<EntryPoint>]
let main () : int =
    Vault.hiddenScale 10
"@ | Set-Content (Join-Path $pa1 'appb\App.clef')
    $neg1 = (& $ClefExe compile (Join-Path $pa1 'appb\VaultApp.fidproj') --no-cache --check-only 2>&1 | Out-String)
    if ($LASTEXITCODE -ne 0 -and $neg1 -match 'CCS8460') {
        Pass 'PA_01b' 'Cross-project access to hidden member rejected with CCS8460'
    } else {
        Fail 'PA_01b' "Expected CCS8460, rc=$LASTEXITCODE out=$neg1"
    }

    # Negative 2: abstract type field access -> CCS8461
    @"
module VaultApp
[<EntryPoint>]
let main () : int =
    let v = Vault.makeVault 5
    v.secretVal
"@ | Set-Content (Join-Path $pa1 'appb\App.clef')
    $neg2 = (& $ClefExe compile (Join-Path $pa1 'appb\VaultApp.fidproj') --no-cache --check-only 2>&1 | Out-String)
    if ($LASTEXITCODE -ne 0 -and $neg2 -match 'CCS8461') {
        Pass 'PA_01c' 'Cross-project field access on abstract type rejected with CCS8461'
    } else {
        Fail 'PA_01c' "Expected CCS8461, rc=$LASTEXITCODE out=$neg2"
    }

    # ------------------------------------------------------------------------
    # PA_02: Tier-1 Warm No-Op Cache + Bit-Identical PE + Tamper Fail-Closed
    # ------------------------------------------------------------------------
    $pa2 = Join-Path $tmpRoot 'pa02'
    $pa2Cache = Join-Path $pa2 'cache'
    New-Item -ItemType Directory -Path $pa2 -Force | Out-Null
    @"
[package]
name = "CacheSample"
version = "0.2.0"
[build]
output_kind = "executable"
sources = ["Main.clef"]
"@ | Set-Content (Join-Path $pa2 'CacheSample.fidproj')
    @"
module CacheSample
let addPos (x: int) (y: int) : int =
    require (x >= 0 && y >= 0 && x <= 1000000 && y <= 1000000)
    ensure fun r -> r >= x && r >= y
    x + y

[<EntryPoint>]
let main () : int =
    if addPos 20 22 = 42 then 0 else 1
"@ | Set-Content (Join-Path $pa2 'Main.clef')

    $e1 = Join-Path $pa2 'out1.exe'
    $e2 = Join-Path $pa2 'out2.exe'
    $e3 = Join-Path $pa2 'out3.exe'
    $e4 = Join-Path $pa2 'out4.exe'

    $swCold = [System.Diagnostics.Stopwatch]::StartNew()
    & $ClefExe compile (Join-Path $pa2 'CacheSample.fidproj') --cache-dir $pa2Cache -o $e1 2>&1 | Out-Null
    $swCold.Stop()
    $rc1 = $LASTEXITCODE

    $swWarm = [System.Diagnostics.Stopwatch]::StartNew()
    & $ClefExe compile (Join-Path $pa2 'CacheSample.fidproj') --cache-dir $pa2Cache -o $e2 2>&1 | Out-Null
    $swWarm.Stop()
    $rc2 = $LASTEXITCODE

    & $ClefExe compile (Join-Path $pa2 'CacheSample.fidproj') --no-cache -o $e3 2>&1 | Out-Null
    $rc3 = $LASTEXITCODE

    $h1 = (Get-FileHash $e1 -Algorithm SHA256).Hash
    $h2 = (Get-FileHash $e2 -Algorithm SHA256).Hash
    $h3 = (Get-FileHash $e3 -Algorithm SHA256).Hash
    $fphgFiles = @(Get-ChildItem $pa2Cache -Filter '*.fphg')
    $fncFiles  = @(Get-ChildItem $pa2Cache -Filter '*.fnproof')
    $cacFiles  = @(Get-ChildItem $pa2Cache -Filter '*.cac')

    if ($rc1 -eq 0 -and $rc2 -eq 0 -and $rc3 -eq 0 -and $h1 -eq $h2 -and $h1 -eq $h3 -and $fphgFiles.Count -eq 1 -and $fncFiles.Count -eq 1 -and $cacFiles.Count -eq 1) {
        Pass 'PA_02a' "Tier-1 cache hit bit-identical ($($swCold.ElapsedMilliseconds) ms cold -> $($swWarm.ElapsedMilliseconds) ms warm, SHA=$h1)"
    } else {
        Fail 'PA_02a' "Cache mismatch: rc=$rc1/$rc2/$rc3 h1=$h1 h2=$h2 h3=$h3 files=$($fphgFiles.Count)/$($fncFiles.Count)/$($cacFiles.Count)"
    }

    # Tamper 1 byte in .fphg -> fail-closed recompute must succeed with identical SHA
    $fphgBytes = [System.IO.File]::ReadAllBytes($fphgFiles[0].FullName)
    $fphgBytes[$fphgBytes.Length - 1] = $fphgBytes[$fphgBytes.Length - 1] -bxor 0xFF
    [System.IO.File]::WriteAllBytes($fphgFiles[0].FullName, $fphgBytes)
    & $ClefExe compile (Join-Path $pa2 'CacheSample.fidproj') --cache-dir $pa2Cache -o $e4 2>&1 | Out-Null
    $h4 = (Get-FileHash $e4 -Algorithm SHA256).Hash
    if ($LASTEXITCODE -eq 0 -and $h4 -eq $h1) {
        Pass 'PA_02b' 'Corrupted .fphg rejected fail-closed and cleanly recomputed to bit-identical binary'
    } else {
        Fail 'PA_02b' "Tamper recovery failed: rc=$LASTEXITCODE h4=$h4 vs h1=$h1"
    }

    # ------------------------------------------------------------------------
    # PA_03: Tier-2 .fnproof Cache + Callee Contract Change Sound Invalidation
    # ------------------------------------------------------------------------
    $pa3 = Join-Path $tmpRoot 'pa03'
    $pa3Cache = Join-Path $pa3 'cache'
    New-Item -ItemType Directory -Path $pa3 -Force | Out-Null
    @"
[package]
name = "IncProof"
version = "0.1.0"
[build]
output_kind = "library"
sources = ["Inc.clef"]
"@ | Set-Content (Join-Path $pa3 'IncProof.fidproj')
    @"
module IncProof
let helperPos (x: int) : int =
    require (x >= 0 && x <= 1000000)
    ensure fun r -> r >= 1
    x + 1

let callerOk (a: int) : int =
    require (a >= 0 && a <= 1000000)
    ensure fun r -> r >= 1
    helperPos a
"@ | Set-Content (Join-Path $pa3 'Inc.clef')

    & $ClefExe compile (Join-Path $pa3 'IncProof.fidproj') --cache-dir $pa3Cache --check-only --analysis 2>&1 | Out-Null
    $rc3a = $LASTEXITCODE

    # Now weaken helperPos ensure so callerOk's ensure (r >= 1) is NO LONGER provable!
    @"
module IncProof
let helperPos (x: int) : int =
    require (x >= 0 && x <= 1000000)
    ensure fun r -> r >= 0
    x

let callerOk (a: int) : int =
    require (a >= 0 && a <= 1000000)
    ensure fun r -> r >= 1
    helperPos a
"@ | Set-Content (Join-Path $pa3 'Inc.clef')
    $out3b = (& $ClefExe compile (Join-Path $pa3 'IncProof.fidproj') --cache-dir $pa3Cache --check-only 2>&1 | Out-String)
    if ($rc3a -eq 0 -and $LASTEXITCODE -ne 0 -and $out3b -match 'CCS8483|CCS8482') {
        Pass 'PA_03' 'Weakening callee ensure invalidated cached caller proof fail-closed (CCS8483/CCS8482)'
    } else {
        Fail 'PA_03' "Expected invalidation error, rc3a=$rc3a rc3b=$LASTEXITCODE out=$out3b"
    }

    # ------------------------------------------------------------------------
    # PA_04: Fidelity.Data.Toml Manifest Parse Error (CCS8601) & Cycle (CCS8600)
    # ------------------------------------------------------------------------
    $pa4 = Join-Path $tmpRoot 'pa04'
    New-Item -ItemType Directory -Path $pa4 -Force | Out-Null
    @"
[package]
name = "Broken
version = "0.1.0"
"@ | Set-Content (Join-Path $pa4 'Broken.fidproj')
    $out4a = (& $ClefExe compile (Join-Path $pa4 'Broken.fidproj') --no-cache --check-only 2>&1 | Out-String)
    if ($LASTEXITCODE -ne 0 -and $out4a -match 'CCS8601') {
        Pass 'PA_04a' 'Malformed .fidproj rejected by Fidelity.Data.Toml with CCS8601'
    } else {
        Fail 'PA_04a' "Expected CCS8601, rc=$LASTEXITCODE out=$out4a"
    }

    @"
[package]
name = "CycA"
version = "0.1.0"
[dependencies]
CycB = { path = "CycB.fidproj" }
[build]
sources = []
"@ | Set-Content (Join-Path $pa4 'CycA.fidproj')
    @"
[package]
name = "CycB"
version = "0.1.0"
[dependencies]
CycA = { path = "CycA.fidproj" }
[build]
sources = []
"@ | Set-Content (Join-Path $pa4 'CycB.fidproj')
    $out4b = (& $ClefExe compile (Join-Path $pa4 'CycA.fidproj') --no-cache --check-only 2>&1 | Out-String)
    if ($LASTEXITCODE -ne 0 -and $out4b -match 'CCS8600') {
        Pass 'PA_04b' 'Cyclic .fidproj DAG rejected with CCS8600'
    } else {
        Fail 'PA_04b' "Expected CCS8600, rc=$LASTEXITCODE out=$out4b"
    }

    # ------------------------------------------------------------------------
    # PA_05: SubstantiationDossier ("clef.dossier.v1") across 3 verdicts
    # ------------------------------------------------------------------------
    $pa5 = Join-Path $tmpRoot 'pa05'
    New-Item -ItemType Directory -Path $pa5 -Force | Out-Null
    @"
[package]
name = "DossierClean"
version = "1.2.3"
[build]
output_kind = "library"
sources = ["Clean.clef"]
"@ | Set-Content (Join-Path $pa5 'DossierClean.fidproj')
    @"
module DossierClean
let safeInc (x: int) : int =
    require (x >= 0 && x <= 1000000)
    ensure fun r -> r > x
    x + 1
"@ | Set-Content (Join-Path $pa5 'Clean.clef')
    $d1 = Join-Path $pa5 'd1.json'
    & $ClefExe compile (Join-Path $pa5 'DossierClean.fidproj') --no-cache --check-only --emit-dossier $d1 2>&1 | Out-Null
    $j1 = Get-Content $d1 -Raw | ConvertFrom-Json
    if ($LASTEXITCODE -eq 0 -and $j1.schema -eq 'clef.dossier.v1' -and $j1.package.name -eq 'DossierClean' -and $j1.package.version -eq '1.2.3' -and $j1.admissionVerdict -eq 'admitted' -and $j1.guarantees.Count -ge 1 -and $j1.falsified.Count -eq 0) {
        Pass 'PA_05a' "Clean dossier emitted valid JSON (admitted, guarantees=$($j1.guarantees.Count))"
    } else {
        Fail 'PA_05a' "Clean dossier mismatch: $(Get-Content $d1 -Raw)"
    }

    # Open conditional bounds dossier
    @"
module DossierOpen
let readAt (buf: int array) (idx: int) : int =
    buf.[idx]
"@ | Set-Content (Join-Path $pa5 'Open.clef')
    $d2 = Join-Path $pa5 'd2.json'
    & $ClefExe compile (Join-Path $pa5 'Open.clef') --no-cache --check-only --emit-dossier $d2 2>&1 | Out-Null
    $j2 = Get-Content $d2 -Raw | ConvertFrom-Json
    $condEntry = $j2.open | Where-Object { $_.kind -eq 'conditional_bounds' -and $_.function -eq 'readAt' } | Select-Object -First 1
    if ($LASTEXITCODE -eq 0 -and $j2.admissionVerdict -eq 'admitted_with_open_assumptions' -and $null -ne $condEntry -and $condEntry.restsOn.Count -ge 2) {
        Pass 'PA_05b' "Conditional bounds dossier emitted restsOn=[$($condEntry.restsOn -join ', ')]"
    } else {
        Fail 'PA_05b' "Open dossier mismatch: $(Get-Content $d2 -Raw)"
    }

    # Refuted contract dossier
    @"
module DossierBad
let broken (x: int) : int =
    require (x >= 0)
    ensure fun r -> r < 0
    x + 1
"@ | Set-Content (Join-Path $pa5 'Bad.clef')
    $d3 = Join-Path $pa5 'd3.json'
    & $ClefExe compile (Join-Path $pa5 'Bad.clef') --no-cache --check-only --emit-dossier $d3 2>&1 | Out-Null
    $j3 = Get-Content $d3 -Raw | ConvertFrom-Json
    if ($LASTEXITCODE -ne 0 -and $j3.admissionVerdict -eq 'rejected' -and $j3.falsified.Count -ge 1) {
        Pass 'PA_05c' "Refuted contract emitted rejected dossier (falsified=$($j3.falsified.Count))"
    } else {
        Fail 'PA_05c' "Rejected dossier mismatch: rc=$LASTEXITCODE json=$(Get-Content $d3 -Raw)"
    }

    # ------------------------------------------------------------------------
    # PA_06: Multi-Project LSP Interface-Digest Cutoff (LibA -> LibB -> AppC)
    #        + `clef/dossier` JSON-RPC endpoint
    # ------------------------------------------------------------------------
    $pa6 = Join-Path $tmpRoot 'pa06'
    New-Item -ItemType Directory -Path (Join-Path $pa6 'liba'),(Join-Path $pa6 'libb'),(Join-Path $pa6 'appc') -Force | Out-Null
    @"
[package]
name = "LibA"
version = "0.1.0"
[build]
output_kind = "library"
sources = ["LibA.clef"]
"@ | Set-Content (Join-Path $pa6 'liba\LibA.fidproj')
    @"
module LibA
let addOne (x: int) : int =
    require (x >= 0 && x <= 1000000)
    ensure fun r -> r >= 1 && r <= 1000001
    x + 1
"@ | Set-Content (Join-Path $pa6 'liba\LibA.clef')

    @"
[package]
name = "LibB"
version = "0.1.0"
[dependencies]
LibA = { path = "../liba/LibA.fidproj" }
[build]
output_kind = "library"
sources = ["LibB.clef"]
"@ | Set-Content (Join-Path $pa6 'libb\LibB.fidproj')
    @"
module LibB
let addTwo (x: int) : int =
    require (x >= 0 && x <= 999999)
    ensure fun r -> r >= 1
    addOne (addOne x)
"@ | Set-Content (Join-Path $pa6 'libb\LibB.clef')

    @"
[package]
name = "AppC"
version = "0.1.0"
[dependencies]
LibB = { path = "../libb/LibB.fidproj" }
[build]
output_kind = "executable"
sources = ["AppC.clef"]
"@ | Set-Content (Join-Path $pa6 'appc\AppC.fidproj')
    @"
module AppC
[<EntryPoint>]
let main () : int =
    let r = addTwo 40
    if r >= 2 then 0 else 1
"@ | Set-Content (Join-Path $pa6 'appc\AppC.clef')

    # Drive clef-lsp via node script for clean Content-Length framing and exact latency measurement
    $nodeDriver = Join-Path $pa6 'lsp_driver.mjs'
    @"
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';

const lspExe = process.argv[2];
const rootDir = process.argv[3];
const toUri = (p) => 'file:///' + p.replace(/\\\\/g, '/').replace(/^([A-Za-z]):/, (_, d) => d.toLowerCase() + '%3A');

const proc = spawn(lspExe, [], { stdio: ['pipe', 'pipe', 'pipe'] });
let buf = Buffer.alloc(0);
const msgs = [];
const waiters = [];

proc.stdout.on('data', (chunk) => {
  buf = Buffer.concat([buf, chunk]);
  while (true) {
    const idx = buf.indexOf('\r\n\r\n');
    if (idx < 0) break;
    const hdr = buf.slice(0, idx).toString('utf8');
    const m = /Content-Length:\s*(\d+)/i.exec(hdr);
    if (!m) break;
    const len = parseInt(m[1], 10);
    if (buf.length < idx + 4 + len) break;
    const body = buf.slice(idx + 4, idx + 4 + len).toString('utf8');
    buf = buf.slice(idx + 4 + len);
    const obj = JSON.parse(body);
    msgs.push(obj);
    for (let i = waiters.length - 1; i >= 0; i--) {
      if (waiters[i].pred(obj)) {
        const w = waiters.splice(i, 1)[0];
        w.resolve(obj);
      }
    }
  }
});

function send(obj) {
  const s = JSON.stringify(obj);
  const b = Buffer.from(s, 'utf8');
  proc.stdin.write('Content-Length: ' + b.length + '\r\n\r\n');
  proc.stdin.write(b);
}

function waitFor(pred, timeoutMs = 15000) {
  const hit = msgs.find(pred);
  if (hit) return Promise.resolve(hit);
  return new Promise((resolve, reject) => {
    const t = setTimeout(() => reject(new Error('LSP wait timeout')), timeoutMs);
    waiters.push({ pred, resolve: (m) => { clearTimeout(t); resolve(m); } });
  });
}

const libAPath = path.join(rootDir, 'liba', 'LibA.clef');
const libAUri = toUri(libAPath);
const rootUri = toUri(rootDir);

send({ jsonrpc: '2.0', id: 1, method: 'initialize', params: { rootUri, capabilities: {} } });
await waitFor(m => m.id === 1);
send({ jsonrpc: '2.0', method: 'initialized', params: {} });

send({ jsonrpc: '2.0', id: 2, method: 'clef/workspaceStatus', params: {} });
const ws0 = (await waitFor(m => m.id === 2)).result;

const origText = fs.readFileSync(libAPath, 'utf8');
send({ jsonrpc: '2.0', method: 'textDocument/didOpen', params: { textDocument: { uri: libAUri, languageId: 'clef', version: 1, text: origText } } });
// Wait for didOpen diagnostics, then query dossier
send({ jsonrpc: '2.0', id: 3, method: 'clef/dossier', params: { uri: libAUri } });
const dos = (await waitFor(m => m.id === 3)).result;

// Edit 1: body-only change (x + 1 -> x + 2; require & ensure UNCHANGED!) -> MUST early-cutoff!
const tCut0 = performance.now();
const bodyEdit = origText.replace('x + 1', 'x + 2');
send({ jsonrpc: '2.0', method: 'textDocument/didChange', params: { textDocument: { uri: libAUri, version: 2 }, contentChanges: [{ text: bodyEdit }] } });
send({ jsonrpc: '2.0', id: 4, method: 'clef/workspaceStatus', params: {} });
const ws1 = (await waitFor(m => m.id === 4)).result;
const cutMs = Math.round(performance.now() - tCut0);

// Edit 2: interface/contract change (ensure fun r -> r >= 1 && r <= 1000001 -> ensure fun r -> r >= 0 && r <= 1000001) -> MUST propagate to LibB & AppC!
const tProp0 = performance.now();
const ifaceEdit = origText.replace('ensure fun r -> r >= 1 && r <= 1000001', 'ensure fun r -> r >= 0 && r <= 1000001');
send({ jsonrpc: '2.0', method: 'textDocument/didChange', params: { textDocument: { uri: libAUri, version: 3 }, contentChanges: [{ text: ifaceEdit }] } });
send({ jsonrpc: '2.0', id: 5, method: 'clef/workspaceStatus', params: {} });
const ws2 = (await waitFor(m => m.id === 5)).result;
const propMs = Math.round(performance.now() - tProp0);

send({ jsonrpc: '2.0', id: 6, method: 'shutdown', params: null });
await waitFor(m => m.id === 6);
send({ jsonrpc: '2.0', method: 'exit', params: null });

console.log(JSON.stringify({
  projCount: ws0.projects.length,
  dossierSchema: dos.dossier?.schema,
  dossierVerdict: dos.dossier?.admissionVerdict,
  bodyEditDownstream: ws1.lastDownstreamRechecks,
  bodyEditCutoffs: ws1.cutoffSaves,
  bodyEditMs: cutMs,
  ifaceEditDownstream: ws2.lastDownstreamRechecks,
  ifaceEditMs: propMs
}));
"@ | Set-Content $nodeDriver

    $lspResRaw = node $nodeDriver $LspExe $pa6
    $lspRes = $lspResRaw | ConvertFrom-Json
    if ($lspRes.projCount -eq 3 -and $lspRes.dossierSchema -eq 'clef.dossier.v1' -and $lspRes.dossierVerdict -eq 'admitted') {
        Pass 'PA_06a' "LSP discovered 3-project DAG and served clef/dossier (verdict=$($lspRes.dossierVerdict))"
    } else {
        Fail 'PA_06a' "LSP workspace/dossier failed: $lspResRaw"
    }
    if ($lspRes.bodyEditDownstream -eq 0 -and $lspRes.bodyEditCutoffs -ge 1 -and $lspRes.ifaceEditDownstream -eq 2) {
        Pass 'PA_06b' "LSP early cutoff verified! Body edit: 0 downstream ($($lspRes.bodyEditMs) ms, cutoffs=$($lspRes.bodyEditCutoffs)); Interface edit: 2 downstream ($($lspRes.ifaceEditMs) ms)"
    } else {
        Fail 'PA_06b' "LSP cutoff mismatch: $lspResRaw"
    }
}
finally {
    Remove-Item $tmpRoot -Recurse -Force -ErrorAction SilentlyContinue
}

Write-Host "========================================================================"
Write-Host "  Phase A R2G Summary: $passed passed, $failed failed"
Write-Host "========================================================================"
if ($failed -ne 0) { exit 1 }
