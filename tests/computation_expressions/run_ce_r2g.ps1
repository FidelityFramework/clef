param(
    [string]$ClefExe = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef.exe')
)
$ErrorActionPreference = 'Continue'
$dir = Split-Path -Parent $MyInvocation.MyCommand.Path
$tmpDir = Join-Path $env:TEMP "clef_ce_r2g_$([System.Diagnostics.Process]::GetCurrentProcess().Id)"
New-Item -ItemType Directory -Force -Path $tmpDir | Out-Null

$pass = 0
$fail = 0

function Assert-Test([string]$name, [bool]$cond, [string]$detail) {
    if ($cond) {
        Write-Host "[PASS] $name ($detail)"
        $script:pass++
    } else {
        Write-Host "[FAIL] $name ($detail)"
        $script:fail++
    }
}

function Run-Check([string]$file) {
    $p = Join-Path $dir $file
    $out = (& $ClefExe compile $p --check-only --analysis 2>&1) -join "`n"
    $code = $LASTEXITCODE
    $dis = -1; $tot = -1; $viol = -1; $pend = -1
    if ($out -match 'obligations:\s*(\d+)/(\d+)\s*discharged\s*\((\d+)\s*violated,\s*(\d+)\s*pending\)') {
        $dis = [int]$Matches[1]; $tot = [int]$Matches[2]; $viol = [int]$Matches[3]; $pend = [int]$Matches[4]
    } elseif ($out -match 'obligations:\s*(\d+)/(\d+)\s*discharged') {
        $dis = [int]$Matches[1]; $tot = [int]$Matches[2]; $viol = 0; $pend = $tot - $dis
    }
    return @{ Code = $code; Discharged = $dis; Total = $tot; Violated = $viol; Pending = $pend; Raw = $out }
}

function Run-Native([string]$file, [string]$tag) {
    $p = Join-Path $dir $file
    $exe = Join-Path $tmpDir "$tag.exe"
    $out = (& $ClefExe compile $p -o $exe 2>&1) -join "`n"
    $code = $LASTEXITCODE
    if ($code -ne 0 -or -not (Test-Path $exe)) {
        return @{ CompileCode = $code; RunCode = -1; Stdout = ""; Raw = $out }
    }
    $psi = New-Object System.Diagnostics.ProcessStartInfo
    $psi.FileName = $exe
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    $psi.UseShellExecute = $false
    $proc = [System.Diagnostics.Process]::Start($psi)
    $stdout = $proc.StandardOutput.ReadToEnd()
    $proc.WaitForExit(15000) | Out-Null
    return @{ CompileCode = 0; RunCode = $proc.ExitCode; Stdout = $stdout.Trim(); Raw = $out }
}

function Run-Mlir([string]$file, [string]$tag) {
    $p = Join-Path $dir $file
    $mlir = Join-Path $tmpDir "$tag.mlir"
    $out = (& $ClefExe compile $p --emit-ir -o $mlir 2>&1) -join "`n"
    $code = $LASTEXITCODE
    $text = if (Test-Path $mlir) { [System.IO.File]::ReadAllText($mlir) } else { "" }
    return @{ Code = $code; Text = $text; Raw = $out }
}

function Run-Jsir([string]$file, [string]$tag, [string]$harnessJs = "") {
    $p = Join-Path $dir $file
    $mjs = Join-Path $tmpDir "$tag.mjs"
    $out = (& $ClefExe compile $p --target jsir -o $mjs 2>&1) -join "`n"
    $code = $LASTEXITCODE
    if ($code -ne 0 -or -not (Test-Path $mjs) -or (Get-Item $mjs).Length -eq 0) {
        return @{ CompileCode = $code; RunCode = -1; Stdout = ""; Js = ""; Raw = $out }
    }
    $jsText = [System.IO.File]::ReadAllText($mjs)
    if ($harnessJs -ne "") {
        $runFile = Join-Path $tmpDir "${tag}_run.mjs"
        $mjsUrl = "file:///" + ($mjs -replace '\\','/')
        [System.IO.File]::WriteAllText($runFile, ($harnessJs.Replace('__MOD__', $mjsUrl)))
        $runOut = (& node $runFile 2>&1) -join "`n"
        $runCode = $LASTEXITCODE
        return @{ CompileCode = 0; RunCode = $runCode; Stdout = $runOut.Trim(); Js = $jsText; Raw = $out }
    }
    $runOut = (& node $mjs 2>&1) -join "`n"
    $runCode = $LASTEXITCODE
    return @{ CompileCode = 0; RunCode = $runCode; Stdout = $runOut.Trim(); Js = $jsText; Raw = $out }
}

Write-Host "=== User-Defined Computation Expressions Red-to-Green Battery ==="

# CE_01: Result monadic + short-circuit (Native + JSIR parity)
$n1 = Run-Native 'CE_01_ResultMonadicAndShortCircuit.clef' 'ce01'
$j1 = Run-Jsir 'CE_01_ResultMonadicAndShortCircuit.clef' 'ce01'
Assert-Test 'CE_01_ResultMonadicAndShortCircuit' ($n1.CompileCode -eq 0 -and $n1.RunCode -eq 0 -and $n1.Stdout -eq 'OK=42;ERR=-1;MATCH=100' -and $j1.CompileCode -eq 0 -and $j1.RunCode -eq 0 -and $j1.Stdout -eq 'OK=42;ERR=-1;MATCH=100') "nat=$($n1.CompileCode)/'$($n1.Stdout)' js=$($j1.CompileCode)/'$($j1.Stdout)'"

# CE_02: ProofKernel path-sensitive bounds across let! + negative unbounded
$c2p = Run-Check 'CE_02_ProofKernelPathSensitiveBounds.clef'
$c2n = Run-Check 'CE_02_Neg_Unbounded.clef'
Assert-Test 'CE_02_ProofKernelPathSensitiveBounds' ($c2p.Code -eq 0 -and $c2p.Violated -eq 0 -and $c2p.Total -ge 1 -and $c2p.Pending -eq 0 -and ($c2n.Pending -ge 1 -or $c2n.Violated -ge 1 -or $c2n.Code -ne 0)) "pos=exit:$($c2p.Code),ob:$($c2p.Discharged)/$($c2p.Total),pend:$($c2p.Pending) neg=exit:$($c2n.Code),pend:$($c2n.Pending)"

# CE_03: Erased contracts inside CE body (all 3 erased contracts proved at T2, 0 violated, 0 runtime contract ops in MLIR)
$c3 = Run-Check 'CE_03_ErasedContractsInsideCE.clef'
$m3 = Run-Mlir 'CE_03_ErasedContractsInsideCE.clef' 'ce03'
$n3 = Run-Native 'CE_03_ErasedContractsInsideCE.clef' 'ce03'
$c3Proved = ($c3.Raw -match 'contracts:\s*3/4\s*proved') -and ($c3.Raw -notmatch 'refuted|unsettled')
Assert-Test 'CE_03_ErasedContractsInsideCE' ($c3.Code -eq 0 -and $c3.Violated -eq 0 -and $c3Proved -and $m3.Code -eq 0 -and ($m3.Text -notmatch 'contract|prove|require') -and $n3.RunCode -eq 0 -and $n3.Stdout -eq 'SUM=45') "chk=$($c3.Code)/proved=$c3Proved nat='$($n3.Stdout)'"

# CE_04: Record builder & parameterized module builder (zero heap closures)
$n4 = Run-Native 'CE_04_RecordAndParameterizedBuilder.clef' 'ce04'
$m4 = Run-Mlir 'CE_04_RecordAndParameterizedBuilder.clef' 'ce04'
$noMalloc4 = ($m4.Code -eq 0) -and ($m4.Text -notmatch '@malloc')
Assert-Test 'CE_04_RecordAndParameterizedBuilder' ($n4.CompileCode -eq 0 -and $n4.RunCode -eq 0 -and $n4.Stdout -eq 'REC=42;PARAM=115' -and $noMalloc4) "nat=$($n4.CompileCode)/'$($n4.Stdout)' noMalloc=$noMalloc4"

# CE_05: Overloaded Bind & Source lifting + negative CCS8490
$n5 = Run-Native 'CE_05_OverloadedBindAndSourceLifting.clef' 'ce05'
$c5n = Run-Check 'CE_05_Neg_NoOverload.clef'
Assert-Test 'CE_05_OverloadedBindAndSourceLifting' ($n5.CompileCode -eq 0 -and $n5.RunCode -eq 0 -and $n5.Stdout -eq 'OVERLOAD=77' -and $c5n.Code -ne 0 -and $c5n.Raw -match 'CCS8490') "nat=$($n5.CompileCode)/'$($n5.Stdout)' negExit=$($c5n.Code) has8490=$($c5n.Raw -match 'CCS8490')"

# CE_06: Arity-aware MergeSources / Bind3Return / BindReturn + negative CCS8493
$n6 = Run-Native 'CE_06_ArityMergeAndBindReturn.clef' 'ce06'
$c6n = Run-Check 'CE_06_Neg_Ambiguous.clef'
Assert-Test 'CE_06_ArityMergeAndBindReturn' ($n6.CompileCode -eq 0 -and $n6.RunCode -eq 0 -and $n6.Stdout -eq 'B3R=42;MRG=42' -and $c6n.Code -ne 0 -and $c6n.Raw -match 'CCS8493') "nat=$($n6.CompileCode)/'$($n6.Stdout)' negExit=$($c6n.Code) has8493=$($c6n.Raw -match 'CCS8493')"

# CE_07: Flat yield folding + overloaded YieldInto & CustomOperation (Native + JSIR, zero closures)
$n7 = Run-Native 'CE_07_FlatYieldAndOverloadedCustomOps.clef' 'ce07'
$j7 = Run-Jsir 'CE_07_FlatYieldAndOverloadedCustomOps.clef' 'ce07'
$m7 = Run-Mlir 'CE_07_FlatYieldAndOverloadedCustomOps.clef' 'ce07'
$noClosure7 = ($m7.Code -eq 0) -and ($m7.Text -notmatch '@__clef_lam_')
Assert-Test 'CE_07_FlatYieldAndOverloadedCustomOps' ($n7.CompileCode -eq 0 -and $n7.RunCode -eq 0 -and $n7.Stdout -eq 'FLAT=1075' -and $j7.CompileCode -eq 0 -and $j7.RunCode -eq 0 -and $j7.Stdout -eq 'FLAT=1075' -and $noClosure7) "nat=$($n7.CompileCode)/'$($n7.Stdout)' js=$($j7.CompileCode)/'$($j7.Stdout)' noClosure=$noClosure7"

# CE_08: Typestate builder ProofKernel rejection (valid passes, invalid fires CCS8482/CCS8483)
$c8p = Run-Check 'CE_08_Pos_TypestateValid.clef'
$c8n = Run-Check 'CE_08_TypestateBuilderProofRejection.clef'
Assert-Test 'CE_08_TypestateBuilderProofRejection' ($c8p.Code -eq 0 -and $c8p.Violated -eq 0 -and $c8n.Code -ne 0 -and ($c8n.Raw -match 'CCS8482|CCS8483')) "pos=$($c8p.Code) neg=$($c8n.Code) diag=$($c8n.Raw -match 'CCS8482|CCS8483')"

# CE_09: Signature-sealed builder + proven algebraic law + CCS8460 hidden helper
$n9 = Run-Native 'CE_09_SignatureSealedBuilderAndLaws.clef' 'ce09'
$c9n = Run-Check 'CE_09_Neg_HiddenHelper.clef'
Assert-Test 'CE_09_SignatureSealedBuilderAndLaws' ($n9.CompileCode -eq 0 -and $n9.RunCode -eq 0 -and $n9.Stdout -eq 'SEALED=55' -and $c9n.Code -ne 0 -and $c9n.Raw -match 'CCS8460') "nat=$($n9.CompileCode)/'$($n9.Stdout)' neg=$($c9n.Code) has8460=$($c9n.Raw -match 'CCS8460')"

# CE_10: use / use! deterministic LIFO cleanup (normal + short-circuit Error)
$n10 = Run-Native 'CE_10_UseBangDeterministicCleanup.clef' 'ce10'
Assert-Test 'CE_10_UseBangDeterministicCleanup' ($n10.CompileCode -eq 0 -and $n10.RunCode -eq 0 -and $n10.Stdout -eq 'OK=10,20,-20,-10;ERR=10,-10') "nat=$($n10.CompileCode)/'$($n10.Stdout)'"

# CE_11: and! fractional permissions (concurrent reads OK, conflicting write fires CCS8470)
$c11p = Run-Check 'CE_11_AndBangFractionalPermissions.clef'
$c11n = Run-Check 'CE_11_Neg_ConflictingWrite.clef'
Assert-Test 'CE_11_AndBangFractionalPermissions' ($c11p.Code -eq 0 -and $c11p.Violated -eq 0 -and $c11n.Code -ne 0 -and $c11n.Raw -match 'CCS8470') "pos=$($c11p.Code) neg=$($c11n.Code) has8470=$($c11n.Raw -match 'CCS8470')"

# CE_12: User-defined [<CeAsync>] PromiseCe -> JSIR native async/await/Promise.all
$j12 = Run-Jsir 'CE_12_PromiseCeZeroGlueWorker.clef' 'ce12' "import * as m from '__MOD__'; const r = await m.runDemo(); console.log('PROMISE=' + r);"
$hasAsync12 = ($j12.Js -match 'async\s+function') -and ($j12.Js -match 'await\s+') -and ($j12.Js -match 'Promise\.all')
Assert-Test 'CE_12_PromiseCeZeroGlueWorker' ($j12.CompileCode -eq 0 -and $j12.RunCode -eq 0 -and $j12.Stdout -eq 'PROMISE=42' -and $hasAsync12) "js=$($j12.CompileCode)/'$($j12.Stdout)' asyncAwaitAll=$hasAsync12"

# CE_13: User-defined [<CeSeq>] pull state machine (Native scf.index_switch zero-heap + JSIR function*)
$n13 = Run-Native 'CE_13_SeqStateMachineNative.clef' 'ce13'
$m13 = Run-Mlir 'CE_13_SeqStateMachineNative.clef' 'ce13'
$j13 = Run-Jsir 'CE_13_SeqStateMachineNative.clef' 'ce13'
$hasSwitch13 = ($m13.Code -eq 0) -and ($m13.Text -match 'scf\.index_switch') -and ($m13.Text -notmatch '@malloc')
$hasGen13 = ($j13.CompileCode -eq 0) -and ($j13.Js -match 'function\*')
Assert-Test 'CE_13_SeqStateMachineNative' ($n13.CompileCode -eq 0 -and $n13.RunCode -eq 0 -and $n13.Stdout -eq 'SEQ=120' -and $hasSwitch13 -and $j13.RunCode -eq 0 -and $j13.Stdout -eq 'SEQ=120' -and $hasGen13) "nat=$($n13.CompileCode)/'$($n13.Stdout)' switch=$hasSwitch13 js=$($j13.CompileCode)/'$($j13.Stdout)' gen=$hasGen13"

# CE_14: No exceptions invariant (try...with inside CE fires CCS8300)
$c14 = Run-Check 'CE_14_NoExceptionsInvariant.clef'
Assert-Test 'CE_14_NoExceptionsInvariant' ($c14.Code -ne 0 -and $c14.Raw -match 'CCS8300') "exit=$($c14.Code) has8300=$($c14.Raw -match 'CCS8300')"

# CE_15: [<CeExtends(...)>] derived & multi-base composed builders (Native + JSIR, zero closures)
$n15 = Run-Native 'CE_15_CeExtendsDerivedBuilder.clef' 'ce15'
$j15 = Run-Jsir 'CE_15_CeExtendsDerivedBuilder.clef' 'ce15'
$m15 = Run-Mlir 'CE_15_CeExtendsDerivedBuilder.clef' 'ce15'
$noClo15 = ($m15.Code -eq 0) -and ($m15.Text -notmatch '@__clef_lam_')
Assert-Test 'CE_15_CeExtendsDerivedBuilder' ($n15.CompileCode -eq 0 -and $n15.RunCode -eq 0 -and $n15.Stdout -eq 'EXT=42;COMP=35' -and $j15.CompileCode -eq 0 -and $j15.RunCode -eq 0 -and $j15.Stdout -eq 'EXT=42;COMP=35' -and $noClo15) "nat=$($n15.CompileCode)/'$($n15.Stdout)' js=$($j15.CompileCode)/'$($j15.Stdout)' noClosure=$noClo15"

# CE_16: [<CeExtends>] explicit override vs diamond ambiguity (CCS8493)
$n16 = Run-Native 'CE_16_CeExtendsOverride.clef' 'ce16'
$c16n = Run-Check 'CE_16_Neg_DiamondAmbiguity.clef'
Assert-Test 'CE_16_CeExtendsOverrideAndDiamondAmbiguity' ($n16.CompileCode -eq 0 -and $n16.RunCode -eq 0 -and $n16.Stdout -eq 'OVR=42' -and $c16n.Code -ne 0 -and $c16n.Raw -match 'CCS8493') "nat=$($n16.CompileCode)/'$($n16.Stdout)' neg=$($c16n.Code) has8493=$($c16n.Raw -match 'CCS8493')"

# CE_17: [<CeExtension(Target)>] lexically scoped via `open` (active when opened, rejected when unopened)
$n17 = Run-Native 'CE_17_CeExtensionScopedOpen.clef' 'ce17'
$j17 = Run-Jsir 'CE_17_CeExtensionScopedOpen.clef' 'ce17'
$c17n = Run-Check 'CE_17_Neg_UnopenedExtension.clef'
Assert-Test 'CE_17_CeExtensionScopedOpen' ($n17.CompileCode -eq 0 -and $n17.RunCode -eq 0 -and $n17.Stdout -eq 'SCOPED=415' -and $j17.CompileCode -eq 0 -and $j17.RunCode -eq 0 -and $j17.Stdout -eq 'SCOPED=415' -and $c17n.Code -ne 0) "nat=$($n17.CompileCode)/'$($n17.Stdout)' js=$($j17.CompileCode)/'$($j17.Stdout)' unopenedExit=$($c17n.Code)"

# CE_18: [<CeExtension>] collision fires CCS8493 + cannot breach signature...end seal (CCS8460)
$c18a = Run-Check 'CE_18_Neg_Collision.clef'
$c18b = Run-Check 'CE_18_Neg_BreachSeal.clef'
Assert-Test 'CE_18_CeExtensionCollisionAndSeal' ($c18a.Code -ne 0 -and $c18a.Raw -match 'CCS8493' -and $c18b.Code -ne 0 -and $c18b.Raw -match 'CCS8460') "collExit=$($c18a.Code)/has8493=$($c18a.Raw -match 'CCS8493') sealExit=$($c18b.Code)/has8460=$($c18b.Raw -match 'CCS8460')"

# CE_19: Polymorphic generic builder mixing Result<int,string>, Option<string>, Result<bool,string>, Result<int array,string> in ONE CE (zero closures!)
$n19 = Run-Native 'CE_19_PolymorphicGenericBuilder.clef' 'ce19'
$j19 = Run-Jsir 'CE_19_PolymorphicGenericBuilder.clef' 'ce19'
$m19 = Run-Mlir 'CE_19_PolymorphicGenericBuilder.clef' 'ce19'
$noClo19 = ($m19.Code -eq 0) -and ($m19.Text -notmatch '@__clef_lam_')
Assert-Test 'CE_19_PolymorphicGenericBuilder' ($n19.CompileCode -eq 0 -and $n19.RunCode -eq 0 -and $n19.Stdout -eq 'POLY=42;ERR=missing' -and $j19.CompileCode -eq 0 -and $j19.RunCode -eq 0 -and $j19.Stdout -eq 'POLY=42;ERR=missing' -and $noClo19) "nat=$($n19.CompileCode)/'$($n19.Stdout)' js=$($j19.CompileCode)/'$($j19.Stdout)' noClosure=$noClo19"

# CE_20: Multi-file .fidproj lexical `open` isolation for [<CeExtension>] (File2 opened succeeds; File3 unopened MUST NOT inherit File2's `open`!)
$n20 = Run-Native 'ce20_multifile\CE20_Good.fidproj' 'ce20_good'
$c20Bad = Run-Check 'ce20_multifile\CE20_Bad.fidproj'
Assert-Test 'CE_20_MultiFileExtensionOpenIsolation' ($n20.CompileCode -eq 0 -and $n20.RunCode -eq 0 -and $n20.Stdout -eq 'MF=342' -and $c20Bad.Code -ne 0) "good=$($n20.CompileCode)/'$($n20.Stdout)' badExit=$($c20Bad.Code)"

# CE_21: Monadic CE control flow (`if/elif/else`, 1-armed `if` + `do!` + `Combine`/`Zero`, `match` with `let!`/`return`) on Native + JSIR
$n21 = Run-Native 'CE_21_ControlFlowInMonadicCE.clef' 'ce21'
$j21 = Run-Jsir 'CE_21_ControlFlowInMonadicCE.clef' 'ce21'
Assert-Test 'CE_21_ControlFlowInMonadicCE' ($n21.CompileCode -eq 0 -and $n21.RunCode -eq 0 -and $n21.Stdout -eq 'CF=15,100,-5,15,-9,15,-1,42' -and $j21.CompileCode -eq 0 -and $j21.RunCode -eq 0 -and $j21.Stdout -eq 'CF=15,100,-5,15,-9,15,-1,42') "nat=$($n21.CompileCode)/'$($n21.Stdout)' js=$($j21.CompileCode)/'$($j21.Stdout)'"

# CE_22: Tuple pattern `let! (a, b) = ...` + 0-arg & 2-arg `[<CustomOperation>]` (Native + JSIR)
$n22 = Run-Native 'CE_22_TupleLetBangAndMultiArgCustomOp.clef' 'ce22'
$j22 = Run-Jsir 'CE_22_TupleLetBangAndMultiArgCustomOp.clef' 'ce22'
Assert-Test 'CE_22_TupleLetBangAndMultiArgCustomOp' ($n22.CompileCode -eq 0 -and $n22.RunCode -eq 0 -and $n22.Stdout -eq 'TUP=42;DOM=246' -and $j22.CompileCode -eq 0 -and $j22.RunCode -eq 0 -and $j22.Stdout -eq 'TUP=42;DOM=246') "nat=$($n22.CompileCode)/'$($n22.Stdout)' js=$($j22.CompileCode)/'$($j22.Stdout)'"

# CE_23: LSP multi-file CE extension dossier admission + live interface digest stability (comment) & invalidation (CustomOperation rename)
$lspExe = Join-Path (Split-Path -Parent $ClefExe) 'clef-lsp.exe'
$lsp23Ok = $false
$lsp23Detail = "missing-lsp"
if (Test-Path $lspExe) {
    $ws23 = Join-Path $tmpDir 'ce23_ws'
    New-Item -ItemType Directory -Force -Path $ws23 | Out-Null
    Copy-Item (Join-Path $dir 'ce20_multifile\File1_Base.clef') $ws23 -Force
    Copy-Item (Join-Path $dir 'ce20_multifile\File2_Opened.clef') $ws23 -Force
    Copy-Item (Join-Path $dir 'ce20_multifile\CE20_Good.fidproj') $ws23 -Force
    $f1Path = Join-Path $ws23 'File1_Base.clef'
    $f2Path = Join-Path $ws23 'File2_Opened.clef'
    $uri1 = 'file:///' + ($f1Path -replace '\\','/')
    $uri2 = 'file:///' + ($f2Path -replace '\\','/')
    $txt1 = [System.IO.File]::ReadAllText($f1Path)
    $txt1Comment = "// harmless comment`n" + $txt1
    $txt1Renamed = $txt1 -replace 'CustomOperation\("css"\)', 'CustomOperation("css2")'
    $txt2 = [System.IO.File]::ReadAllText($f2Path)
    function Frame23([string]$json) {
        $bytes = [System.Text.Encoding]::UTF8.GetBytes($json)
        return "Content-Length: $($bytes.Length)`r`n`r`n$json"
    }
    $esc1 = ($txt1 | ConvertTo-Json)
    $esc1C = ($txt1Comment | ConvertTo-Json)
    $esc1R = ($txt1Renamed | ConvertTo-Json)
    $esc2 = ($txt2 | ConvertTo-Json)
    $rootUri = 'file:///' + ($ws23 -replace '\\','/')
    $payload23 = (@(
        ('{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":null,"rootUri":"' + $rootUri + '","capabilities":{}}}')
        '{"jsonrpc":"2.0","method":"initialized","params":{}}'
        ('{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"' + $uri1 + '","languageId":"clef","version":1,"text":' + $esc1 + '}}}')
        ('{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"' + $uri2 + '","languageId":"clef","version":1,"text":' + $esc2 + '}}}')
        ('{"jsonrpc":"2.0","id":2,"method":"clef/dossier","params":{"uri":"' + $uri2 + '"}}')
        ('{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"' + $uri1 + '","version":2},"contentChanges":[{"text":' + $esc1C + '}]}}')
        ('{"jsonrpc":"2.0","id":3,"method":"clef/dossier","params":{"uri":"' + $uri2 + '"}}')
        ('{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"' + $uri1 + '","version":3},"contentChanges":[{"text":' + $esc1R + '}]}}')
        ('{"jsonrpc":"2.0","id":4,"method":"clef/dossier","params":{"uri":"' + $uri2 + '"}}')
        '{"jsonrpc":"2.0","id":99,"method":"shutdown","params":null}'
        '{"jsonrpc":"2.0","method":"exit","params":null}'
    ) | ForEach-Object { Frame23 $_ }) -join ''
    $psi23 = New-Object System.Diagnostics.ProcessStartInfo
    $psi23.FileName = $lspExe
    $psi23.RedirectStandardInput = $true
    $psi23.RedirectStandardOutput = $true
    $psi23.RedirectStandardError = $true
    $psi23.UseShellExecute = $false
    $p23 = [System.Diagnostics.Process]::Start($psi23)
    $p23.StandardInput.Write($payload23)
    $p23.StandardInput.Close()
    $out23 = $p23.StandardOutput.ReadToEnd()
    $p23.WaitForExit(15000) | Out-Null
    $digMatches = [regex]::Matches($out23, '"callableInterfaceDigest":"([0-9a-f]+)"')
    $d0 = if ($digMatches.Count -ge 1) { $digMatches[0].Groups[1].Value } else { '' }
    $d1 = if ($digMatches.Count -ge 2) { $digMatches[1].Groups[1].Value } else { '' }
    $d2 = if ($digMatches.Count -ge 3) { $digMatches[2].Groups[1].Value } else { '' }
    $admitted0 = ($out23 -match '"id":2,"result":[^\n]*"admissionVerdict":"admitted')
    $stableComment = ($d0 -ne '' -and $d0 -eq $d1)
    $changedOnCeOp = ($d0 -ne '' -and $d2 -ne '' -and $d2 -ne $d0)
    $lsp23Ok = ($admitted0 -and $stableComment -and $changedOnCeOp)
    $lsp23Detail = "admitted=$admitted0 stable=$stableComment($d0==$d1) ceOpInvalidated=$changedOnCeOp($d0->$d2)"
}
Assert-Test 'CE_23_LspMultiFileCeExtensionDossier' $lsp23Ok $lsp23Detail

# CE_24: Severe adversarial stress (3-level CeExtends, cycle guard, 3-level nested CE, bad CeExtends/CeExtension CCS8492, record-field and! race CCS8470)
$n24 = Run-Native 'CE_24_SevereRedTeam.clef' 'ce24'
$j24 = Run-Jsir 'CE_24_SevereRedTeam.clef' 'ce24'
$c24a = Run-Check 'CE_24_Neg_BadExtends.clef'
$c24b = Run-Check 'CE_24_Neg_BadExtension.clef'
$c24c = Run-Check 'CE_24_Neg_RecFieldRace.clef'
Assert-Test 'CE_24_SevereRedTeamAndNegativeGates' ($n24.CompileCode -eq 0 -and $n24.RunCode -eq 0 -and $n24.Stdout -eq 'STRESS=42;CYC=99' -and $j24.CompileCode -eq 0 -and $j24.RunCode -eq 0 -and $j24.Stdout -eq 'STRESS=42;CYC=99' -and $c24a.Code -ne 0 -and $c24a.Raw -match 'CCS8492' -and $c24b.Code -ne 0 -and $c24b.Raw -match 'CCS8492' -and $c24c.Code -ne 0 -and $c24c.Raw -match 'CCS8470') "nat='$($n24.Stdout)' js='$($j24.Stdout)' badExt=$($c24a.Raw -match 'CCS8492')/$($c24b.Raw -match 'CCS8492') recRace=$($c24c.Raw -match 'CCS8470')"

# CE_25: Adversarial combo (polymorphic builder + tuple/wildcard let! + param-name shadowing m/v + control flow + Source + zero-closure + nested module open isolation)
$n25 = Run-Native 'CE_25_AdversarialLibraryStress.clef' 'ce25'
$j25 = Run-Jsir 'CE_25_AdversarialLibraryStress.clef' 'ce25'
$ir25 = Run-Mlir 'CE_25_AdversarialLibraryStress.clef' 'ce25'
$noClos25 = ($ir25.Code -eq 0) -and ($ir25.Text -notmatch '__lambda_')
$c25n = Run-Check 'CE_25_Neg_NestedOpenLeak.clef'
Assert-Test 'CE_25_AdversarialLibraryComboAndNestedOpen' ($n25.CompileCode -eq 0 -and $n25.RunCode -eq 0 -and $n25.Stdout -eq 'ADV=21,31,none' -and $j25.CompileCode -eq 0 -and $j25.RunCode -eq 0 -and $j25.Stdout -eq 'ADV=21,31,none' -and $noClos25 -and $c25n.Code -ne 0 -and $c25n.Raw -match 'CCS0039') "nat=$($n25.CompileCode)/'$($n25.Stdout)' js=$($j25.CompileCode)/'$($j25.Stdout)' noClosure=$noClos25 nestedLeakBlocked=$($c25n.Code -ne 0 -and $c25n.Raw -match 'CCS0039')"

# CE_26: FlatYield Init-once + 0-arg Init () + nested CE return type inference + 16-step flat typestate CE (Native + JSIR)
$n26 = Run-Native 'CE_26_RanvierCeFixes.clef' 'ce26'
$j26 = Run-Jsir 'CE_26_RanvierCeFixes.clef' 'ce26'
Assert-Test 'CE_26_FlatYieldInitOnceNestedCeAnd16StepTypestate' ($n26.CompileCode -eq 0 -and $n26.RunCode -eq 0 -and $n26.Stdout -eq '16:ok;init=1;s16=16' -and $j26.CompileCode -eq 0 -and $j26.RunCode -eq 0 -and $j26.Stdout -eq '16:ok;init=1;s16=16') "nat=$($n26.CompileCode)/'$($n26.Stdout)' js=$($j26.CompileCode)/'$($j26.Stdout)'"

# CE_27: Closures in records/arrays, generic Input<'T>, Mod.fn in record, capturing lambda in returned record, shared `Spec` field-name fix (Native + JSIR)
$n27 = Run-Native 'CE_27_ClosuresInRecordsAndSharedField.clef' 'ce27'
$j27 = Run-Jsir 'CE_27_ClosuresInRecordsAndSharedField.clef' 'ce27'
Assert-Test 'CE_27_ClosuresInRecordsAndSharedField' ($n27.CompileCode -eq 0 -and $n27.RunCode -eq 0 -and $n27.Stdout -eq 'hello:T;105,25,15,111;svc:8080;init' -and $j27.CompileCode -eq 0 -and $j27.RunCode -eq 0 -and $j27.Stdout -eq 'hello:T;105,25,15,111;svc:8080;init') "nat=$($n27.CompileCode)/'$($n27.Stdout)' js=$($j27.CompileCode)/'$($j27.Stdout)'"

# CE_28: Mixed let!/and! + CustomOperation (step-producing & continuation-wrapping) + yield in parameterized monadic CE + FlatYield let! CCS8491 negative
$n28 = Run-Native 'CE_28_MixedMonadicCustomOpAndYield.clef' 'ce28'
$j28 = Run-Jsir 'CE_28_MixedMonadicCustomOpAndYield.clef' 'ce28'
$c28n = Run-Check 'CE_28_Neg_FlatYieldLetBang.clef'
Assert-Test 'CE_28_MixedMonadicCustomOpAndYield' ($n28.CompileCode -eq 0 -and $n28.RunCode -eq 0 -and $n28.Stdout -eq 'cmd:check|desc:verify|[ci]y:prep|a&b=43' -and $j28.CompileCode -eq 0 -and $j28.RunCode -eq 0 -and $j28.Stdout -eq 'cmd:check|desc:verify|[ci]y:prep|a&b=43' -and $c28n.Code -ne 0 -and $c28n.Raw -match 'CCS8491') "nat=$($n28.CompileCode)/'$($n28.Stdout)' js=$($j28.CompileCode)/'$($j28.Stdout)' flatLetBang=$($c28n.Code)/$($c28n.Raw -match 'CCS8491')"

# CE_29: Opt-in [<CeImplicitYield>] (FlatYield + CeExtends inheritance + Monadic) + CCS8493 tie negative + [<MustUse>] CCS8900 preserved
$n29 = Run-Native 'CE_29_CeImplicitYield.clef' 'ce29'
$j29 = Run-Jsir 'CE_29_CeImplicitYield.clef' 'ce29'
$c29a = Run-Check 'CE_29_Neg_ImplicitYieldTie.clef'
$c29b = Run-Check 'CE_29_Neg_MustUsePreserved.clef'
Assert-Test 'CE_29_CeImplicitYieldAndSafetyGates' ($n29.CompileCode -eq 0 -and $n29.RunCode -eq 0 -and $n29.Stdout -eq 'S(hi)T(world)N(7)<br>I(42);42' -and $j29.CompileCode -eq 0 -and $j29.RunCode -eq 0 -and $j29.Stdout -eq 'S(hi)T(world)N(7)<br>I(42);42' -and $c29a.Code -ne 0 -and $c29a.Raw -match 'CCS8493' -and $c29b.Raw -match 'CCS8900') "nat=$($n29.CompileCode)/'$($n29.Stdout)' js=$($j29.CompileCode)/'$($j29.Stdout)' tie8493=$($c29a.Raw -match 'CCS8493') mustUse8900=$($c29b.Raw -match 'CCS8900')"

# CE_30: End-to-end Ranvier.Build command combining generic Input<'T> closures + mixed let!/and!/custom ops + [<CeImplicitYield>] + [<InterpolatedHandler>]
$n30 = Run-Native 'CE_30_RanvierBuildEndToEnd.clef' 'ce30'
$j30 = Run-Jsir 'CE_30_RanvierBuildEndToEnd.clef' 'ce30'
$exp30 = 'check:Build and verify=>L[dotnet build ]S(my app; rm -rf /)L[ ]A(-c)A(Release);L[dotnet test ]S(my app; rm -rf /)'
Assert-Test 'CE_30_RanvierBuildEndToEnd' ($n30.CompileCode -eq 0 -and $n30.RunCode -eq 0 -and $n30.Stdout -eq $exp30 -and $j30.CompileCode -eq 0 -and $j30.RunCode -eq 0 -and $j30.Stdout -eq $exp30) "nat=$($n30.CompileCode)/'$($n30.Stdout)' js=$($j30.CompileCode)/'$($j30.Stdout)'"

Remove-Item -Recurse -Force $tmpDir -ErrorAction SilentlyContinue
Write-Host "SUMMARY: PASSED=$pass FAILED=$fail"
if ($fail -gt 0) { exit 1 } else { exit 0 }
