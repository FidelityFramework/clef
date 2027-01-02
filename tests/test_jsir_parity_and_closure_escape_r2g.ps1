param(
    [string]$ClefExe = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef.exe')
)

$ErrorActionPreference = 'Stop'
$tmpDir = Join-Path $env:TEMP ("clef_r2g_jsir_esc_" + [Guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $tmpDir -Force | Out-Null

$passed = 0
$failed = 0

function Assert-Case([string]$Name, [bool]$Cond, [string]$Detail = '') {
    if ($Cond) {
        Write-Host "[PASS] $Name"
        $script:passed++
    } else {
        Write-Host "[FAIL] $Name : $Detail"
        $script:failed++
    }
}

try {
    # =========================================================================
    # Case 1: Interprocedural Closure Escape (Direct + Transitive + Top-Level Fn Ref)
    #         AND Non-Escaping HOF Stack Allocation Preservation
    # =========================================================================
    $escSrc = @'
module InterprocEscapeTest

type SlotTable = {
    Fns: (int -> int) array
}

let tableCreate () : SlotTable =
    { Fns = Array.create 8 (fun x -> x) }

let registerFn (t: SlotTable) (idx: int) (f: int -> int) : unit =
    if idx >= 0 && idx < t.Fns.Length then
        t.Fns.[idx] <- f

let registerViaWrapper (t: SlotTable) (idx: int) (f: int -> int) : unit =
    registerFn t idx f

let registerRet (t: SlotTable) (idx: int) (f: int -> int) : int =
    registerFn t idx f
    idx

let topDouble (v: int) : int = v * 2
let topHigh (v: int) : int = if v >= 5 then 1 else 0

let setupWithLambdas () : SlotTable =
    let t = tableCreate ()
    let scale = 3
    registerFn t 0 (fun v -> v * 2)
    registerFn t 1 (fun v -> if v >= 5 then 1 else 0)
    registerViaWrapper t 2 (fun v -> v * scale + 1)
    registerFn t 3 topDouble
    registerViaWrapper t 4 topHigh
    let slot5 = registerRet t 5 (fun v -> v * scale + 2)
    let _ = slot5
    t

let clobberStack (n: int) : int =
    let a : int array = Array.zeroCreate 16
    let mutable s = 0
    let mutable i = 0
    while i < 16 do
        a.[i] <- n + i * 7
        s <- s + a.[i]
        i <- i + 1
    s

let applyTwice (f: int -> int) (x: int) : int =
    f (f x)

let runNonEscaping (x: int) : int =
    applyTwice (fun v -> v + 3) x

[<EntryPoint>]
let main (_argv: string array) : int =
    let t = setupWithLambdas ()
    let _ = clobberStack 99
    let f0 = t.Fns.[0]
    let f1 = t.Fns.[1]
    let f2 = t.Fns.[2]
    let f3 = t.Fns.[3]
    let f4 = t.Fns.[4]
    let f5 = t.Fns.[5]
    let r0 = f0 7
    let r1 = f1 7
    let r2 = f2 7
    let r3 = f3 7
    let r4 = f4 7
    let r5 = runNonEscaping 10
    let r6 = f5 7
    Console.writeln (String.concat2 "RESULTS:" (String.concat2 (Format.int r0) (String.concat2 "," (String.concat2 (Format.int r1) (String.concat2 "," (String.concat2 (Format.int r2) (String.concat2 "," (String.concat2 (Format.int r3) (String.concat2 "," (String.concat2 (Format.int r4) (String.concat2 "," (String.concat2 (Format.int r5) (String.concat2 "," (Format.int r6))))))))))))))
    if r0 = 14 && r1 = 1 && r2 = 22 && r3 = 14 && r4 = 1 && r5 = 16 && r6 = 23 then 0 else 1
'@
    $escFile = Join-Path $tmpDir 'interproc_escape.clef'
    $escExe  = Join-Path $tmpDir 'interproc_escape.exe'
    $escMlir = Join-Path $tmpDir 'interproc_escape.mlir'
    [System.IO.File]::WriteAllText($escFile, $escSrc)

    & $ClefExe compile $escFile -o $escExe 2>&1 | Out-Null
    $bldOk = ($LASTEXITCODE -eq 0 -and (Test-Path $escExe))
    Assert-Case "esc_compile_native" $bldOk "exit=$LASTEXITCODE"
    if ($bldOk) {
        $out = (& $escExe 2>&1) -join "`n"
        $rc = $LASTEXITCODE
        Assert-Case "esc_runtime_exact_values" ($rc -eq 0 -and $out -match 'RESULTS:14,1,22,14,1,16,23') "rc=$rc out=$out"
    }

    # Verify non-escaping HOF `runNonEscaping` still stack-allocates (`memref.alloca`)
    & $ClefExe compile $escFile --emit-ir -o $escMlir 2>&1 | Out-Null
    $mlirText = if (Test-Path $escMlir) { [System.IO.File]::ReadAllText($escMlir) } else { '' }
    $nonEscFn = ($mlirText -split 'func\.func @clef_runNonEscaping')[1]
    $nonEscBody = if ($nonEscFn) { ($nonEscFn -split 'func\.func ')[0] } else { '' }
    Assert-Case "non_escaping_hof_stays_stack_alloca" ($nonEscBody -match 'memref\.alloca') "expected memref.alloca in runNonEscaping"

    # =========================================================================
    # Case 2: JSIR Parity — Zero-Polyfill Node.js Execution for int(float),
    #         Simd.findEq4, and Math intrinsics (sqrt/sin/cos/exp/log/abs/min/max/clamp/floor/ceiling/round/truncate)
    # =========================================================================
    $jsirSrc = @'
module JsirParityTest

#if FIDELITY
[<EntryPoint>]
#endif
let main (_argv: string array) : int =
    let iPos = int 96.501
    let iNeg = int (-3.9)
    let iChr = int 'A'
    let arr : int array = Array.zeroCreate 5
    arr.[0] <- 10; arr.[1] <- 20; arr.[2] <- 30; arr.[3] <- 42; arr.[4] <- 50
    let fHit = Simd.findEq4 arr 0 5 42
    let fMiss = Simd.findEq4 arr 0 3 42
    let fOff = Simd.findEq4 arr 2 3 42
    let mSqrt = int (sqrt 16.0)
    let mSin = int (sin 0.0)
    let mCos = int (cos 0.0)
    let mExp = int (exp 0.0)
    let mLog = int (log 1.0)
    let mAbs = abs (-7)
    let mMin = min 3 9
    let mMax = max 3 9
    let mClamp = clamp 0 10 42
    let mFlr = int (floor 3.9)
    let mCeil = int (ceiling 3.1)
    let mRnd = int (round 3.6)
    let mTr = int (truncate (-3.9))
    let s1 = String.concat2 (Format.int iPos) (String.concat2 "," (String.concat2 (Format.int iNeg) (String.concat2 "," (Format.int iChr))))
    let s2 = String.concat2 (Format.int fHit) (String.concat2 "," (String.concat2 (Format.int fMiss) (String.concat2 "," (Format.int fOff))))
    let s3 = String.concat2 (Format.int mSqrt) (String.concat2 "," (String.concat2 (Format.int mSin) (String.concat2 "," (String.concat2 (Format.int mCos) (String.concat2 "," (String.concat2 (Format.int mExp) (String.concat2 "," (Format.int mLog))))))))
    let s4 = String.concat2 (Format.int mAbs) (String.concat2 "," (String.concat2 (Format.int mMin) (String.concat2 "," (String.concat2 (Format.int mMax) (String.concat2 "," (String.concat2 (Format.int mClamp) (String.concat2 "," (String.concat2 (Format.int mFlr) (String.concat2 "," (String.concat2 (Format.int mCeil) (String.concat2 "," (String.concat2 (Format.int mRnd) (String.concat2 "," (Format.int mTr))))))))))))))
    Console.writeln (String.concat2 "JSIR:" (String.concat2 s1 (String.concat2 "|" (String.concat2 s2 (String.concat2 "|" (String.concat2 s3 (String.concat2 "|" s4)))))))
    0
'@
    $jsirFile = Join-Path $tmpDir 'jsir_parity.clef'
    $jsirMjs  = Join-Path $tmpDir 'jsir_parity.mjs'
    $jsirExe  = Join-Path $tmpDir 'jsir_parity.exe'
    [System.IO.File]::WriteAllText($jsirFile, $jsirSrc)

    # Run native oracle first
    & $ClefExe compile $jsirFile -o $jsirExe 2>&1 | Out-Null
    $natOut = (& $jsirExe 2>&1) -join "`n"

    # Run JSIR in bare Node.js (ZERO polyfills!)
    & $ClefExe compile $jsirFile --target jsir -o $jsirMjs 2>&1 | Out-Null
    $jsirOk = ($LASTEXITCODE -eq 0 -and (Test-Path $jsirMjs) -and (Get-Item $jsirMjs).Length -gt 0)
    Assert-Case "jsir_compile_emits_mjs" $jsirOk "exit=$LASTEXITCODE"
    if ($jsirOk) {
        $hostMain = 'import {pathToFileURL} from "node:url"; const m = await import(pathToFileURL(process.argv[1])); process.exitCode = m.main([]);'
        $nodeOut = (node --input-type=module -e $hostMain $jsirMjs 2>&1) -join "`n"
        $nodeRc = $LASTEXITCODE
        $expectedLine = 'JSIR:96,-3,65|3,-1,1|4,0,1,1,0|7,3,9,10,3,4,4,-3'
        Assert-Case "jsir_zero_polyfill_node_exact" ($nodeRc -eq 0 -and $nodeOut.Trim() -eq $expectedLine) "rc=$nodeRc out=$nodeOut"
        Assert-Case "jsir_matches_native_oracle" ($natOut.Trim() -eq $nodeOut.Trim()) "native=$natOut jsir=$nodeOut"
    }

    Write-Host "SUMMARY: PASSED=$passed FAILED=$failed"
    if ($failed -gt 0) { exit 1 } else { exit 0 }
} finally {
    Remove-Item -Recurse -Force $tmpDir -ErrorAction SilentlyContinue
}
