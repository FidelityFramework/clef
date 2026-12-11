param(
    [string]$ClefExe = 'C:\wk\ClefWorkspace-rfc0008\Composer\.artifacts\clef.exe'
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$ClefExe = (Get-Item -LiteralPath $ClefExe).FullName
$tempParent = (Get-Item ([IO.Path]::GetTempPath())).FullName.TrimEnd('\', '/')
$work = New-Item -ItemType Directory -Path (Join-Path $tempParent ("clef_rfc0008_rt_" + [guid]::NewGuid().ToString('N')))
$passCnt = 0
$failCnt = 0

function Record([string]$name, [bool]$ok, [string]$detail) {
    if ($ok) {
        $script:passCnt++
        Write-Host "[PASS] $name  $detail"
    } else {
        $script:failCnt++
        Write-Host "[FAIL] $name  $detail"
    }
}

function RunCheck([string]$name, [string]$src) {
    $f = Join-Path $work "$name.clef"
    [IO.File]::WriteAllText($f, $src)
    $out = & $ClefExe compile $f --check-only --analysis --no-cache --diag-format json
    $rc = $LASTEXITCODE
    $j = ($out -join [Environment]::NewLine) | ConvertFrom-Json
    return @{ Rc = $rc; Json = $j; File = $f }
}

function RunNative([string]$name, [string]$src) {
    $f = Join-Path $work "$name.clef"
    $exe = Join-Path $work "$name.exe"
    [IO.File]::WriteAllText($f, $src)
    $out = & $ClefExe compile $f -o $exe --no-cache 2>&1
    $crc = $LASTEXITCODE
    if ($crc -ne 0) {
        return @{ CompileRc = $crc; RunRc = -1; Output = ($out -join ' ') }
    }
    $rout = & $exe 2>&1
    return @{ CompileRc = 0; RunRc = $LASTEXITCODE; Output = ($rout -join ' ') }
}

function RunJsir([string]$name, [string]$src) {
    $f = Join-Path $work "$name.clef"
    $js = Join-Path $work "$name.mjs"
    [IO.File]::WriteAllText($f, $src)
    $out = & $ClefExe compile $f --target jsir -o $js --no-cache 2>&1
    $crc = $LASTEXITCODE
    if ($crc -ne 0) {
        return @{ CompileRc = $crc; RunRc = -1; Output = ($out -join ' ') }
    }
    $rout = & node $js 2>&1
    return @{ CompileRc = 0; RunRc = $LASTEXITCODE; Output = ($rout -join ' ') }
}

function HasErrorCode($j, [string]$code) {
    $errs = @($j.diagnostics | Where-Object { $_.severity -eq 'error' })
    return (!$j.ok -and $errs.Count -gt 0 -and @($errs | Where-Object { $_.code -ceq $code }).Count -gt 0)
}

function Codes($j) {
    if ($j.diagnostics.Count -eq 0) { return 'clean' }
    return (($j.diagnostics.code | Sort-Object -Unique) -join ',')
}

try {
    # =========================================================================
    # Review Focus #1: Contextual identifiers never become hard keywords
    # =========================================================================
    $rt01 = @'
module RT01_ContextualIdents

let literal CONST_A = 10

type CtxRec : struct = {
    literal: int
    gradeZero: int
    flags: int
    noCopy: int
    structOfArrays: int
    offset: int
    defaultValue: int
    volatile: int
}

let compute (literal: int) (offset: int) (volatile: int) : int =
    let gradeZero = literal + 1
    let flags = offset + 2
    let noCopy = volatile + 3
    let defaultValue = gradeZero + flags + noCopy
    let r : CtxRec = {
        literal = literal
        gradeZero = gradeZero
        flags = flags
        noCopy = noCopy
        structOfArrays = CONST_A
        offset = offset
        defaultValue = defaultValue
        volatile = volatile
    }
    r.literal + r.gradeZero + r.flags + r.noCopy + r.structOfArrays + r.offset + r.defaultValue + r.volatile

[<EntryPoint>]
let main (_: string array) : int =
    let v = compute 1 2 3
    // 1 + 2 + 4 + 6 + 10 + 2 + 12 + 3 = 40
    if v = 40 then 0 else v
'@
    $r1n = RunNative 'RT01_ContextualIdents' $rt01
    $r1j = RunJsir 'RT01_ContextualIdents_js' $rt01
    Record 'RT01_ContextualIdents (CPU+JSIR)' ($r1n.CompileRc -eq 0 -and $r1n.RunRc -eq 0 -and $r1j.CompileRc -eq 0 -and $r1j.RunRc -eq 0) "cpu=($($r1n.CompileRc),$($r1n.RunRc)) js=($($r1j.CompileRc),$($r1j.RunRc))"

    # =========================================================================
    # Review Focus #2: Offside & multi-line traits, generic+when+traits, gradeZero module enforcement, unknown trait arg
    # =========================================================================
    $rt02 = @'
module RT02_MultiLineTraits : requireQualifiedAccess

type Box<'T when 'T : equality> : struct = {
    Value: 'T
}

type PackedHdr : struct(layout = Sequential, pack = 1), noCopy = {
    Tag: int
    Len: int
}

signature PairSig =
    type Handle : noEquality
    val make : int -> int
end

module PairImpl : PairSig, gradeZero =
    type Handle = int
    let make (x: int) : int = x + 1

[<EntryPoint>]
let main (_: string array) : int =
    let b : Box<int> = { Value = PairImpl.make 41 }
    if b.Value = 42 then 0 else b.Value
'@
    $r2n = RunNative 'RT02_MultiLineTraits' $rt02
    Record 'RT02_MultiLineTraits_GenericWhenSig' ($r2n.CompileRc -eq 0 -and $r2n.RunRc -eq 0) "cpu=($($r2n.CompileRc),$($r2n.RunRc)) $($r2n.Output)"

    $rt03 = @'
module RT03_Neg_GradeZeroModuleForeign

[<JsExtern("Math", "random")>]
val jsRand () : float

module PureMod : gradeZero =
    let leak () : float = jsRand ()
'@
    $r3 = RunCheck 'RT03_Neg_GradeZeroModuleForeign' $rt03
    Record 'RT03_Neg_GradeZeroModuleForeign (CCS8090)' (HasErrorCode $r3.Json 'CCS8090') (Codes $r3.Json)

    $rt04 = @'
module RT04_Neg_UnknownTraitArg

type Bad : struct(bogusArg = 1) = {
    X: int
}
'@
    $r4 = RunCheck 'RT04_Neg_UnknownTraitArg' $rt04
    $ok4 = (HasErrorCode $r4.Json 'CCS0041') -or (HasErrorCode $r4.Json 'CCS8531') -or (HasErrorCode $r4.Json 'CCS8535')
    Record 'RT04_Neg_UnknownTraitArg (CCS0041/CCS8531/CCS8535)' $ok4 (Codes $r4.Json)

    # =========================================================================
    # Review Focus #3: inline arrow nesting & negative non-fn param
    # =========================================================================
    $rt05 = @'
module RT05_InlineArrowNesting

let inline applyChain (f: inline int -> int -> int) (g: inline int -> int) (x: int) : int =
    f (g x) (g (x + 1))

let inline applyHigher (h: inline (int -> int) -> int) : int =
    h (fun k -> k * 3)

[<EntryPoint>]
let main (_: string array) : int =
    let a = applyChain (fun u v -> u + v) (fun n -> n * 2) 5
    // g 5 = 10, g 6 = 12, a = 22
    let b = applyHigher (fun f -> f 7)
    // b = 21
    if a + b = 43 then 0 else (a + b)
'@
    $r5n = RunNative 'RT05_InlineArrowNesting' $rt05
    $r5j = RunJsir 'RT05_InlineArrowNesting_js' $rt05
    Record 'RT05_InlineArrowNesting (CPU+JSIR)' ($r5n.CompileRc -eq 0 -and $r5n.RunRc -eq 0 -and $r5j.CompileRc -eq 0 -and $r5j.RunRc -eq 0) "cpu=($($r5n.CompileRc),$($r5n.RunRc)) js=($($r5j.CompileRc),$($r5j.RunRc))"

    $rt06 = @'
module RT06_Neg_InlineNonFnParam

let inline bad (x: inline int) : int = x + 1
'@
    $r6 = RunCheck 'RT06_Neg_InlineNonFnParam' $rt06
    Record 'RT06_Neg_InlineNonFnParam (CCS0001)' (HasErrorCode $r6.Json 'CCS0001') (Codes $r6.Json)

    # =========================================================================
    # Review Focus #4: /// @tag: fences, block docs, blank lines, bare+colon forms
    # =========================================================================
    $rt07 = @'
module RT07_DocTagsEdgeCases

/// Example showing a fenced block:
/// ```clef
/// /// @deprecated: Fake inside fence
/// /// @experimental: Fake inside fence
/// ```
let safeFenced (x: int) : int = x + 1

///{
/// @deprecated: Use safeFenced instead
/// @group: Legacy
/// @unlisted: hidden internal helper
/// @advanced: low-level API
}///
let blockDeprecated (x: int) : int = x + 2

/// @experimental: Detached by blank line

let detachedClean (x: int) : int = x + 3

/// @deprecated: Detached by plain comment
// ordinary comment breaks doc attachment
let plainCommentClean (x: int) : int = x + 4

/// @unlisted
/// @advanced
let bareFlags (x: int) : int = x + 5

let mainUse () : int =
    let a = safeFenced 1
    let b = blockDeprecated 2
    let c = detachedClean 3
    let d = plainCommentClean 4
    let e = bareFlags 5
    a + b + c + d + e
'@
    $r7 = RunCheck 'RT07_DocTagsEdgeCases' $rt07
    $warns7 = @($r7.Json.diagnostics | Where-Object { $_.severity -eq 'warning' })
    $ok7 = $r7.Json.ok -and $warns7.Count -eq 1 -and $warns7[0].code -ceq 'CCS8902'
    Record 'RT07_DocTagsEdgeCases (only blockDeprecated warns CCS8902)' $ok7 "ok=$($r7.Json.ok) warns=$($warns7.Count) codes=$(Codes $r7.Json)"

    # =========================================================================
    # Review Focus #5: AccessLattice & passing refs native execution + negative widening
    # =========================================================================
    $rt08 = @'
module RT08_PassingRefForwardingAndArrayStore

let writeInner (dst: outref<int>) (v: int) : unit =
    dst <- v

let forwardOut (dst: outref<int>) (v: int) : unit =
    writeInner dst (v * 2)

let readIn (src: inref<int>) : int = src

let roundTrip (r: byref<int>) (delta: int) : unit =
    let cur = readIn r
    forwardOut r (cur + delta)

let fillArrOut (buf: outref<int array>) (v: int) : unit =
    require (buf.Length >= 2)
    buf.[0] <- v
    buf.[1] <- v + 10

let sumViewRo (v: ReadOnlyView<int>) : int =
    require (v.Length >= 2)
    v.[0] + v.[1]

let fillViewWo (w: WriteOnlyView<int>) (v: int) : unit =
    require (w.Length >= 2)
    w.[0] <- v
    w.[1] <- v + 1

[<EntryPoint>]
let main (_: string array) : int =
    let mutable x = 5
    roundTrip &x 6
    // x = (5 + 6) * 2 = 22
    let a : int array = Array.zeroCreate 2
    fillArrOut a 3
    // a = [3, 13]
    let b : int array = Array.zeroCreate 2
    let vb : View<int> = View.ofArray b
    fillViewWo vb 4
    // b = [4, 5]
    let va : View<int> = View.ofArray a
    let ra : ReadOnlyView<int> = View.asReadOnly va
    let s1 = sumViewRo ra
    let s2 = sumViewRo vb
    // 22 + 16 + 9 = 47
    let tot = x + s1 + s2
    if tot = 47 then 0 else tot
'@
    $r8n = RunNative 'RT08_PassingRefForwardingAndArrayStore' $rt08
    Record 'RT08_PassingRefForwardingAndArrayStore (Native)' ($r8n.CompileRc -eq 0 -and $r8n.RunRc -eq 0) "cpu=($($r8n.CompileRc),$($r8n.RunRc)) $($r8n.Output)"

    $rt09 = @'
module RT09_Neg_InrefArrayStore

let bad (buf: inref<int array>) : unit =
    require (buf.Length >= 1)
    buf.[0] <- 99
'@
    $r9 = RunCheck 'RT09_Neg_InrefArrayStore' $rt09
    Record 'RT09_Neg_InrefArrayStore (CCS8020)' (HasErrorCode $r9.Json 'CCS8020') (Codes $r9.Json)

    $rt10 = @'
module RT10_Neg_OutrefToInref

let rd (x: inref<int>) : int = x
let bad (dst: outref<int>) : int = rd dst
'@
    $r10 = RunCheck 'RT10_Neg_OutrefToInref' $rt10
    Record 'RT10_Neg_OutrefToInref (CCS8022/CCS8021)' ((HasErrorCode $r10.Json 'CCS8022') -or (HasErrorCode $r10.Json 'CCS8021')) (Codes $r10.Json)

    $rt11 = @'
module RT11_Neg_RoViewToWoView

let fill (w: WriteOnlyView<int>) : unit =
    require (w.Length >= 1)
    w.[0] <- 1

let bad (r: ReadOnlyView<int>) : unit =
    require (r.Length >= 1)
    fill r
'@
    $r11 = RunCheck 'RT11_Neg_RoViewToWoView' $rt11
    Record 'RT11_Neg_RoViewToWoView (CCS8022)' (HasErrorCode $r11.Json 'CCS8022') (Codes $r11.Json)

    $rt12 = @'
module RT12_Neg_WoViewToRoView

let peek (r: ReadOnlyView<int>) : int =
    require (r.Length >= 1)
    r.[0]

let bad (w: WriteOnlyView<int>) : int =
    require (w.Length >= 1)
    peek w
'@
    $r12 = RunCheck 'RT12_Neg_WoViewToRoView' $rt12
    Record 'RT12_Neg_WoViewToRoView (CCS8022)' (HasErrorCode $r12.Json 'CCS8022') (Codes $r12.Json)

    $rt13 = @'
module RT13_VolatileAndFieldOffset

type MmioRegs : struct(layout = Explicit) = {
    mutable volatile Status: int with offset(0)
    Control: int with offset(8), defaultValue
}

let readStatus (r: MmioRegs) : int = r.Status + r.Control
'@
    $r13 = RunCheck 'RT13_VolatileAndFieldOffset' $rt13
    Record 'RT13_VolatileAndFieldOffset' ($r13.Json.ok -and $r13.Json.diagnostics.Count -eq 0) (Codes $r13.Json)

    $rt14 = @'
module RT14_Neg_MutateVolatileNonMutField

type Regs : struct = {
    volatile Status: int
}

let bad (r: Regs) : unit =
    r.Status <- 1
'@
    $r14 = RunCheck 'RT14_Neg_MutateVolatileNonMutField' $rt14
    Record 'RT14_Neg_MutateVolatileNonMutField (CCS8020/CCS0001)' (!$r14.Json.ok) (Codes $r14.Json)

    $rt15 = @'
module RT15_Neg_RoJsRefForeignSubsumption

[<JsExtern("Node", "textContent")>]
val getText (self: ReadOnlyJsRef<int>) : string

let bad (raw: JsValue) : string = getText raw
'@
    $r15 = RunCheck 'RT15_Neg_RoJsRefForeignSubsumption' $rt15
    Record 'RT15_Neg_RoJsRefForeignSubsumption (CCS8092)' (HasErrorCode $r15.Json 'CCS8092') (Codes $r15.Json)

    $rt16 = @'
module RT16_BlockDocBareTag

///{
@experimental: Preview API
}///
let previewFn (x: int) : int = x + 1

let caller () : int = previewFn 1
'@
    $r16 = RunCheck 'RT16_BlockDocBareTag' $rt16
    $warns16 = @($r16.Json.diagnostics | Where-Object { $_.severity -eq 'warning' })
    Record 'RT16_BlockDocBareTag (CCS8901)' ($r16.Json.ok -and $warns16.Count -eq 1 -and $warns16[0].code -ceq 'CCS8901') (Codes $r16.Json)

    Write-Host "RFC0008 Red-Team Summary: $passCnt passed, $failCnt failed"
    if ($failCnt -gt 0) { exit 1 }
    exit 0
} finally {
    Remove-Item -LiteralPath $work.FullName -Recurse -Force -ErrorAction SilentlyContinue
}
