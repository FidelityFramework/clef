param(
    [string]$ClefExe = "$env:LOCALAPPDATA\Clef\bin\clef.exe"
)
$ErrorActionPreference = 'Stop'
if (-not (Test-Path $ClefExe)) { throw "ClefExe not found: $ClefExe" }

$tmpRoot = Join-Path ([System.IO.Path]::GetTempPath()) ("clef_rfc0006_p3_" + [Guid]::NewGuid().ToString("N").Substring(0, 8))
New-Item -ItemType Directory -Path $tmpRoot -Force | Out-Null

$passed = 0
$failed = 0

function Run-Cmd([string]$ArgsStr) {
    $psi = New-Object System.Diagnostics.ProcessStartInfo
    $psi.FileName = $ClefExe
    $psi.Arguments = $ArgsStr
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    $psi.UseShellExecute = $false
    $p = [System.Diagnostics.Process]::Start($psi)
    $out = $p.StandardOutput.ReadToEnd() + "`n" + $p.StandardError.ReadToEnd()
    $p.WaitForExit()
    return @{ Code = $p.ExitCode; Output = $out }
}

function Run-Check([string]$Name, [string]$Code) {
    $file = Join-Path $tmpRoot ($Name + ".clef")
    [System.IO.File]::WriteAllText($file, $Code, (New-Object System.Text.UTF8Encoding($false)))
    return Run-Cmd "compile `"$file`" --check-only --analysis --no-cache"
}

function Expect-Pass([string]$Name, [string]$Code) {
    $r = Run-Check $Name $Code
    if ($r.Code -eq 0 -and $r.Output -match 'check: OK') {
        Write-Host "  [PASS] $Name" -ForegroundColor Green
        $script:passed++
    } else {
        Write-Host "  [FAIL] $Name (rc=$($r.Code))" -ForegroundColor Red
        $snip = ($r.Output -replace "`r?`n", " ")
        if ($snip.Length -gt 240) { $snip = $snip.Substring(0, 240) + "..." }
        Write-Host "         $snip"
        $script:failed++
    }
}

function Expect-Fail([string]$Name, [string]$Code, [string]$ExpectedDiag) {
    $r = Run-Check $Name $Code
    $noSyntax = ($r.Output -notmatch 'CCS0010')
    $hasDiag = ($r.Output -match $ExpectedDiag)
    if ($r.Code -ne 0 -and $noSyntax -and $hasDiag) {
        Write-Host "  [PASS] $Name ($ExpectedDiag)" -ForegroundColor Green
        $script:passed++
    } else {
        Write-Host "  [FAIL] $Name (rc=$($r.Code), expected=$ExpectedDiag, noSyntax=$noSyntax)" -ForegroundColor Red
        $snip = ($r.Output -replace "`r?`n", " ")
        if ($snip.Length -gt 240) { $snip = $snip.Substring(0, 240) + "..." }
        Write-Host "         $snip"
        $script:failed++
    }
}

function Expect-PassAndRun([string]$Name, [string]$Code, [string]$ExpectedStdout) {
    $file = Join-Path $tmpRoot ($Name + ".clef")
    $exe = Join-Path $tmpRoot ($Name + ".exe")
    $js = Join-Path $tmpRoot ($Name + ".mjs")
    [System.IO.File]::WriteAllText($file, $Code, (New-Object System.Text.UTF8Encoding($false)))

    $rc = Run-Cmd "compile `"$file`" --check-only --analysis --no-cache"
    if ($rc.Code -ne 0 -or $rc.Output -notmatch 'check: OK') {
        Write-Host "  [FAIL] $Name (check-only failed rc=$($rc.Code))" -ForegroundColor Red
        $snip = ($rc.Output -replace "`r?`n", " ")
        if ($snip.Length -gt 240) { $snip = $snip.Substring(0, 240) + "..." }
        Write-Host "         $snip"
        $script:failed++
        return
    }
    $rb = Run-Cmd "compile `"$file`" -o `"$exe`" --no-cache"
    if ($rb.Code -ne 0 -or -not (Test-Path $exe)) {
        Write-Host "  [FAIL] $Name (native compile failed rc=$($rb.Code))" -ForegroundColor Red
        $script:failed++
        return
    }
    $runOut = (& $exe | Out-String).Trim()
    if ($runOut -ne $ExpectedStdout) {
        Write-Host "  [FAIL] $Name (native stdout='$runOut', expected='$ExpectedStdout')" -ForegroundColor Red
        $script:failed++
        return
    }
    $rj = Run-Cmd "compile `"$file`" --target jsir -o `"$js`" --no-cache"
    if ($rj.Code -ne 0 -or -not (Test-Path $js)) {
        Write-Host "  [FAIL] $Name (JSIR compile failed rc=$($rj.Code))" -ForegroundColor Red
        $script:failed++
        return
    }
    $jsOut = (& node $js | Out-String).Trim()
    if ($jsOut -ne $ExpectedStdout) {
        Write-Host "  [FAIL] $Name (JSIR stdout='$jsOut', expected='$ExpectedStdout')" -ForegroundColor Red
        $script:failed++
        return
    }
    Write-Host "  [PASS] $Name (Check + Native + JSIR = '$runOut')" -ForegroundColor Green
    $script:passed++
}

Write-Host "=== RFC 0006 Phase 3 Type-Attached Invariant R2G ==="

# P3-01: Nominal record invariant: construction, copy-update, elimination assumption, check elision
Expect-PassAndRun "P3_01_RecordInvariantIntroElimCopyUpdate" @"
module M
type Span =
    { Start: int
      Len: int }
    invariant fun s -> s.Start >= 0 && s.Len >= 0
let grow (s: Span) : Span =
    require (s.Start < 1000 && s.Len < 999)
    ensure fun r -> r.Start = s.Start && r.Len = s.Len + 1
    { s with Len = s.Len + 1 }
let spanEnd (s: Span) : int =
    require (s.Start < 1000 && s.Len < 1000)
    check (s.Start >= 0 && s.Len >= 0) then s.Start + s.Len else -1
[<EntryPoint>]
let main () : int =
    let s0 = { Start = 10; Len = 5 }
    let s1 = grow s0
    Console.writeln (Format.int (spanEnd s1))
    0
"@ "16"

# P3-02: Record literal violating invariant -> CCS8482
Expect-Fail "P3_02_RecordIntroRefuted" @"
module M
type Span =
    { Start: int
      Len: int }
    invariant fun s -> s.Start >= 0 && s.Len >= 0
let bad () : Span = { Start = -1; Len = 5 }
"@ "CCS8482"

# P3-03: Copy-and-update violating invariant -> CCS8482
Expect-Fail "P3_03_CopyUpdateRefuted" @"
module M
type Span =
    { Start: int
      Len: int }
    invariant fun s -> s.Start >= 0 && s.Len >= 0
let bad (s: Span) : Span = { s with Start = -5 }
"@ "CCS8482"

# P3-04: Single-case DU with irrefutable parsePat pattern: valid intro & elim, invalid -> CCS8482
Expect-PassAndRun "P3_04a_DuInvariantValid" @"
module M
type Positive =
    | Pos of int
    invariant fun (Pos n) -> n > 0
let getVal (p: Positive) : int =
    ensure fun r -> r > 0
    match p with
    | Pos n -> n
[<EntryPoint>]
let main () : int =
    let p = Pos 7
    Console.writeln (Format.int (getVal p))
    0
"@ "7"

Expect-Fail "P3_04b_DuInvariantRefuted" @"
module M
type Positive =
    | Pos of int
    invariant fun (Pos n) -> n > 0
let bad () : Positive = Pos 0
"@ "CCS8482"

# P3-05: Refutable pattern in type invariant -> CCS8484
Expect-Fail "P3_05_RefutablePatRejected" @"
module M
type Choice =
    | Left of int
    | Right of int
    invariant fun (Left n) -> n > 0
"@ "CCS8484"

# P3-06: Invariant on enum forbidden -> CCS8489
Expect-Fail "P3_06_EnumInvariantForbidden" @"
module M
type Color =
    | Red = 0
    | Blue = 1
    invariant fun c -> int c >= 0
"@ "CCS8489"

# P3-07: Invariant on type abbreviation forbidden -> CCS8489
Expect-Fail "P3_07_AbbrevInvariantForbidden" @"
module M
type MyInt = int
    invariant fun x -> x >= 0
"@ "CCS8489"

# P3-08: Deep immutability: mutable record field forbidden on invariant type -> CCS8489
Expect-Fail "P3_08_MutableFieldInvariantForbidden" @"
module M
type BadRec =
    { mutable X: int }
    invariant fun r -> r.X >= 0
"@ "CCS8489"

# P3-09: Deep immutability: writable View field forbidden on invariant type -> CCS8489
Expect-Fail "P3_09_WritableViewFieldInvariantForbidden" @"
module M
type BadViewRec =
    { Buf: View<int> }
    invariant fun r -> r.Buf.Length >= 0
"@ "CCS8489"

# P3-10: Heap-state independence: indexing array inside invariant forbidden -> CCS8489
Expect-Fail "P3_10_ArrayIndexInInvariantForbidden" @"
module M
type BadArrInv =
    { Data: int array }
    invariant fun r -> r.Data.Length > 0 && r.Data.[0] > 0
"@ "CCS8489"

# P3-11: Transitive zero-init violating struct record invariant -> CCS8482 / CCS8483
Expect-Fail "P3_11_ZeroInitViolatesInvariant" @"
module M
[<Struct>]
type PosBox =
    { Val: int }
    invariant fun b -> b.Val > 0
let bad () : PosBox array = Array.zeroCreate<PosBox> 4
"@ "CCS848[23]"

# P3-12: Transitive zero-init ALLOWED when struct zero_value satisfies invariant
Expect-PassAndRun "P3_12_ZeroInitSatisfiesInvariant" @"
module M
[<Struct>]
type NonNeg =
    { Val: int }
    invariant fun b -> b.Val >= 0
[<EntryPoint>]
let main () : int =
    let xs = Array.zeroCreate<NonNeg> 4
    Console.writeln (Format.int xs.Length)
    0
"@ "4"

# P3-13: Abstract struct type opacity blocks external Array.zeroCreate -> CCS8461
Expect-Fail "P3_13_AbstractTypeZeroInitOpacity" @"
module M
signature S =
    type Box
end
module Impl : S =
    [<Struct>]
    type Box = { X: int }
let bad () : Impl.Box array = Array.zeroCreate<Impl.Box> 4
"@ "CCS8461"

# P3-14: First-class unapplied DU ctor forbidden on invariant DU -> CCS8485
Expect-Fail "P3_14_FirstClassDuCtorForbidden" @"
module M
type Positive =
    | Pos of int
    invariant fun (Pos n) -> n > 0
let mk () : int -> Positive = Pos
"@ "CCS8485"

# P3-15: Forward helper call inside type invariant -> CCS8486
Expect-Fail "P3_15_ForwardHelperStratification" @"
module M
type T =
    { X: int }
    invariant fun t -> laterOk t.X
let laterOk (n: int) : bool = n > 0
"@ "CCS8486"

# P3-16: Generic nominal type with invariant
Expect-PassAndRun "P3_16a_GenericTypeInvariantValid" @"
module M
type Bounded<'T> =
    { Val: int
      Payload: 'T }
    invariant fun b -> b.Val >= 0
let readVal (b: Bounded<int>) : int =
    ensure fun r -> r >= 0
    b.Val
[<EntryPoint>]
let main () : int =
    let b = { Val = 9; Payload = 42 }
    Console.writeln (Format.int (readVal b))
    0
"@ "9"

Expect-Fail "P3_16b_GenericTypeInvariantRefuted" @"
module M
type Bounded<'T> =
    { Val: int
      Payload: 'T }
    invariant fun b -> b.Val >= 0
let bad () : Bounded<int> = { Val = -3; Payload = 42 }
"@ "CCS8482"

# P3-17: Untrusted FFI boundary returning invariant type rejected -> CCS8489
Expect-Fail "P3_17_FfiBoundaryInvariantRejected" @"
module M
type Span =
    { Start: int
      Len: int }
    invariant fun s -> s.Start >= 0 && s.Len >= 0
[<FidelityExtern("c_get_span")>]
val getSpan : unit -> Span
"@ "CCS8489"

# P3-18: Signature abstract-covariant polarity (valid passes, weakened impl -> CCS8460)
Expect-Pass "P3_18a_SignatureCovariantValid" @"
module M
signature S =
    type Pos =
        { X: int }
        invariant fun p -> p.X >= 0
end
module Impl : S =
    type Pos =
        { X: int }
        invariant fun p -> p.X >= 0
"@

Expect-Fail "P3_18b_SignaturePolarityViolation" @"
module M
signature S =
    type Pos =
        { X: int }
        invariant fun p -> p.X > 0
end
module Impl : S =
    type Pos =
        { X: int }
        invariant fun p -> p.X >= 0
"@ "CCS8460"

# P3-19: Nullary DU constructor introduction check
Expect-Fail "P3_19_NullaryDuIntroRefuted" @"
module M
type State =
    | Bad
    | Good
    invariant fun s -> s <> Bad
let fail () : State = Bad
"@ "CCS8482"

# P3-20: Mutable local holding deeply immutable invariant type is sound!
Expect-Pass "P3_20_MutableLocalOfInvariantType" @"
module M
type Span =
    { Start: int
      Len: int }
    invariant fun s -> s.Start >= 0 && s.Len >= 0
let step () : int =
    let mutable s = { Start = 1; Len = 2 }
    s <- { Start = 3; Len = 4 }
    prove (s.Start >= 0 && s.Len >= 0)
    s.Start
"@

Remove-Item -Recurse -Force $tmpRoot -ErrorAction SilentlyContinue
Write-Host "=== Phase 3 R2G Summary: $passed passed, $failed failed ==="
if ($failed -gt 0) { exit 1 }
