param(
    [string]$ClefExe = "$env:LOCALAPPDATA\Clef\bin\clef.exe"
)
$ErrorActionPreference = 'Stop'
if (-not (Test-Path $ClefExe)) { throw "ClefExe not found: $ClefExe" }

$tmpRoot = Join-Path ([System.IO.Path]::GetTempPath()) ("clef_rfc0006_p0_" + [Guid]::NewGuid().ToString("N").Substring(0, 8))
New-Item -ItemType Directory -Path $tmpRoot -Force | Out-Null

$passed = 0
$failed = 0

function Run-Check([string]$Name, [string]$Code) {
    $file = Join-Path $tmpRoot ($Name + ".clef")
    [System.IO.File]::WriteAllText($file, $Code, (New-Object System.Text.UTF8Encoding($false)))
    $psi = New-Object System.Diagnostics.ProcessStartInfo
    $psi.FileName = $ClefExe
    $psi.Arguments = "compile `"$file`" --check-only --analysis --no-cache"
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    $psi.UseShellExecute = $false
    $p = [System.Diagnostics.Process]::Start($psi)
    $out = $p.StandardOutput.ReadToEnd() + "`n" + $p.StandardError.ReadToEnd()
    $p.WaitForExit()
    return @{ Code = $p.ExitCode; Output = $out }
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

function Expect-Pass([string]$Name, [string]$Code) {
    $r = Run-Check $Name $Code
    if ($r.Code -eq 0 -and $r.Output -match 'check: OK') {
        Write-Host "  [PASS] $Name" -ForegroundColor Green
        $script:passed++
    } else {
        Write-Host "  [FAIL] $Name (rc=$($r.Code), expected check: OK)" -ForegroundColor Red
        $snip = ($r.Output -replace "`r?`n", " ")
        if ($snip.Length -gt 240) { $snip = $snip.Substring(0, 240) + "..." }
        Write-Host "         $snip"
        $script:failed++
    }
}

Write-Host "=== RFC 0006 Phase 0 Pre-Existing Soundness Hardening R2G ==="

# P0-01: Impure 0-arg global read inside require (CCS8480)
Expect-Fail "P0_01_ImpureZeroArgGlobalInRequire" @"
module M
let badGlobal =
    Console.writeln "side effect"
    42
let f (x: int) : int =
    require (x = badGlobal)
    x
"@ "CCS8480"

# P0-02: Indirect function call CK_FN_INDIRECT inside require (CCS8480)
Expect-Fail "P0_02_IndirectCallInRequire" @"
module M
let f (g: int -> bool) (x: int) : int =
    require (g x)
    x
"@ "CCS8480"

# P0-03: Opaque HOF callback in Array.exists inside require (CCS8480)
Expect-Fail "P0_03_OpaqueHofCallbackInRequire" @"
module M
let f (p: int -> bool) (xs: int array) : int =
    require (Array.exists p xs)
    xs.Length
"@ "CCS8480"

# P0-04: Mutating Simd.or4 inside require (CCS8480)
Expect-Fail "P0_04_SimdOr4ImpureInRequire" @"
module M
let f (a: int array) (b: int array) : int =
    require (a.Length >= 4 && b.Length >= 4 && (Simd.or4 a b 0; true))
    0
"@ "CCS8480"

# P0-05: Universal 0-parameter no-leading-require rule (CCS8484)
Expect-Fail "P0_05_ZeroParamLeadingRequire" @"
module M
let badConst : int =
    require (1 = 2)
    ensure fun r -> r = 999
    42
"@ "CCS8484"

# P0-06: Erased NK_LAMBDA inside prove MUST be verified (cannot smuggle false ensure!)
Expect-Fail "P0_06_ErasedLambdaFalseEnsure" @"
module M
prove badLemma (x: int) =
    ensure (x = x)
    let h (y: int) : int =
        ensure fun r -> r = y + 1
        y
    let _ = h x
    ()
"@ "CCS848[23]"

# P0-07: Nested local function back-call to recursive outer fn (Branch 0, CCS8486)
Expect-Fail "P0_07_NestedLocalFnBackCall" @"
module M
prove rec badRec (x: int) =
    require (x >= 0)
    decreases x
    ensure (x >= 0)
    let inner (y: int) : unit =
        badRec x
    inner 0
"@ "CCS8486"

# P0-08: Unbound variable capture in pkBodyExprNode/egInternExpr via prove let (MUST NOT prove 0 = 1!)
Expect-Fail "P0_08_ProveLetUnboundCaptureSoundness" @"
module M
require predWithProveLet (x: int) =
    prove let y = 0
    y = x
let caller (y: int) (x: int) : int =
    require (predWithProveLet x)
    ensure fun r -> r = y
    x
"@ "CCS848[235]"

# P0-09: Post-monomorphization generic impurity in contract (CCS8480)
Expect-Fail "P0_09a_NominalUnionIsNotAClosedSet" @"
module M
type IntOrStr = int | string
let apply<'T when 'T : IntOrStr> (x: 'T) : int =
    match 'T with
    | int -> 1
    | string -> 0
"@ "CCS8512"

Expect-Fail "P0_09_PostMonoGenericImpurity" @"
module M
let apply<'T when 'T : (int | string)> (x: 'T) : int =
    match 'T with
    | int ->
        Console.writeln "boom"
        1
    | string -> 0
let f (x: int) : int =
    require (apply x = 1)
    x
"@ "CCS8480"

# P0-10: Abstract DU nullary pattern match outside sealed module (CCS8461)
Expect-Fail "P0_10_AbstractDuNullaryPatOpacity" @"
signature
    type Token
    val make : unit -> Token
end
module M =
    type Token =
        | Empty
        | Val of int
    let make () : Token = Empty
let leak (t: M.Token) : int =
    match t with
    | M.Empty -> 1
    | _ -> 0
"@ "CCS8461"

# P0-11: Local pure runtime fn called in prove without mutating runtime closure codegen (positive!)
Expect-Pass "P0_11_PureLocalFnInProvePositive" @"
module M
let f (x: int) : int =
    require (x >= 0)
    let dbl (n: int) : int = n + n
    prove (dbl x = x + x)
    dbl x
"@

# P0-12: Impure local runtime fn called inside prove (CCS8480)
Expect-Fail "P0_12_ImpureLocalFnInProve" @"
module M
let f (x: int) : int =
    let noisy (n: int) : int =
        Console.writeln "hi"
        n
    prove (noisy x = x)
    x
"@ "CCS8480"

# P0-13: Pure top-level prove (P) calling earlier pure fn works with real ownerSrcPos (positive!)
Expect-Pass "P0_13_TopLevelBareProveEarlierFn" @"
module M
let inc (x: int) : int = x + 1
prove (inc 5 = 6)
"@

# P0-14: Named prove lemma argument definedness checked (div by zero in arg -> CCS8481)
Expect-Fail "P0_14_ProveLemmaArgDefinedness" @"
module M
prove trivial (a: int) =
    ensure (a = a)
let f (x: int) : int =
    prove (trivial (10 / x))
    x
"@ "CCS8481"

# P0-15: ccCheckDefinedness checks shift amount >= 0 && < 64 (CCS8481)
Expect-Fail "P0_15_ContractShiftDefinedness" @"
module M
let f (x: int) (s: int) : int =
    require ((x <<< s) >= 0)
    x
"@ "CCS8481"

Remove-Item -Recurse -Force $tmpRoot -ErrorAction SilentlyContinue
Write-Host "=== Phase 0 R2G Summary: $passed passed, $failed failed ==="
if ($failed -gt 0) { exit 1 }
