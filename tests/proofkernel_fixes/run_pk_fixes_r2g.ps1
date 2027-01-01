param(
    [string]$ClefExe = "C:\Users\shaya\AppData\Local\Clef\bin\clef.exe"
)

$ErrorActionPreference = "Stop"
if (-not (Test-Path $ClefExe)) { throw "clef.exe not found at $ClefExe" }

$tmpRoot = Join-Path ([System.IO.Path]::GetTempPath()) ("clef_pk_fixes_" + [Guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Path $tmpRoot -Force | Out-Null

$passed = 0
$failed = 0
$results = New-Object System.Collections.Generic.List[string]

function Invoke-ClefCheck([string]$Name, [string]$Code, [string]$DiagFormat = "json") {
    $file = Join-Path $tmpRoot ($Name + ".clef")
    [System.IO.File]::WriteAllText($file, $Code, (New-Object System.Text.UTF8Encoding($false)))
    $psi = New-Object System.Diagnostics.ProcessStartInfo
    $psi.FileName = $ClefExe
    $psi.Arguments = "compile `"$file`" --check-only --analysis --no-cache --diag-format $DiagFormat"
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    $psi.UseShellExecute = $false
    $p = [System.Diagnostics.Process]::Start($psi)
    $stdout = $p.StandardOutput.ReadToEnd()
    $stderr = $p.StandardError.ReadToEnd()
    $p.WaitForExit()
    return [PSCustomObject]@{ ExitCode = $p.ExitCode; Stdout = $stdout; Stderr = $stderr }
}

function Expect-Pass([string]$Name, [string]$Code) {
    $r = Invoke-ClefCheck $Name $Code "json"
    if ($r.ExitCode -eq 0 -and $r.Stdout -match '"ok"\s*:\s*true' -and $r.Stdout -match '"unsettled"\s*:\s*0' -and $r.Stdout -match '"refuted"\s*:\s*0') {
        $script:passed++
        $results.Add("[PASS] $Name")
    } else {
        $script:failed++
        $msg = ($r.Stdout + " " + $r.Stderr) -replace '\r?\n', ' '
        if ($msg.Length -gt 240) { $msg = $msg.Substring(0, 240) + "..." }
        $results.Add("[FAIL] $Name (rc=$($r.ExitCode)) :: $msg")
    }
}

function Expect-Reject([string]$Name, [string]$Code, [string]$MustMatch, [string]$MustNotMatch = "") {
    $r = Invoke-ClefCheck $Name $Code "json"
    $comb = $r.Stdout + "`n" + $r.Stderr
    $okCode = ($r.ExitCode -ne 0)
    $noSyntax = ($comb -notmatch '"code"\s*:\s*"CCS0010"')
    $hasMatch = ($comb -match $MustMatch)
    $noForbidden = ([string]::IsNullOrEmpty($MustNotMatch) -or ($comb -notmatch $MustNotMatch))
    if ($okCode -and $noSyntax -and $hasMatch -and $noForbidden) {
        $script:passed++
        $results.Add("[PASS] $Name")
    } else {
        $script:failed++
        $short = ($comb -replace '\r?\n', ' ')
        if ($short.Length -gt 260) { $short = $short.Substring(0, 260) + "..." }
        $results.Add("[FAIL] $Name (rc=$($r.ExitCode), noSyn=$noSyntax, match=$hasMatch, noForb=$noForbidden) :: $short")
    }
}

# --- PK-01: Conditional / clamped decreases ---
Expect-Pass "PK01_a_WhileCondDecreases" @'
module PK01a
let f (n: int) : int =
    require (0 <= n && n <= 1000)
    let mutable i = 0
    while i < n do
        invariant (0 <= i && i <= n)
        decreases (if n > i then n - i else 0)
        i <- i + 1
    i
'@

Expect-Pass "PK01_b_WhileCondDecreasesSym" @'
module PK01b
let f (n: int) : int =
    require (0 <= n && n <= 1000)
    let mutable i = 0
    while i < n do
        invariant (0 <= i && i <= n)
        decreases (if i < n then n - i else 0)
        i <- i + 1
    i
'@

Expect-Reject "PK01_c_WhileCondDecreasesNegBranch" @'
module PK01c
let f (n: int) (k: int) : int =
    require (0 <= n && n <= 1000 && 0 <= k && k <= 1000)
    let mutable i = 0
    while i < n do
        invariant (0 <= i && i <= n)
        decreases (if k > i then n - i else -1)
        i <- i + 1
    i
'@ '"code"\s*:\s*"CCS8487"'

Expect-Reject "PK01_d_WhileCondDecreasesNoDrop" @'
module PK01d
let f (n: int) : int =
    require (0 <= n && n <= 1000)
    let mutable i = 0
    while i < n do
        invariant (0 <= i && i <= n)
        decreases (if n > i then n - i else 0)
        let _ = i
        ()
    i
'@ '"code"\s*:\s*"CCS8487"'

Expect-Pass "PK01_e_RecCondDecreases" @'
module PK01e
prove rec down (n: int) =
    require (0 <= n && n <= 1000)
    decreases (if n > 0 then n else 0)
    if n > 0 then down (n - 1)
    else ()
'@

# @spec-test: rule.decreases.smaller@0038, rule.premise.only-what-holds@0033
Expect-Reject "PK01_f_ClampedMeasurePlateau" @'
module PK01f
prove rec down (n: int) =
    require (0 <= n && n <= 1000)
    decreases (if n > 1 then n else 1)
    if n > 0 then down (n - 1)
    else ()
'@ '"code"\s*:\s*"CCS8487"'

Expect-Reject "PK01_g_GuardWithoutDescent" @'
module PK01g
prove rec down (n: int) =
    require (0 <= n && n <= 1000)
    decreases (if n > 0 then n else 0)
    if n > 0 then down n
    else ()
'@ '"code"\s*:\s*"CCS8487"'

# --- PK-02: ccSnapMutVarsStateAt interval-to-relational bridge ---
Expect-Pass "PK02_a_SnapConstResetRelUpper" @'
module PK02a
let f (flag: int) : int =
    let mutable steps = 0
    let mutable aDepth = 0
    while steps < 4096 do
        invariant (0 <= steps && steps <= 4096 && 0 <= aDepth && aDepth <= steps)
        decreases (4096 - steps)
        if flag = 0 then
            aDepth <- 0
        else
            aDepth <- aDepth + 1
        steps <- steps + 1
    aDepth
'@

Expect-Pass "PK02_b_SnapConstResetRelSym" @'
module PK02b
let f (flag: int) : int =
    let mutable steps = 0
    let mutable aDepth = 0
    while steps < 4096 do
        invariant (0 <= steps && steps <= 4096 && 0 <= aDepth && steps >= aDepth)
        decreases (4096 - steps)
        if flag = 0 then
            aDepth <- 0
        else
            aDepth <- aDepth + 1
        steps <- steps + 1
    aDepth
'@

# --- PK-03: NK_ASSIGN_VAR & NK_LET with NK_IF RHS ---
Expect-Pass "PK03_a_AssignIfRhsRelPreserved" @'
module PK03a
let f (flag: int) : int =
    let mutable steps = 0
    let mutable aDepth = 0
    while steps < 4096 do
        invariant (0 <= steps && steps <= 4096 && 0 <= aDepth && aDepth <= steps)
        decreases (4096 - steps)
        if flag = 0 then
            aDepth <- if aDepth >= 3 then aDepth - 3 else 0
        elif flag = 1 then
            aDepth <- aDepth + 1
        else
            aDepth <- if aDepth > 0 then aDepth - 1 else 0
        steps <- steps + 1
    aDepth
'@

Expect-Reject "PK03_b_AssignIfRhsSoundnessNeg" @'
module PK03b
let f (flag: int) : int =
    let mutable steps = 0
    let mutable aDepth = 0
    while steps < 4096 do
        invariant (0 <= steps && steps <= 4096 && 0 <= aDepth && aDepth <= steps)
        decreases (4096 - steps)
        aDepth <- if flag = 0 then aDepth + 2 else 0
        steps <- steps + 1
    aDepth
'@ '"category"\s*:\s*"InvariantUnsettled"' '"PreconditionUnsettled"'

Expect-Pass "PK03_c_LetIfRhsRelPreserved" @'
module PK03c
let f (a: int) (steps: int) : int =
    require (0 <= a && a <= steps && steps <= 4096)
    let next = if a >= 3 then a - 3 else 0
    prove (0 <= next && next <= steps)
    next
'@

# --- PK-04: Disjunctive require (A || B) auto case-split ---
Expect-Pass "PK04_a_DisjunctiveRequireProve" @'
module PK04a
prove lem_disjoint (ty: int) =
    require (ty = -1 || (ty >= 2000 && ty < 2990))
    ensure ((ty < 1000 || ty >= 2000) && ty < 4000)
'@

Expect-Pass "PK04_b_DisjunctiveThreeWay" @'
module PK04b
prove lem_three (x: int) =
    require (x = 0 || x = 10 || (x >= 20 && x <= 30))
    ensure (x >= 0 && x <= 30 && x <> 5 && x <> 15)
'@

Expect-Reject "PK04_c_DisjunctiveSoundnessNeg" @'
module PK04c
prove lem_bad (ty: int) =
    require (ty = 1500 || (ty >= 2000 && ty < 2990))
    ensure ((ty < 1000 || ty >= 2000) && ty < 4000)
'@ '"code"\s*:\s*"CCS848[23]"'

Expect-Reject "PK04_d_DisjunctiveMutableInvalidationNeg" @'
module PK04d
let f (x: int) : int =
    require (x = 0 || x = 1)
    let mutable m = x
    m <- 5
    prove (m = 0 || m = 1)
    m
'@ '"code"\s*:\s*"CCS848[23]"'

# --- PK-05: Loop invariant inductive-step diagnostic category & contract counters ---
Expect-Reject "PK05_a_WhileInvInductiveDiagAndCount" @'
module PK05a
let f (n: int) : int =
    require (0 <= n && n <= 100)
    let mutable i = 0
    let mutable s = 0
    while i < n do
        invariant (0 <= i && i <= n && s <= i)
        decreases (n - i)
        s <- s + 2
        i <- i + 1
    s
'@ '"category"\s*:\s*"InvariantUnsettled"' '"PreconditionUnsettled"|"unsettled"\s*:\s*0'

Expect-Reject "PK05_b_ForInvInductiveDiagAndCount" @'
module PK05b
let f (n: int) : int =
    require (0 <= n && n <= 100)
    let mutable s = 0
    for i = 0 to n do
        invariant (s <= i)
        s <- s + 2
    s
'@ '"category"\s*:\s*"InvariantUnsettled"' '"PreconditionUnsettled"|"unsettled"\s*:\s*0'

# --- PK-06: Loop decreases well-foundedness wording ---
Expect-Reject "PK06_a_WhileDecreasesGe0Message" @'
module PK06a
let f (n: int) : int =
    require (0 <= n && n <= 100)
    let mutable i = 0
    while i < n do
        invariant (0 <= i && i <= n)
        decreases (i - 1)
        i <- i + 1
    i
'@ '"message"\s*:\s*"Loop decreases measure must be provably >= 0"' 'Recursive prove lemma'

Expect-Reject "PK06_b_WhileDecreasesNoDropMessage" @'
module PK06b
let f (n: int) : int =
    require (0 <= n && n <= 100)
    let mutable i = 0
    while i < n do
        invariant (0 <= i && i <= n)
        decreases (n - i)
        let _ = i
        ()
    i
'@ '"message"\s*:\s*"Loop body does not strictly decrease loop termination measure"' 'Recursive prove lemma'

# --- PK-08: Symmetric additive/subtractive monotonicity & nested while post-state ---
Expect-Pass "PK08_a_AddSubMonotonicitySym" @'
module PK08a
let f (a: int) (b: int) : int =
    require (0 <= a && a <= 1000 && 1 <= b && b <= 8)
    let c1 = a + b
    let c2 = b + a
    let c3 = a - b
    prove (a <= c1 && c1 >= a && a < c1)
    prove (a <= c2 && c2 >= a && a < c2)
    prove (c3 <= a && a >= c3 && c3 < a)
    let mutable m = 0
    m <- a + b
    prove (a <= m && m <= a + 8)
    m <- a - b
    prove (m <= a && a <= m + 8)
    c1 + c2 + c3 + m
'@

Expect-Pass "PK08_b_NestedWhilePostState" @'
module PK08b
let f (tpCnt: int) (uCnt: int) : int =
    require (0 <= tpCnt && tpCnt <= 8 && 0 <= uCnt && uCnt <= 16)
    let mutable vRowCnt = 1
    let mutable vBudgetOk = true
    let mutable vti = 0
    while vti < tpCnt && vBudgetOk && vRowCnt > 0 do
        invariant (0 <= vti && vti <= tpCnt && 0 <= vRowCnt && vRowCnt <= 256)
        decreases (tpCnt - vti)
        let mutable vNextCnt = 0
        let mutable ri = 0
        while ri < vRowCnt && vBudgetOk do
            invariant (0 <= ri && ri <= vRowCnt && 0 <= vNextCnt && vNextCnt <= 256)
            decreases (vRowCnt - ri)
            if vNextCnt < 256 then
                vNextCnt <- vNextCnt + 1
            else
                vBudgetOk <- false
            ri <- ri + 1
        if vBudgetOk then
            vRowCnt <- vNextCnt
        vti <- vti + 1
    vRowCnt
'@

# --- PK-09: Multi-branch if/elif relEnv starvation on loop decreases (Parser.clef:508-509) ---
Expect-Pass "PK09_MultiBranchDecreasesRelStarvation" @'
module PK09
let rec isParenTypePatGroup (tok: int array) (lpPos: int) (depth: int) : bool =
    require (0 <= depth && depth <= 16)
    decreases (16 - depth)
    if depth >= 16 then false
    else
        let mutable pos = lpPos + 1
        let mutable pDepth = 0
        let mutable aDepth = 0
        let mutable bDepth = 0
        let mutable found = false
        let mutable keep = true
        let mutable steps = 0
        while keep && steps < 4096 do
            invariant (0 <= steps && steps <= 4096 && 0 <= pDepth && pDepth <= steps && 0 <= aDepth && aDepth <= steps && 0 <= bDepth && bDepth <= steps)
            decreases (4096 - steps)
            let k = if pos >= 0 && pos < tok.Length then tok.[pos] else 0
            if k = 0 then keep <- false
            elif k = 1 then
                if pDepth = 0 && aDepth = 0 && bDepth = 0 && isParenTypePatGroup tok pos (depth + 1) then
                    found <- true
                    keep <- false
                else
                    pDepth <- pDepth + 1
            elif k = 2 then
                if pDepth = 0 then keep <- false
                else pDepth <- pDepth - 1
            elif k = 3 then aDepth <- aDepth + 1
            elif k = 4 && aDepth > 0 then aDepth <- aDepth - 1
            elif k = 5 && aDepth >= 3 then aDepth <- aDepth - 3
            elif k = 5 && aDepth > 0 then aDepth <- 0
            elif k = 6 then bDepth <- bDepth + 1
            elif k = 7 && bDepth > 0 then bDepth <- bDepth - 1
            elif pDepth = 0 && aDepth = 0 && bDepth = 0 then
                if k = 8 then
                    found <- true
                    keep <- false
            pos <- pos + 1
            steps <- steps + 1
        found
'@

# --- PK-10: Flat iterative && spine flattening up to 64 conjuncts (no depth-16 truncation!) ---
Expect-Pass "PK10_a_LongConjunctionChain40" @'
module PK10a
prove long_and_40 (x: int) =
    require (x = 7)
    ensure (x = 7 && x >= 0 && x <= 10 && x <> 0 && x <> 1 && x <> 2 && x <> 3 && x <> 4 &&
            x <> 5 && x <> 6 && x <> 8 && x <> 9 && x <> 10 && x + 1 = 8 && x + 2 = 9 && x + 3 = 10 &&
            x - 1 = 6 && x - 2 = 5 && x - 3 = 4 && x - 4 = 3 && x - 5 = 2 && x - 6 = 1 && x - 7 = 0 &&
            x * 2 = 14 && x * 3 = 21 && x < 8 && x < 9 && x < 10 && x < 11 && x < 12 &&
            x > 6 && x > 5 && x > 4 && x > 3 && x > 2 && x > 1 && x > 0 && x >= 7 && x <= 7 && x + 0 = 7)
'@

Expect-Reject "PK10_b_LongConjunctionChainFirstFalseNeg" @'
module PK10b
prove long_and_40_bad (x: int) =
    require (x = 7)
    ensure (x = 99 && x >= 0 && x <= 10 && x <> 0 && x <> 1 && x <> 2 && x <> 3 && x <> 4 &&
            x <> 5 && x <> 6 && x <> 8 && x <> 9 && x <> 10 && x + 1 = 8 && x + 2 = 9 && x + 3 = 10 &&
            x - 1 = 6 && x - 2 = 5 && x - 3 = 4 && x - 4 = 3 && x - 5 = 2 && x - 6 = 1 && x - 7 = 0 &&
            x * 2 = 14 && x * 3 = 21 && x < 8 && x < 9 && x < 10 && x < 11 && x < 12 &&
            x > 6 && x > 5 && x > 4 && x > 3 && x > 2 && x > 1 && x > 0 && x >= 7 && x <= 7 && x + 0 = 7)
'@ '"code"\s*:\s*"CCS848[23]"'

function Expect-CheckGuard([string]$Name, [string]$Code, [int]$Pending) {
    $r = Invoke-ClefCheck $Name $Code
    $report = $r.Stdout | ConvertFrom-Json
    $telemetry = $report.saturation.kernelTelemetry
    if ($r.ExitCode -eq 0 -and $report.ok -and $telemetry.obligationsByKind.ContractCheck -eq 1 -and
        $telemetry.pendingByKind.ContractCheck -eq $Pending -and $report.summary.obligations.pending -eq $Pending) {
        $script:passed++
        $results.Add("[PASS] $Name")
    } else {
        $script:failed++
        $results.Add("[FAIL] $Name (rc=$($r.ExitCode), pending checks=$($telemetry.pendingByKind.ContractCheck), expected=$Pending)")
    }
}

Expect-CheckGuard "PK11_a_NamedCheck" @'
/// @spec-test: rule.check.obligation@0034, rule.check.backstopped@0034
module NamedCheck

type Track : struct = { Keys: View<int> }
type State : struct = { Fields: Track; Raw: int array }

require let valid (ft: Track) (i: int) : bool =
    0 <= i && i < ft.Keys.Length

let read (s: State) : unit =
    require (s.Raw.Length > 0)
    let count = s.Raw.[0]
    if count > 0 then
        let ft = s.Fields
        let lim = if count <= ft.Keys.Length then count else ft.Keys.Length
        let mutable i = 0
        while i < lim do
            invariant (0 <= i && i <= lim)
            decreases (lim - i)
            check (valid ft i) then
                s.Raw.[0] <- ft.Keys.[i]
            else ()
            i <- i + 1

let main () : int = 0
'@ 0

Expect-Reject "PK11_b_RefutedCheck" @'
/// @spec-test: rule.check.obligation@0034
module RefutedCheck
require let positive (x: int) : bool = x > 0
let f (x: int) : int =
    require (x <= 0)
    check (positive x) then 1 else 0
let main () : int = 0
'@ '"code"\s*:\s*"CCS8482"'

Expect-CheckGuard "PK11_c_RetainedCheck" @'
/// @spec-test: rule.arithmetic.integer-exact@0044, rule.check.backstopped@0034
module RetainedCheck
require let grows (x: int) : bool = x + 1 > x
let f (x: int) : int = check (grows x) then 1 else 0
let main () : int = 0
'@ 1

$scan = @'
/// @spec-test: rule.while.premise-after@0041, rule.shortcut.and@0030, rule.ensure.obligation@0038
module QuantifiedExit

let allNonnegative (a: int array) : bool =
    ensure fun r -> r = (for x in a -> x >= 0)
    let mutable i = 0
    while i < a.Length && a.[i] >= 0 do
        invariant (0 <= i && i <= a.Length)
        invariant (for k in 0 .. i - 1 -> a.[k] >= 0)
        decreases (a.Length - i)
        i <- i + 1
    i = a.Length

let main () : int = 0
'@
Expect-Pass "PK12_a_QuantifiedExit" $scan
$reversed = $scan.Replace('r = (for x in a -> x >= 0)', '(for x in a -> 0 <= x) = r').
                  Replace('i < a.Length && a.[i] >= 0', 'a.Length > i && 0 <= a.[i]').
                  Replace('    i = a.Length', '    a.Length = i')
Expect-Pass "PK12_b_ReversedExit" $reversed
$unsettled = '"code"\s*:\s*"CCS8483"[^}]*"category"\s*:\s*"PostconditionUnsettled"'
Expect-Reject "PK12_c_WrongStoppingElement" ($scan.Replace('a.[i] >= 0', 'a.[i] > 0')) $unsettled
Expect-Reject "PK12_d_WrongPrefix" ($scan.Replace('x >= 0', 'x > 0')) $unsettled
$write = '    if a.Length > 0 then a.[0] <- -1' + [Environment]::NewLine
Expect-Reject "PK12_e_StalePrefix" ($scan.Replace('    i = a.Length', $write + '    i = a.Length')) $unsettled

Remove-Item -LiteralPath $tmpRoot -Recurse -Force -ErrorAction SilentlyContinue
foreach ($line in $results) { Write-Output $line }
Write-Output ("`nPK-Fixes R2G Summary: {0} passed, {1} failed (total {2})" -f $passed, $failed, ($passed + $failed))
if ($failed -gt 0) { exit 1 } else { exit 0 }
