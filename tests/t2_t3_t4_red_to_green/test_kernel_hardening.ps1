$ErrorActionPreference = 'Stop'
$clef = 'C:\wk\ClefWorkspace\Composer\.artifacts\clef.exe'

$tests = @(
  @{ name = 'P1a_prove_ends_ensure_no_unit'; expect = 0; code = "module T`nprove foo (x: int) =`n    require (x >= 0)`n    ensure (x + 1 > 0)`n" },
  @{ name = 'P1b_prove_ends_prove_no_unit'; expect = 0; code = "module T`nprove foo (x: int) =`n    require (x >= 0)`n    prove (x + 1 > 0)`n" },
  @{ name = 'N1c_prove_false_ensure_no_unit'; expect = 1; expectDiag = 'CCS8482'; code = "module T`nprove foo (x: int) =`n    require (x >= 0)`n    ensure (x < 0)`n" },
  @{ name = 'P2a_closed_bool_eq_and_neq'; expect = 0; code = "module T`nprove (for a in 0 .. 1 -> ((a = 1) = (a <> 0)) && ((a = 0) <> (a = 1)))`n" },
  @{ name = 'N2b_closed_bool_eq_false'; expect = 1; expectDiag = 'CCS8482'; code = "module T`nprove (for a in 0 .. 1 -> (a = 1) = (a = 0))`n" },
  @{ name = 'P3a_else_neq_const'; expect = 0; code = "module T`nprove bar (x: int) =`n    if x = 5 then`n        prove (x = 5)`n    else`n        prove (x <> 5)`n" },
  @{ name = 'P3b_neg_conj_unit_prop'; expect = 0; code = "module T`nprove baz (x: int) (y: int) =`n    require (x > 0 && not (x > 0 && y = 0))`n    ensure (y <> 0)`n" },
  @{ name = 'P3c_or_unit_prop'; expect = 0; code = "module T`nprove qux (x: int) (y: int) =`n    require (x = 0 && (x <> 0 || y = 7))`n    ensure (y = 7)`n" },
  @{ name = 'N3d_neq_refuted_after_assign_5'; expect = 1; expectDiag = 'CCS8482'; code = "module T`nlet f (x: int) : int =`n    let mutable m = x`n    if m <> 5 then`n        m <- 5`n        prove (m <> 5)`n    0`n" },
  @{ name = 'N3e_neq_unsettled_after_assign_y'; expect = 1; expectDiag = 'CCS8483'; code = "module T`nlet f (x: int) (y: int) : int =`n    let mutable m = x`n    if m <> 5 then`n        m <- y`n        prove (m <> 5)`n    0`n" },
  @{ name = 'N3f_neg_conj_neither_known'; expect = 1; expectDiag = 'CCS8483'; code = "module T`nprove bad (x: int) (y: int) =`n    require (not (x > 0 && y = 0))`n    ensure (y <> 0)`n" },
  @{ name = 'P4a_u32_lia_above_1e9'; expect = 0; code = "module T`nprove widLia (x: int) (y: int) =`n    require (x + y <= 4294967295 && x >= 0 && y >= 0)`n    ensure (x <= 4294967295)`n" },
  @{ name = 'N4b_lia_huge_overflow_rejected'; expect = 1; expectDiag = 'CCS8483'; code = "module T`nprove ovf (x: int) (y: int) =`n    require (x + y <= 9000000000000000000 && x >= 0 && y >= 0)`n    ensure (x <= 9000000000000000000)`n" },
  @{ name = 'P5a_const_bitwise_fold'; expect = 0; code = "module T`nprove (((-5) &&& 65535) = 65531 && (1 <<< 10) = 1024 && (1024 >>> 2) = 256 && ((12 ||| 3) = 15) && ((15 ^^^ 6) = 9) && ((~~~0) = -1))`n" },
  @{ name = 'N5b_const_bitwise_wrong_refuted'; expect = 1; expectDiag = 'CCS8482'; code = "module T`nprove (((-5) &&& 65535) = 65530)`n" },
  @{ name = 'N5c_invalid_shift_64_rejected'; expect = 1; expectDiag = 'CCS8350'; code = "module T`nprove ((1 <<< 64) = 0)`n" }
)

$pass = 0; $fail = 0
foreach ($t in $tests) {
  $p = Join-Path $env:TEMP "$($t.name).clef"
  Set-Content -Path $p -Value $t.code -Encoding utf8
  $out = (& $clef compile --check-only $p 2>&1) -join ' | '
  $rc = $LASTEXITCODE
  Remove-Item $p -Force -ErrorAction SilentlyContinue
  $ok = ($rc -eq $t.expect)
  if ($ok -and $t.ContainsKey('expectDiag')) { $ok = ($out -match $t.expectDiag) }
  if ($ok) { $pass++; Write-Host "[PASS] $($t.name) (rc=$rc)" }
  else { $fail++; Write-Host "[FAIL] $($t.name) (rc=$rc, expected $($t.expect)) :: $out" }
}
Write-Host "=== KERNEL HARDENING SUITE: $pass PASS / $fail FAIL ==="
if ($fail -gt 0) { exit 1 }
exit 0
