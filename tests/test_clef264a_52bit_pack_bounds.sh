#!/usr/bin/env bash
# Discriminating Red-to-Green + Red-Team regression suite for FidelityFramework/clef#264a (and #233 alignment):
# - P1: SafrSSL.CAbi.packHandle exact shift/or form (`<<< 44`, `<<< 20`, `|||`, `&&&` mask identity) -> discharges h > 0 & 52-bit range
# - P2: Linear constant-scale form (`tableId * 2^44 + gen * 2^20 + slot * 2^8 + tag`) -> discharges h > 0 & 52-bit range
# - P3: Negative constant-scale product within 62-bit safe envelope -> discharges exact negative range
# - P4: Native compile & runtime oracle matching proved boundary values (min=17592187092993, max=4503599627370495)
# - N1: 63-bit signed overflow in multiplication (`10^9 * 10^10`) rejected fail-closed (never proved positive)
# - N2: 63-bit signed overflow in shift (`524288 <<< 44 = 2^63`) rejected fail-closed
# - N3: Mask truncation (`256..511 &&& 255`) rejected fail-closed (256 &&& 255 = 0)
# - N4: Non-contiguous mask (`1..100 &&& 170`) rejected fail-closed (1 &&& 170 = 0)
# - N5: Overflowing constant-scale `2^30` product (`10^10 * 2^30 > Int64.MaxValue`) rejected fail-closed
set -euo pipefail

CLEF_BIN="${1:-${CLEF_BIN:-clef}}"
MODE="${2:-fixed}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
SCRATCH_BASE="${CLEF_TEST_SCRATCH_DIR:-$REPO_ROOT/artifacts/scratch}"
mkdir -p "$SCRATCH_BASE"
WORK_DIR="$(mktemp -d "$SCRATCH_BASE/clef264a-test.XXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

PASS=0
FAIL=0
pass() { echo "  [PASS] $1"; PASS=$((PASS + 1)); }
fail() { echo "  [FAIL] $1"; FAIL=$((FAIL + 1)); }

run_check() {
    local name="$1"
    local src="$2"
    local dir="$WORK_DIR/$name"
    mkdir -p "$dir"
    printf '%s\n' "$src" > "$dir/Mod.clef"
    cat > "$dir/Mod.fidproj" <<EOF
[package]
name = "$name"
version = "0.1.0"
[compilation]
target = "cpu"
[build]
sources = ["Mod.clef"]
output = "lib${name}.a"
output_kind = "library"
EOF
    "$CLEF_BIN" compile --check-only --analysis --no-cache "$dir/Mod.fidproj" >"$dir/out.log" 2>&1
}

echo "=== Clef #264a 52-bit interval & shift-or bounds suite (CLEF_BIN=$CLEF_BIN, MODE=$MODE) ==="

POS_SRC='module Clef264aPos

let literal TABLE_MASK = 255
let literal GEN_MASK = 16777215
let literal SLOT_MASK = 4095
let literal TAG_MASK = 255

let packHandleShiftOr (tableId: int) (slot: int) (generation: int) (typeTag: int) : int =
    require (1 <= tableId && tableId <= TABLE_MASK && 0 <= slot && slot <= SLOT_MASK && 1 <= generation && generation <= GEN_MASK && 1 <= typeTag && typeTag <= TAG_MASK)
    ensure fun h -> h > 0 && h >= 17592186044416 && h <= 4503599627370495
    let lo = (slot * 256) + typeTag
    prove (1 <= lo && lo <= 1048575)
    ((tableId &&& TABLE_MASK) <<< 44)
    ||| ((generation &&& GEN_MASK) <<< 20)
    ||| lo

let packHandleMulAdd (tableId: int) (slot: int) (generation: int) (typeTag: int) : int =
    require (1 <= tableId && tableId <= TABLE_MASK && 0 <= slot && slot <= SLOT_MASK && 1 <= generation && generation <= GEN_MASK && 1 <= typeTag && typeTag <= TAG_MASK)
    ensure fun h -> h > 0 && h >= 17592187092993 && h <= 4503599627370495
    (tableId * 17592186044416) + (generation * 1048576) + (slot * 256) + typeTag

let scaleNegSafe (x: int) : int =
    require (-255 <= x && x <= -1)
    ensure fun y -> y < 0 && y >= -4486007441326080 && y <= -17592186044416
    x * 17592186044416
'

if [ "$MODE" = "baseline" ]; then
    if run_check "pos_pack" "$POS_SRC"; then
        fail "Baseline RED expected failure on 52-bit packHandle, but check succeeded"
    else
        pass "Baseline RED confirmed: 52-bit packHandle rejected on pre-#264a compiler"
    fi
else
    if run_check "pos_pack" "$POS_SRC"; then
        if grep -q "check: OK" "$WORK_DIR/pos_pack/out.log" && grep -q "obligations: 2/2 discharged" "$WORK_DIR/pos_pack/out.log" && grep -q "contracts: 7/7 proved" "$WORK_DIR/pos_pack/out.log" && grep -q "sat: 0" "$WORK_DIR/pos_pack/out.log"; then
            pass "P1+P2+P3: 52-bit shift-or, linear mul-add, and negative safe scale proved natively (7/7 proved, 2/2 discharged, sat: 0)"
        else
            fail "P1+P2+P3: unexpected summary in $(cat "$WORK_DIR/pos_pack/out.log")"
        fi
    else
        echo "  [ERR] pos_pack output:"
        cat "$WORK_DIR/pos_pack/out.log"
        fail "P1+P2+P3: 52-bit packHandle failed verification"
    fi

    # P4: Native compile and runtime oracle at min/max boundary inputs
    "$CLEF_BIN" compile --static --no-cache "$WORK_DIR/pos_pack/Mod.fidproj" -o "$WORK_DIR/pos_pack/libpos_pack.a" >/dev/null
    cat > "$WORK_DIR/pos_pack/driver.c" << 'EOF'
#include <stdio.h>
#include <stdint.h>
extern int64_t clef_packHandleShiftOr(int64_t t, int64_t s, int64_t g, int64_t k);
extern int64_t clef_packHandleMulAdd(int64_t t, int64_t s, int64_t g, int64_t k);
extern int64_t clef_scaleNegSafe(int64_t x);
int main(void) {
    int64_t lo1 = clef_packHandleShiftOr(1, 0, 1, 1);
    int64_t lo2 = clef_packHandleMulAdd(1, 0, 1, 1);
    int64_t hi1 = clef_packHandleShiftOr(255, 4095, 16777215, 255);
    int64_t hi2 = clef_packHandleMulAdd(255, 4095, 16777215, 255);
    int64_t neg = clef_scaleNegSafe(-255);
    if (lo1 != 17592187092993LL || lo2 != 17592187092993LL) return 1;
    if (hi1 != 4503599627370495LL || hi2 != 4503599627370495LL) return 2;
    if (neg != -4486007441326080LL) return 3;
    printf("P4_OK lo=%ld hi=%ld neg=%ld\n", (long)lo1, (long)hi1, (long)neg);
    return 0;
}
EOF
    cc -std=c11 -Wall -Wextra -Werror -O1 "$WORK_DIR/pos_pack/driver.c" "$WORK_DIR/pos_pack/libpos_pack.a" -o "$WORK_DIR/pos_pack/driver" -lm
    if "$WORK_DIR/pos_pack/driver" | grep -q "P4_OK"; then
        pass "P4: native execution matches exact 52-bit proved bounds"
    else
        fail "P4: native execution mismatch"
    fi
fi

# Negative controls (must fail closed in BOTH baseline and fixed modes!)
check_neg() {
    local name="$1"
    local label="$2"
    local src="$3"
    if run_check "$name" "$src"; then
        fail "$label: unexpectedly ACCEPTED unsound overflow/mask claim!"
    else
        if grep -qE "CCS84[0-9]{2}|CLEF100[0-9]|unsettled|refuted|falsifiable|failed" "$WORK_DIR/$name/out.log"; then
            pass "$label: rejected fail-closed"
        else
            fail "$label: failed for unexpected reason: $(cat "$WORK_DIR/$name/out.log")"
        fi
    fi
}

check_neg "neg_n1_mul_ovf" "N1 (64-bit double-wrap mul overflow 1..2e9 * 1e10)" 'module NegN1
let badMul (x: int) : int =
    require (1 <= x && x <= 2000000000)
    ensure fun y -> y > 0
    x * 10000000000
'

check_neg "neg_n2_shl_ovf" "N2 (63-bit shl overflow 524288 <<< 44)" 'module NegN2
let badShl (x: int) : int =
    require (1 <= x && x <= 524288)
    ensure fun y -> y > 0
    x <<< 44
'

check_neg "neg_n3_mask_trunc" "N3 (mask truncation 256..511 &&& 255)" 'module NegN3
let badMask (x: int) : int =
    require (256 <= x && x <= 511)
    ensure fun y -> y > 0
    x &&& 255
'

check_neg "neg_n4_noncontig_mask" "N4 (non-contiguous mask 1..100 &&& 170)" 'module NegN4
let badNonContig (x: int) : int =
    require (1 <= x && x <= 100)
    ensure fun y -> y > 0
    x &&& 170
'

check_neg "neg_n5_2pow30_ovf" "N5 (overflowing 2^30 scale 10^10 * 2^30)" 'module NegN5
let badScale (x: int) : int =
    require (1 <= x && x <= 10000000000)
    ensure fun y -> y > 0
    x * 1073741824
'

check_neg "neg_n6_div_mul_const_wrap" "N6 (B1: one-sided Star wrap in DivNonZero 1 / (x * 2^32))" 'module NegN6
let badDiv (x: int) : int =
    require (1 <= x && x <= 4294967296)
    1 / (x * 4294967296)
'

check_neg "neg_n7_div_mul_var_wrap" "N7 (B1: two-var Star wrap in DivNonZero 1 / (x * y))" 'module NegN7
let badDiv2 (x: int) (y: int) : int =
    require (1 <= x && x <= 4294967296 && 4294967296 <= y && y <= 4294967296)
    1 / (x * y)
'

check_neg "neg_n8_call_mul_wrap" "N8 (B1: one-sided Star wrap at call-site require)" 'module NegN8
let needPos (a: int) : int =
    require (a > 0)
    a
let badCall (x: int) : int =
    require (1 <= x && x <= 4294967296)
    needPos (x * 4294967296)
'

check_neg "neg_n9_call_add_wrap" "N9 (B2: one-sided Plus wrap at call-site require)" 'module NegN9
let needPos (a: int) : int =
    require (a > 0)
    a
let badAdd (x: int) : int =
    require (1 <= x && x <= 4611686018427387906)
    needPos (x + 4611686018427387902)
'

check_neg "neg_n10_call_sub_wrap" "N10 (B2: one-sided Minus wrap at call-site require)" 'module NegN10
let needNeg (a: int) : int =
    require (a < 0)
    a
let badSub (x: int) : int =
    require (-4611686018427387907 <= x && x <= -1)
    needNeg (x - 4611686018427387902)
'

check_neg "neg_n11_call_add_2var_wrap" "N11 (B2: two-var Plus wrap at call-site require)" 'module NegN11
let needPos (a: int) : int =
    require (a > 0)
    a
let badAdd2 (x: int) (y: int) : int =
    require (1 <= x && x <= 4611686018427387906 && y = 4611686018427387902)
    needPos (x + y)
'

check_neg "neg_n12_divself_lhs_wrap" "N12 (B3: lDivSelf numerator INT64_MAX wrap (INT64_MAX / y) + y)" 'module NegN12
let badDivSelfL (y: int) : int =
    require (2 <= y)
    ensure fun r -> r > 0
    (9223372036854775807 / y) + y
'

check_neg "neg_n13_divself_rhs_wrap" "N13 (B3: rDivSelf numerator INT64_MAX wrap y + (INT64_MAX / y))" 'module NegN13
let badDivSelfR (y: int) : int =
    require (2 <= y)
    ensure fun r -> r > 0
    y + (9223372036854775807 / y)
'

echo "=== Summary: PASS=$PASS FAIL=$FAIL ==="
[ "$FAIL" -eq 0 ]
