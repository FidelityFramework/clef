#!/usr/bin/env bash
# Discriminating Red-to-Green + Red-Team suite for FidelityFramework/clef#264b:
# - P1: Substantive discharged contracts emit occurrence-bound checks[] with satH="SAT", unsatHAndNotC="UNSAT",
#   conjunctCount >= 2, conjunctsNonTautological == conjunctCount, conjunctNotCSat="SAT", site > 0, predSite > 0.
# - P2: Complete owner-qualified pendingByOwner attribution across BOTH public and private functions with exact
#   100% reconciliation: sum(pendingTotal) + summary.pendingUnattributed == summary.obligationsPending.
# - N1: Vacuous premise fault-injection (`require (x > 0 && x < 0)`) rejected with CLEF1002, admissionVerdict="rejected",
#   contractsVacuous >= 1, and checks[] emits satH="UNSAT" / unsatHAndNotC="VACUOUS" (never satH="SAT" for vacuous fn).
# - N2: Reflexive tautology hidden inside conjunction (`ensure fun r -> r > 0 && r = r`) flagged per-conjunct:
#   conjunctCount=2, conjunctsNonTautological=1, conjunctNotCSat="TAUTOLOGICAL".
set -euo pipefail

CLEF_BIN="${1:-${CLEF_BIN:-clef}}"
MODE="${2:-fixed}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
SCRATCH_BASE="${CLEF_TEST_SCRATCH_DIR:-$REPO_ROOT/artifacts/scratch}"
mkdir -p "$SCRATCH_BASE"
WORK_DIR="$(mktemp -d "$SCRATCH_BASE/clef264b-test.XXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

PASS=0
FAIL=0
pass() { echo "  [PASS] $1"; PASS=$((PASS + 1)); }
fail() { echo "  [FAIL] $1"; FAIL=$((FAIL + 1)); }

make_proj() {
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
}

echo "=== Clef #264b dossier non-vacuity & owner-qualified pending suite (CLEF_BIN=$CLEF_BIN, MODE=$MODE) ==="

# 1. P1 + P2 combined fixture (substantive contracts + public & private pending obligations)
P12_SRC='module Clef264bPos

signature
    val addBounded (x: int) (y: int) : int
        require (1 <= x && x <= 100 && 1 <= y && y <= 100)
        ensure fun r -> r >= 2 && r <= 200
    val pubIdx (a: int array) (i: int) : int
end

module Impl =
    let addBounded (x: int) (y: int) : int =
        require (1 <= x && x <= 100 && 1 <= y && y <= 100)
        ensure fun r -> r >= 2 && r <= 200
        x + y

    let privIdx (a: int array) (i: int) : int =
        a.[i]

    let pubIdx (a: int array) (i: int) : int =
        a.[i] + privIdx a i
'

make_proj "p12_pos" "$P12_SRC"
"$CLEF_BIN" compile --check-only --analysis --no-cache --emit-dossier "$WORK_DIR/p12_pos/dossier.json" "$WORK_DIR/p12_pos/Mod.fidproj" >"$WORK_DIR/p12_pos/out.log" 2>&1

if [ "$MODE" = "baseline" ]; then
    python3 - "$WORK_DIR/p12_pos/dossier.json" << 'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert d.get("checks") == [], f"expected empty checks on baseline, got {d.get('checks')}"
assert "pendingByOwner" not in d, "expected no pendingByOwner on baseline"
print("BASELINE_RED_OK")
PY
    if [ $? -eq 0 ]; then
        pass "Baseline RED confirmed: checks=[] and pendingByOwner absent on pre-#264b compiler"
    else
        fail "Baseline RED unexpected state"
    fi
else
    python3 - "$WORK_DIR/p12_pos/dossier.json" << 'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert d["truncation"]["truncated"] is False, f"unexpected truncation: {d['truncation']}"
checks = d["checks"]
assert len(checks) >= 2, f"expected >= 2 non-vacuity checks, got {len(checks)}"
ens = [c for c in checks if c.get("function") == "addBounded" and c.get("kind") == "ensure"]
assert len(ens) == 1, f"expected 1 ensure check for addBounded, got {ens}"
e = ens[0]
assert e["status"] == "discharged", e
assert e["satH"] == "SAT", e
assert e["unsatHAndNotC"] == "UNSAT", e
assert e["conjunctCount"] == 2 and e["conjunctsNonTautological"] == 2 and e["conjunctNotCSat"] == "SAT", e
assert e["site"] > 0 and e["predSite"] > 0, e

pbo = d["pendingByOwner"]
by_fn = {x["function"]: x for x in pbo}
assert "privIdx" in by_fn and by_fn["privIdx"]["visibility"] == "private" and by_fn["privIdx"]["pendingTotal"] >= 1, by_fn
assert "pubIdx" in by_fn and by_fn["pubIdx"]["visibility"] == "public" and by_fn["pubIdx"]["pendingTotal"] >= 1, by_fn
tot_attr = sum(x["pendingTotal"] for x in pbo)
unattr = d["summary"]["pendingUnattributed"]
ob_pend = d["summary"]["obligationsPending"]
assert tot_attr + unattr == ob_pend, f"reconciliation mismatch: {tot_attr} + {unattr} != {ob_pend}"
assert unattr == 0, f"expected 0 unattributed pending obligations, got {unattr}"
print(f"P12_OK checks={len(checks)} pendingReconciled={tot_attr}/{ob_pend}")
PY
    if [ $? -eq 0 ]; then
        pass "P1+P2: occurrence-bound SAT(H)/UNSAT(H/\\!C)/SAT(!C_i) checks and 100% public+private pendingByOwner reconciliation verified"
    else
        fail "P1+P2 dossier check failed"
    fi

    # N1: Vacuous premise fault-injection mutant
    N1_SRC='module Clef264bVac
let badVacuous (x: int) : int =
    require (x > 0 && x < 0)
    ensure fun r -> r > 0
    x
'
    make_proj "n1_vac" "$N1_SRC"
    N1_RC=0
    "$CLEF_BIN" compile --check-only --analysis --no-cache --emit-dossier "$WORK_DIR/n1_vac/dossier.json" "$WORK_DIR/n1_vac/Mod.fidproj" >"$WORK_DIR/n1_vac/out.log" 2>&1 || N1_RC=$?
    if [ "$N1_RC" -ne 0 ] && grep -q "CLEF1002" "$WORK_DIR/n1_vac/out.log"; then
        python3 - "$WORK_DIR/n1_vac/dossier.json" << 'PY'
import json, sys
d = json.load(open(sys.argv[1]))
assert d["admissionVerdict"] == "rejected", d["admissionVerdict"]
assert d["summary"]["contractsVacuous"] >= 1, d["summary"]
bad_checks = [c for c in d["checks"] if c.get("function") == "badVacuous"]
assert len(bad_checks) >= 1, f"expected vacuous check record for badVacuous, got {d['checks']}"
assert all(c["satH"] == "UNSAT" for c in bad_checks), f"vacuous fn emitted SAT(H)=SAT! {bad_checks}"
assert all(c["unsatHAndNotC"] == "VACUOUS" for c in bad_checks), f"vacuous fn did not mark VACUOUS! {bad_checks}"
print(f"N1_VAC_OK checks={bad_checks}")
PY
        if [ $? -eq 0 ]; then
            pass "N1 (vacuous premise): rejected CLEF1002, admissionVerdict=rejected, checks[] marks satH=UNSAT / VACUOUS"
        else
            fail "N1 (vacuous premise): dossier check failed"
        fi
    else
        fail "N1 (vacuous premise): expected CLEF1002 failure, got rc=$N1_RC log=$(cat "$WORK_DIR/n1_vac/out.log")"
    fi

    # N2: Reflexive tautology hidden inside conjunction (`r > 0 && r = r`)
    N2_SRC='module Clef264bTaut
let withTaut (x: int) : int =
    require (x >= 1 && x <= 100)
    ensure fun r -> r > 0 && r = r
    x
'
    make_proj "n2_taut" "$N2_SRC"
    "$CLEF_BIN" compile --check-only --analysis --no-cache --emit-dossier "$WORK_DIR/n2_taut/dossier.json" "$WORK_DIR/n2_taut/Mod.fidproj" >"$WORK_DIR/n2_taut/out.log" 2>&1
    python3 - "$WORK_DIR/n2_taut/dossier.json" << 'PY'
import json, sys
d = json.load(open(sys.argv[1]))
ens = [c for c in d["checks"] if c.get("function") == "withTaut" and c.get("kind") == "ensure"]
assert len(ens) == 1, ens
e = ens[0]
assert e["conjunctCount"] == 2, e
assert e["conjunctsNonTautological"] == 1, e
assert e["conjunctNotCSat"] == "TAUTOLOGICAL", e
print(f"N2_TAUT_OK {e}")
PY
    if [ $? -eq 0 ]; then
        pass "N2 (reflexive conjunct r = r inside conjunction): flagged conjunctNotCSat=TAUTOLOGICAL (1/2 non-tautological)"
    else
        fail "N2 (reflexive conjunct): failed detection"
    fi
fi

echo "=== Summary: PASS=$PASS FAIL=$FAIL ==="
[ "$FAIL" -eq 0 ]
