#!/usr/bin/env bash
# Discriminating regression test for FidelityFramework/clef#257:
# - Strict oracle self-checks: nonexistent symbol rejected AND memref.alloca()-only fn returns 0 for memref.alloc(
# - Positive 1: 1-hop, 2-hop, unknown-arg, and type-annotated `(liveCallee wipe n : int)` dead forwarders do not poison liveCallee
# - Positive 2: 18-hop reverse-ordered live forwarding chain (safe callback) settles with no round cliff
# - Negative A1: unqualified FnRef address-taken forwarder fails closed (memref.alloc( >= 1, memref.dealloc == 0, 0 UAF)
# - Negative A2: module-qualified ModFnRef address-taken forwarder fails closed (memref.alloc( >= 1, memref.dealloc == 0, 0 UAF)
# - Negative B: isolated CExport root (via Farscape --export-bare, uncalled inside Clef) fails closed
# - Negative C: isolated Lambda root forwarding its own callback parameter fails closed
# - Negative D: explicit EntryPoint + top-level `do` startup initializer supplying retaining callback fails closed (B1)
# - Negative E: 18-hop reverse-ordered live forwarding chain (escaping callback) propagates nonzero mask across all 18 hops
# - Negative F: stepped-range `for` operand supplying retaining callback fails closed (B2)
set -euo pipefail

CLEF_BIN="${1:-${CLEF_BIN:-clef}}"
MODE="${2:-fixed}"
FARSCAPE_BIN="${FARSCAPE_BIN:-/home/hhh/repos/Farscape/clef/build/Farscape}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
SCRATCH_BASE="${CLEF_TEST_SCRATCH_DIR:-$REPO_ROOT/artifacts/scratch}"
mkdir -p "$SCRATCH_BASE"
WORK_DIR="$(mktemp -d "$SCRATCH_BASE/clef257-test.XXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

PASS=0
FAIL=0
pass() { echo "  [PASS] $1"; PASS=$((PASS + 1)); }
fail() { echo "  [FAIL] $1"; FAIL=$((FAIL + 1)); }

extract_fn_op_strict() {
    local ir="$1"
    local sym="$2"
    local op="$3"
    if [ ! -s "$ir" ]; then
        echo "MISSING_IR" >&2
        return 1
    fi
    local def_cnt
    def_cnt="$(grep -cE "^[[:space:]]*func\.func[[:space:]].*@${sym}\(" "$ir" || true)"
    if [ "$def_cnt" -ne 1 ]; then
        echo "BAD_DEF_COUNT_${def_cnt}_FOR_${sym}" >&2
        return 1
    fi
    local body
    body="$(awk -v needle="@${sym}(" 'index($0, "func.func ") > 0 && index($0, needle) > 0 { p=1 } p { print } p && /^  }/ { exit }' "$ir")"
    if [ -z "$body" ]; then
        echo "EMPTY_BODY_FOR_${sym}" >&2
        return 1
    fi
    printf '%s\n' "$body" | grep -cE "$op" || true
}

build_case() {
    local name="$1"
    local clef_src="$2"
    local entry_sym="$3"
    local dir="$WORK_DIR/$name"
    mkdir -p "$dir"
    printf '%s\n' "$clef_src" > "$dir/Mod.clef"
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
    "$CLEF_BIN" compile --no-cache --emit-ir "$dir/Mod.fidproj" -o "$dir/${name}.mlir" >/dev/null
    "$CLEF_BIN" compile --static --no-cache "$dir/Mod.fidproj" -o "$dir/lib${name}.a" >/dev/null
    cat > "$dir/driver.c" <<EOF
#include <stdio.h>
extern long ${entry_sym}(void);
int main(void) {
    long r = ${entry_sym}();
    if (r != 0) {
        fprintf(stderr, "FAIL: ${entry_sym} returned %ld\n", r);
        return 1;
    }
    return 0;
}
EOF
    cc -std=c11 -Wall -Wextra -Werror -g -O1 -fsanitize=address "$dir/driver.c" "$dir/lib${name}.a" -o "$dir/driver" -lm
}

# 0 & 1. Positive control 1 (1-hop, 2-hop, unknown-arg, and type-annotated dead forwarders) + strict oracle self-checks
POS_SRC='module Clef257Pos

let wipeSafe (buf: int array) : unit =
    let mutable i = 0
    while i < buf.Length do
        buf.[i] <- 0
        i <- i + 1

let stackOnlyAlloca () : int =
    let s : int array = Array.zeroCreate 8
    s.[0] <- 11
    s.[0]

let liveCallee (wipe: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        let tmp : int array = Array.zeroCreate n
        let mutable i = 0
        while i < n do
            tmp.[i] <- i + 7
            i <- i + 1
        let s = tmp.[0] + tmp.[n - 1]
        wipe tmp
        s

let deadHelper1Hop (wipe: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        let ownBuf : int array = Array.zeroCreate n
        ownBuf.[0] <- liveCallee wipe n
        let r = ownBuf.[0]
        wipe ownBuf
        r

let deadMid2Hop (wipe: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        let midBuf : int array = Array.zeroCreate n
        midBuf.[0] <- liveCallee wipe n
        let r = midBuf.[0]
        wipe midBuf
        r

let deadOuter2Hop (wipe: int array -> unit) (n: int) : int =
    deadMid2Hop wipe n

let deadUnknownArg (wipe: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        let chosen = if n > 10 then wipe else wipeSafe
        liveCallee chosen n

let deadAnnotated (wipe: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        (liveCallee wipe n : int)

let runPos () : int =
    let mutable acc = stackOnlyAlloca ()
    let mutable k = 0
    while k < 40 do
        acc <- acc + liveCallee wipeSafe (32 + (k &&& 7))
        k <- k + 1
    if acc > 0 then 0 else 1'

build_case pos "$POS_SRC" clef_runPos
POS_IR="$WORK_DIR/pos/pos.mlir"
LIVE_ALLOCS="$(extract_fn_op_strict "$POS_IR" clef_liveCallee 'memref\.alloc\(')"
LIVE_DEALLOCS="$(extract_fn_op_strict "$POS_IR" clef_liveCallee 'memref\.dealloc[[:space:]]')"
DEAD1_ALLOCS="$(extract_fn_op_strict "$POS_IR" clef_deadHelper1Hop 'memref\.alloc\(')"
DEAD1_DEALLOCS="$(extract_fn_op_strict "$POS_IR" clef_deadHelper1Hop 'memref\.dealloc[[:space:]]')"
DEAD2_ALLOCS="$(extract_fn_op_strict "$POS_IR" clef_deadMid2Hop 'memref\.alloc\(')"
DEAD2_DEALLOCS="$(extract_fn_op_strict "$POS_IR" clef_deadMid2Hop 'memref\.dealloc[[:space:]]')"
ST_ALLOCA="$(extract_fn_op_strict "$POS_IR" clef_stackOnlyAlloca 'memref\.alloca\(')"
ST_HEAP="$(extract_fn_op_strict "$POS_IR" clef_stackOnlyAlloca 'memref\.alloc\(')"
SENTINEL_RC=0
extract_fn_op_strict "$POS_IR" clef_nonexistent_sentinel 'memref\.dealloc[[:space:]]' >/dev/null 2>&1 || SENTINEL_RC=$?
echo "  [INFO] mode=$MODE live=${LIVE_DEALLOCS}/${LIVE_ALLOCS} dead1=${DEAD1_DEALLOCS}/${DEAD1_ALLOCS} dead2=${DEAD2_DEALLOCS}/${DEAD2_ALLOCS} stack_alloca=${ST_ALLOCA} stack_heap=${ST_HEAP} sentinel_rc=$SENTINEL_RC"

if [ "$SENTINEL_RC" -ne 0 ] && [ "$ST_ALLOCA" -ge 1 ] && [ "$ST_HEAP" = "0" ]; then
    pass "Strict oracle self-checks: nonexistent symbol rejected (rc=$SENTINEL_RC) and alloca-only fn excluded from memref.alloc( (alloca=${ST_ALLOCA}, heap=${ST_HEAP})"
else
    fail "Strict oracle self-checks failed (sentinel_rc=$SENTINEL_RC, alloca=$ST_ALLOCA, heap=$ST_HEAP)"
fi

if [ "$MODE" = "baseline" ]; then
    LSAN_LOG="$WORK_DIR/pos/lsan.err"
    DRIVER_RC=0
    ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 "$WORK_DIR/pos/driver" >/dev/null 2>"$LSAN_LOG" || DRIVER_RC=$?
    if [ "$LIVE_ALLOCS" -ge 1 ] && [ "$LIVE_DEALLOCS" = "0" ] && [ "$DRIVER_RC" -ne 0 ] && grep -q "ERROR: LeakSanitizer: detected memory leaks" "$LSAN_LOG"; then
        pass "Baseline RED confirmed: uncalled forwarding helper poisoned liveCallee (deallocs=0/${LIVE_ALLOCS}, exact LeakSanitizer leak diagnostic)"
    else
        fail "Baseline did not reproduce #257 bug (deallocs=${LIVE_DEALLOCS}/${LIVE_ALLOCS}, rc=$DRIVER_RC)"
    fi
    echo "=== Baseline Summary: $PASS passed, $FAIL failed ==="
    [ "$FAIL" -eq 0 ]
    exit 0
fi

if [ "$LIVE_ALLOCS" -ge 1 ] && [ "$LIVE_DEALLOCS" -ge 1 ] \
   && [ "$DEAD1_ALLOCS" -ge 1 ] && [ "$DEAD1_DEALLOCS" = "0" ] \
   && [ "$DEAD2_ALLOCS" -ge 1 ] && [ "$DEAD2_DEALLOCS" = "0" ] \
   && ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 "$WORK_DIR/pos/driver"; then
    pass "Positive 1 (1-hop, 2-hop, unknown-arg, type-annotated dead helpers): liveCallee reclaims (${LIVE_DEALLOCS}/${LIVE_ALLOCS}, ASan+LSan 0 bytes leaked), dead helpers fail closed (dead1=${DEAD1_DEALLOCS}/${DEAD1_ALLOCS}, dead2=${DEAD2_DEALLOCS}/${DEAD2_ALLOCS})"
else
    fail "Positive 1 failed (live=${LIVE_DEALLOCS}/${LIVE_ALLOCS}, dead1=${DEAD1_DEALLOCS}/${DEAD1_ALLOCS}, dead2=${DEAD2_DEALLOCS}/${DEAD2_ALLOCS})"
fi

# 2. Positive control 2: 18-hop reverse-ordered live forwarding chain (safe callback)
CHAIN_SRC='module Clef257Chain

let wipeSafe (buf: int array) : unit =
    let mutable i = 0
    while i < buf.Length do
        buf.[i] <- 0
        i <- i + 1

let chainCallee (wipe: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        let tmp : int array = Array.zeroCreate n
        tmp.[0] <- 19
        let v = tmp.[0]
        wipe tmp
        v

let hop01 (w: int array -> unit) (n: int) : int = chainCallee w n
let hop02 (w: int array -> unit) (n: int) : int = hop01 w n
let hop03 (w: int array -> unit) (n: int) : int = hop02 w n
let hop04 (w: int array -> unit) (n: int) : int = hop03 w n
let hop05 (w: int array -> unit) (n: int) : int = hop04 w n
let hop06 (w: int array -> unit) (n: int) : int = hop05 w n
let hop07 (w: int array -> unit) (n: int) : int = hop06 w n
let hop08 (w: int array -> unit) (n: int) : int = hop07 w n
let hop09 (w: int array -> unit) (n: int) : int = hop08 w n
let hop10 (w: int array -> unit) (n: int) : int = hop09 w n
let hop11 (w: int array -> unit) (n: int) : int = hop10 w n
let hop12 (w: int array -> unit) (n: int) : int = hop11 w n
let hop13 (w: int array -> unit) (n: int) : int = hop12 w n
let hop14 (w: int array -> unit) (n: int) : int = hop13 w n
let hop15 (w: int array -> unit) (n: int) : int = hop14 w n
let hop16 (w: int array -> unit) (n: int) : int = hop15 w n
let hop17 (w: int array -> unit) (n: int) : int = hop16 w n
let hop18 (w: int array -> unit) (n: int) : int = hop17 w n

let runChain () : int =
    let mutable acc = 0
    let mutable k = 0
    while k < 20 do
        acc <- acc + hop18 wipeSafe (16 + (k &&& 3))
        k <- k + 1
    if acc = 380 then 0 else 1'

build_case chain "$CHAIN_SRC" clef_runChain
CH_ALLOCS="$(extract_fn_op_strict "$WORK_DIR/chain/chain.mlir" clef_chainCallee 'memref\.alloc\(')"
CH_DEALLOCS="$(extract_fn_op_strict "$WORK_DIR/chain/chain.mlir" clef_chainCallee 'memref\.dealloc[[:space:]]')"
if [ "$CH_ALLOCS" -ge 1 ] && [ "$CH_DEALLOCS" -ge 1 ] && ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 "$WORK_DIR/chain/driver"; then
    pass "Positive 2 (18-hop reverse-ordered safe chain): chainCallee reclaims (${CH_DEALLOCS}/${CH_ALLOCS}, ASan+LSan 0 bytes leaked)"
else
    fail "Positive 2 failed (chain=${CH_DEALLOCS}/${CH_ALLOCS})"
fi

# 3. Negative control A1: unqualified FnRef address-taken forwarder (0 direct calls)
NEG_ADDR_SRC='module Clef257NegAddr

let retained : int array array = Array.create 2 (Array.zeroCreate 0)

let wipeSafe (buf: int array) : unit =
    if buf.Length > 0 then buf.[0] <- 0

let storeBuf (buf: int array) : unit =
    if retained.Length > 0 then retained.[0] <- buf

let calleeUnderAddr (cb: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        let tmp : int array = Array.zeroCreate n
        tmp.[0] <- 91
        cb tmp
        tmp.Length

let addrCaller (cb: int array -> unit) (n: int) : int =
    calleeUnderAddr cb n

let callIndirect (f: (int array -> unit) -> int -> int) (cb: int array -> unit) (n: int) : int =
    f cb n

let runNegAddr () : int =
    let a = calleeUnderAddr wipeSafe 8
    let b = callIndirect addrCaller storeBuf 8
    let r0 = if retained.Length > 0 then retained.[0] else Array.zeroCreate 0
    let v = if r0.Length > 0 then r0.[0] else -1
    if a = 8 && b = 8 && v = 91 then 0 else 1'

build_case neg_addr "$NEG_ADDR_SRC" clef_runNegAddr
NA_ALLOCS="$(extract_fn_op_strict "$WORK_DIR/neg_addr/neg_addr.mlir" clef_calleeUnderAddr 'memref\.alloc\(')"
NA_DEALLOCS="$(extract_fn_op_strict "$WORK_DIR/neg_addr/neg_addr.mlir" clef_calleeUnderAddr 'memref\.dealloc[[:space:]]')"
if [ "$NA_ALLOCS" -ge 1 ] && [ "$NA_DEALLOCS" = "0" ] && ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 "$WORK_DIR/neg_addr/driver"; then
    pass "Negative A1 (unqualified FnRef address-taken forwarder): calleeUnderAddr fails closed (${NA_DEALLOCS}/${NA_ALLOCS}, ASan zero UAF)"
else
    fail "Negative A1 failed (${NA_DEALLOCS}/${NA_ALLOCS})"
fi

# 4. Negative control A2: module-qualified ModFnRef address-taken forwarder (0 direct calls)
MOD_DIR="$WORK_DIR/neg_modfnref"
mkdir -p "$MOD_DIR"
cat > "$MOD_DIR/Sub.clef" <<'EOF'
module Sub

let calleeUnderModFnRef (cb: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        let tmp : int array = Array.zeroCreate n
        tmp.[0] <- 83
        cb tmp
        tmp.Length

let qualFwd (cb: int array -> unit) (n: int) : int =
    calleeUnderModFnRef cb n
EOF
cat > "$MOD_DIR/Main.clef" <<'EOF'
module Main

let retained : int array array = Array.create 2 (Array.zeroCreate 0)

let wipeSafe (buf: int array) : unit =
    if buf.Length > 0 then buf.[0] <- 0

let storeBuf (buf: int array) : unit =
    if retained.Length > 0 then retained.[0] <- buf

let callIndirect (f: (int array -> unit) -> int -> int) (cb: int array -> unit) (n: int) : int =
    f cb n

let runNegModFnRef () : int =
    let a = Sub.calleeUnderModFnRef wipeSafe 8
    let b = callIndirect Sub.qualFwd storeBuf 8
    let r0 = if retained.Length > 0 then retained.[0] else Array.zeroCreate 0
    let v = if r0.Length > 0 then r0.[0] else -1
    if a = 8 && b = 8 && v = 83 then 0 else 1
EOF
cat > "$MOD_DIR/Mod.fidproj" <<'EOF'
[package]
name = "neg_modfnref"
version = "0.1.0"
[compilation]
target = "cpu"
[build]
sources = ["Sub.clef", "Main.clef"]
output = "libneg_modfnref.a"
output_kind = "library"
EOF
"$CLEF_BIN" compile --no-cache --emit-ir "$MOD_DIR/Mod.fidproj" -o "$MOD_DIR/neg_modfnref.mlir" >/dev/null
"$CLEF_BIN" compile --static --no-cache "$MOD_DIR/Mod.fidproj" -o "$MOD_DIR/libneg_modfnref.a" >/dev/null
MOD_SYM="$(grep -oE '@clef(_m[0-9]+)?_calleeUnderModFnRef\(' "$MOD_DIR/neg_modfnref.mlir" | head -n 1 | tr -d '@(')"
RUN_MOD_SYM="$(grep -oE '@clef(_m[0-9]+)?_runNegModFnRef\(' "$MOD_DIR/neg_modfnref.mlir" | head -n 1 | tr -d '@(')"
cat > "$MOD_DIR/driver.c" <<EOF
#include <stdio.h>
extern long ${RUN_MOD_SYM}(void);
int main(void) {
    long r = ${RUN_MOD_SYM}();
    if (r != 0) {
        fprintf(stderr, "FAIL: ${RUN_MOD_SYM} returned %ld\n", r);
        return 1;
    }
    return 0;
}
EOF
cc -std=c11 -Wall -Wextra -Werror -g -O1 -fsanitize=address "$MOD_DIR/driver.c" "$MOD_DIR/libneg_modfnref.a" -o "$MOD_DIR/driver" -lm
NM_ALLOCS="$(extract_fn_op_strict "$MOD_DIR/neg_modfnref.mlir" "$MOD_SYM" 'memref\.alloc\(')"
NM_DEALLOCS="$(extract_fn_op_strict "$MOD_DIR/neg_modfnref.mlir" "$MOD_SYM" 'memref\.dealloc[[:space:]]')"
if [ "$NM_ALLOCS" -ge 1 ] && [ "$NM_DEALLOCS" = "0" ] && ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 "$MOD_DIR/driver"; then
    pass "Negative A2 (module-qualified ModFnRef address-taken forwarder): ${MOD_SYM} fails closed (${NM_DEALLOCS}/${NM_ALLOCS}, ASan zero UAF)"
else
    fail "Negative A2 failed (${MOD_SYM}: ${NM_DEALLOCS}/${NM_ALLOCS})"
fi

# 5. Negative control B: isolated CExport root (via Farscape --export-bare, uncalled inside Clef)
if [ -x "$FARSCAPE_BIN" ]; then
    CEXP_DIR="$WORK_DIR/neg_cexp"
    mkdir -p "$CEXP_DIR"
    cat > "$CEXP_DIR/cexp.h" <<'EOF'
long clef257_safe_entry(long n);
long clef257_escape_entry(long n);
EOF
    cat > "$CEXP_DIR/cexp.toml" <<EOF
[library]
module = "CexpStub"
name = "cexpstub"
target = "x86_64-unknown-linux-gnu"
headers = ["cexp.h"]
include_dirs = ["$CEXP_DIR"]
emit_handles = false
functions = ["clef257_safe_entry", "clef257_escape_entry"]
EOF
    "$FARSCAPE_BIN" export "$CEXP_DIR/cexp.toml" --out "$CEXP_DIR/CexpStub.clef" --bare-out "$CEXP_DIR/cexp.fbare" --impl-module Clef257NegCexp >/dev/null
    cat > "$CEXP_DIR/Mod.clef" <<'EOF'
module Clef257NegCexp

let retained : int array array = Array.create 2 (Array.zeroCreate 0)

let wipeSafe (buf: int array) : unit =
    if buf.Length > 0 then buf.[0] <- 0

let storeBuf (buf: int array) : unit =
    if retained.Length > 0 then retained.[0] <- buf

let calleeUnderCexp (cb: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        let tmp : int array = Array.zeroCreate n
        tmp.[0] <- 55
        cb tmp
        tmp.Length

let clef257_safe_entry (n: int) : int =
    let a = calleeUnderCexp wipeSafe n
    if a = n then 0 else 1

let clef257_escape_entry (n: int) : int =
    let b = calleeUnderCexp storeBuf n
    let r0 = if retained.Length > 0 then retained.[0] else Array.zeroCreate 0
    let v = if r0.Length > 0 then r0.[0] else -1
    if b = n && v = 55 then 0 else 1
EOF
    cat > "$CEXP_DIR/Mod.fidproj" <<'EOF'
[package]
name = "neg_cexp"
version = "0.1.0"
[compilation]
target = "cpu"
[build]
sources = ["Mod.clef"]
output = "libneg_cexp.a"
output_kind = "library"
EOF
    "$CLEF_BIN" compile --no-cache --emit-ir --export-bare "$CEXP_DIR/cexp.fbare" "$CEXP_DIR/Mod.fidproj" -o "$CEXP_DIR/neg_cexp.mlir" >/dev/null
    "$CLEF_BIN" compile --static --no-cache --export-bare "$CEXP_DIR/cexp.fbare" "$CEXP_DIR/Mod.fidproj" -o "$CEXP_DIR/libneg_cexp.a" >/dev/null
    cat > "$CEXP_DIR/driver.c" <<'EOF'
#include <stdio.h>
extern long clef257_safe_entry(long n);
extern long clef257_escape_entry(long n);
int main(void) {
    if (clef257_safe_entry(8) != 0) return 1;
    if (clef257_escape_entry(8) != 0) return 2;
    return 0;
}
EOF
    cc -std=c11 -Wall -Wextra -Werror -g -O1 -fsanitize=address "$CEXP_DIR/driver.c" "$CEXP_DIR/libneg_cexp.a" -o "$CEXP_DIR/driver" -lm
    NC_ALLOCS="$(extract_fn_op_strict "$CEXP_DIR/neg_cexp.mlir" clef_calleeUnderCexp 'memref\.alloc\(')"
    NC_DEALLOCS="$(extract_fn_op_strict "$CEXP_DIR/neg_cexp.mlir" clef_calleeUnderCexp 'memref\.dealloc[[:space:]]')"
    if [ "$NC_ALLOCS" -ge 1 ] && [ "$NC_DEALLOCS" = "0" ] && ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 "$CEXP_DIR/driver"; then
        pass "Negative B (isolated CExport root via --export-bare, uncalled inside Clef): calleeUnderCexp fails closed (${NC_DEALLOCS}/${NC_ALLOCS}, ASan zero UAF)"
    else
        fail "Negative B failed (${NC_DEALLOCS}/${NC_ALLOCS})"
    fi
else
    fail "Negative B skipped: FARSCAPE_BIN not found at $FARSCAPE_BIN"
fi

# 6. Negative control C: isolated Lambda root forwarding its own callback parameter directly
NEG_LAM_SRC='module Clef257NegLam

let retained : int array array = Array.create 2 (Array.zeroCreate 0)

let wipeSafe (buf: int array) : unit =
    if buf.Length > 0 then buf.[0] <- 0

let storeBuf (buf: int array) : unit =
    if retained.Length > 0 then retained.[0] <- buf

let calleeUnderLam (cb: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        let tmp : int array = Array.zeroCreate n
        tmp.[0] <- 73
        cb tmp
        tmp.Length

let applyHo (f: (int array -> unit) -> int -> int) (cb: int array -> unit) (n: int) : int =
    f cb n

let runNegLam () : int =
    let a = calleeUnderLam wipeSafe 8
    let b = applyHo (fun cb n -> calleeUnderLam cb n) storeBuf 8
    let r0 = if retained.Length > 0 then retained.[0] else Array.zeroCreate 0
    let v = if r0.Length > 0 then r0.[0] else -1
    if a = 8 && b = 8 && v = 73 then 0 else 1'

build_case neg_lam "$NEG_LAM_SRC" clef_runNegLam
NL_ALLOCS="$(extract_fn_op_strict "$WORK_DIR/neg_lam/neg_lam.mlir" clef_calleeUnderLam 'memref\.alloc\(')"
NL_DEALLOCS="$(extract_fn_op_strict "$WORK_DIR/neg_lam/neg_lam.mlir" clef_calleeUnderLam 'memref\.dealloc[[:space:]]')"
if [ "$NL_ALLOCS" -ge 1 ] && [ "$NL_DEALLOCS" = "0" ] && ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 "$WORK_DIR/neg_lam/driver"; then
    pass "Negative C (isolated Lambda root forwarding callback param): calleeUnderLam fails closed (${NL_DEALLOCS}/${NL_ALLOCS}, ASan zero UAF)"
else
    fail "Negative C failed (${NL_DEALLOCS}/${NL_ALLOCS})"
fi

# 7. Negative control D: explicit EntryPoint + top-level `do` startup initializer supplying retaining callback (B1)
START_DIR="$WORK_DIR/neg_startup"
mkdir -p "$START_DIR"
cat > "$START_DIR/Mod.clef" <<'EOF'
module Clef257NegStartup

let retained : int array array = Array.create 2 (Array.zeroCreate 0)

let wipeSafe (buf: int array) : unit =
    if buf.Length > 0 then buf.[0] <- 0

let storeBuf (buf: int array) : unit =
    if retained.Length > 0 then retained.[0] <- buf

let calleeUnderStartup (cb: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        let tmp : int array = Array.zeroCreate n
        tmp.[0] <- 61
        cb tmp
        tmp.Length

do
    let _ = calleeUnderStartup storeBuf 8
    ()

[<EntryPoint>]
let main (_args: string array) : int =
    let a = calleeUnderStartup wipeSafe 8
    let r0 = if retained.Length > 0 then retained.[0] else Array.zeroCreate 0
    let v = if r0.Length > 0 then r0.[0] else -1
    if a = 8 && v = 61 then 0 else 1
EOF
cat > "$START_DIR/Mod.fidproj" <<'EOF'
[package]
name = "neg_startup"
version = "0.1.0"
[compilation]
target = "cpu"
[build]
sources = ["Mod.clef"]
output = "neg_startup"
EOF
"$CLEF_BIN" compile --no-cache --emit-ir "$START_DIR/Mod.fidproj" -o "$START_DIR/neg_startup.mlir" >/dev/null
"$CLEF_BIN" compile --no-cache "$START_DIR/Mod.fidproj" -o "$START_DIR/neg_startup" >/dev/null
NS_ALLOCS="$(extract_fn_op_strict "$START_DIR/neg_startup.mlir" clef_calleeUnderStartup 'memref\.alloc\(')"
NS_DEALLOCS="$(extract_fn_op_strict "$START_DIR/neg_startup.mlir" clef_calleeUnderStartup 'memref\.dealloc[[:space:]]')"
if [ "$NS_ALLOCS" -ge 1 ] && [ "$NS_DEALLOCS" = "0" ] && "$START_DIR/neg_startup"; then
    pass "Negative D (explicit EntryPoint + active top-level do startup root): calleeUnderStartup fails closed (${NS_DEALLOCS}/${NS_ALLOCS}, native exit 0)"
else
    fail "Negative D failed (${NS_DEALLOCS}/${NS_ALLOCS})"
fi

# 8. Negative control E: 18-hop reverse-ordered live forwarding chain (escaping callback)
CHAIN_NEG_SRC='module Clef257ChainNeg

let retained : int array array = Array.create 2 (Array.zeroCreate 0)

let wipeSafe (buf: int array) : unit =
    if buf.Length > 0 then buf.[0] <- 0

let storeBuf (buf: int array) : unit =
    if retained.Length > 0 then retained.[0] <- buf

let chainEscCallee (cb: int array -> unit) (n: int) : int =
    if n <= 0 then 0
    else
        let tmp : int array = Array.zeroCreate n
        tmp.[0] <- 47
        cb tmp
        tmp.Length

let hop01 (w: int array -> unit) (n: int) : int = chainEscCallee w n
let hop02 (w: int array -> unit) (n: int) : int = hop01 w n
let hop03 (w: int array -> unit) (n: int) : int = hop02 w n
let hop04 (w: int array -> unit) (n: int) : int = hop03 w n
let hop05 (w: int array -> unit) (n: int) : int = hop04 w n
let hop06 (w: int array -> unit) (n: int) : int = hop05 w n
let hop07 (w: int array -> unit) (n: int) : int = hop06 w n
let hop08 (w: int array -> unit) (n: int) : int = hop07 w n
let hop09 (w: int array -> unit) (n: int) : int = hop08 w n
let hop10 (w: int array -> unit) (n: int) : int = hop09 w n
let hop11 (w: int array -> unit) (n: int) : int = hop10 w n
let hop12 (w: int array -> unit) (n: int) : int = hop11 w n
let hop13 (w: int array -> unit) (n: int) : int = hop12 w n
let hop14 (w: int array -> unit) (n: int) : int = hop13 w n
let hop15 (w: int array -> unit) (n: int) : int = hop14 w n
let hop16 (w: int array -> unit) (n: int) : int = hop15 w n
let hop17 (w: int array -> unit) (n: int) : int = hop16 w n
let hop18 (w: int array -> unit) (n: int) : int = hop17 w n

let runChainNeg () : int =
    let a = chainEscCallee wipeSafe 8
    let b = hop18 storeBuf 8
    let r0 = if retained.Length > 0 then retained.[0] else Array.zeroCreate 0
    let v = if r0.Length > 0 then r0.[0] else -1
    if a = 8 && b = 8 && v = 47 then 0 else 1'

build_case chain_neg "$CHAIN_NEG_SRC" clef_runChainNeg
CN_ALLOCS="$(extract_fn_op_strict "$WORK_DIR/chain_neg/chain_neg.mlir" clef_chainEscCallee 'memref\.alloc\(')"
CN_DEALLOCS="$(extract_fn_op_strict "$WORK_DIR/chain_neg/chain_neg.mlir" clef_chainEscCallee 'memref\.dealloc[[:space:]]')"
if [ "$CN_ALLOCS" -ge 1 ] && [ "$CN_DEALLOCS" = "0" ] && ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 "$WORK_DIR/chain_neg/driver"; then
    pass "Negative E (18-hop reverse-ordered escaping chain): chainEscCallee fails closed (${CN_DEALLOCS}/${CN_ALLOCS}, ASan zero UAF)"
else
    fail "Negative E failed (${CN_DEALLOCS}/${CN_ALLOCS})"
fi

# 9. Negative control F: stepped-range `for` operand supplying retaining callback (B2)
STEP_SRC='module Clef257NegStep

let retained : int array array = Array.create 2 (Array.zeroCreate 0)

let wipeSafe (buf: int array) : unit =
    if buf.Length > 0 then buf.[0] <- 0

let storeBuf (buf: int array) : unit =
    if retained.Length > 0 then retained.[0] <- buf

let calleeUnderStep (cb: int array -> unit) (n: int) : int =
    require (n > 0)
    ensure fun r -> r > 0
    let tmp : int array = Array.zeroCreate n
    tmp.[0] <- 37
    cb tmp
    n

let runNegStep () : int =
    let a = calleeUnderStep wipeSafe 8
    let mutable acc = 0
    for i in 0 .. (calleeUnderStep storeBuf 8) .. 16 do
        acc <- acc + i
    let r0 = if retained.Length > 0 then retained.[0] else Array.zeroCreate 0
    let v = if r0.Length > 0 then r0.[0] else -1
    if a = 8 && acc >= 0 && v = 37 then 0 else 1'

build_case neg_step "$STEP_SRC" clef_runNegStep
STN_ALLOCS="$(extract_fn_op_strict "$WORK_DIR/neg_step/neg_step.mlir" clef_calleeUnderStep 'memref\.alloc\(')"
STN_DEALLOCS="$(extract_fn_op_strict "$WORK_DIR/neg_step/neg_step.mlir" clef_calleeUnderStep 'memref\.dealloc[[:space:]]')"
if [ "$STN_ALLOCS" -ge 1 ] && [ "$STN_DEALLOCS" = "0" ] && ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 "$WORK_DIR/neg_step/driver"; then
    pass "Negative F (stepped-range for operand retaining callback): calleeUnderStep fails closed (${STN_DEALLOCS}/${STN_ALLOCS}, ASan zero UAF)"
else
    fail "Negative F failed (${STN_DEALLOCS}/${STN_ALLOCS})"
fi

echo "=== #257 Verification Summary: $PASS passed, $FAIL failed ==="
[ "$FAIL" -eq 0 ]
