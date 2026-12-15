#!/usr/bin/env bash
# Reproducible MLIR + native runtime verification for clef#242 (BAV_11).
set -euo pipefail

CLEF_EXE="${1:-/home/hhh/repos/Composer/.artifacts/clef}"
SRC="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/BAV_11_ViewBorrowEscapeAndStackPlacement.clef"
TMPD=$(mktemp -d)
trap 'rm -rf "$TMPD"' EXIT

"$CLEF_EXE" compile "$SRC" --emit-ir --no-cache -o "$TMPD/bav11.mlir"
"$CLEF_EXE" compile "$SRC" --no-cache -o "$TMPD/bav11"
"$TMPD/bav11" | grep -qx "BAV_11_OK"

check_fn() {
    local fn="$1"
    local exp_arr_alloca="$2"
    local exp_alloc="$3"
    local exp_dealloc="$4"
    local exp_scope="${5:-any}"
    local body
    body=$(awk -v f="@${fn}(" 'index($0, f) > 0 {p=1} p {print} p && /^  \}$/ {exit}' "$TMPD/bav11.mlir")
    if [ -z "$body" ]; then
        echo "MISSING_FUNCTION: $fn"
        return 1
    fi
    local ca cm cd cs
    ca=$(echo "$body" | grep -cE "memref\.alloca\(\) : memref<([2-9]|[1-9][0-9]+)xi(8|16|32|64)>" || true)
    cm=$(echo "$body" | grep -c "memref\.alloc(" || true)
    cd=$(echo "$body" | grep -c "memref\.dealloc" || true)
    cs=$(echo "$body" | grep -cE "memref\.alloca_scope\b.*\{$" || true)
    echo "$fn: arr_alloca=$ca alloc=$cm dealloc=$cd alloca_scope_open=$cs (expected: arr_alloca=$exp_arr_alloca alloc=$exp_alloc dealloc=$exp_dealloc scope=$exp_scope)"
    [ "$ca" -eq "$exp_arr_alloca" ] && [ "$cm" -eq "$exp_alloc" ] && [ "$cd" -eq "$exp_dealloc" ] || return 1
    if [ "$exp_scope" != "any" ]; then
        [ "$cs" -ge "$exp_scope" ] || return 1
        echo "$body" | awk '
            BEGIN { depth = 0; in_scope = 0; scope_depth = -1; saw_alloca = 0; ok = 1 }
            {
                line = $0
                if (line ~ /memref\.alloca_scope([[:space:]]|$).*\{$/) {
                    if (!in_scope) { in_scope = 1; scope_depth = depth }
                }
                if (line ~ /memref\.alloca\(\) : memref<([2-9]|[1-9][0-9]+)xi(8|16|32|64)>/) {
                    saw_alloca++
                    if (!in_scope) ok = 0
                }
                tmp = line; n_open = gsub(/\{/, "{", tmp)
                tmp = line; n_close = gsub(/\}/, "}", tmp)
                depth += n_open - n_close
                if (in_scope && depth <= scope_depth) { in_scope = 0; scope_depth = -1 }
            }
            END { exit (ok && saw_alloca > 0 && !in_scope) ? 0 : 1 }
        ' || return 1
    fi
}

# 12 Positive controls: non-escaping stack promotion (incl. 1B DU stride, depth-8 borrow, scoped deep loop) & dynamic/oversized scope-exit dealloc
check_fn clef_posDirectViewStack         1 0 0
check_fn clef_posLocalLetViewStack       1 0 0
check_fn clef_posParamBorrowStack        1 0 0
check_fn clef_posDynamicViewDealloc      0 1 1
check_fn clef_posOversizedLocalViewDealloc 0 1 1
check_fn clef_posViewToArrayStack        1 1 0
check_fn clef_posAnonViewArgStack        1 0 0
check_fn clef_posTagOnlyDu2048Stack      1 0 0
check_fn clef_posDepth8BorrowStack       1 0 0
check_fn clef_posDeepLoopChainDepth22Scoped 1 0 0 1
check_fn clef_posSeqForDynamicLetDealloc 0 2 1
check_fn clef_posNestedParamBorrowInWhileBinop 1 0 0

# 41 Fail-closed negative & loop-reclamation controls
check_fn clef_negReturnDirectView        0 1 0
check_fn clef_negReturnLocalViewChain    0 1 0
check_fn clef_negStoreViewInRecord       0 2 0
check_fn clef_negStoreViewInTuple        0 2 0
check_fn clef_negStoreViewInDu           0 2 0
check_fn clef_negStoreViewInArray        0 1 0
check_fn clef_negMatchReturnView         0 1 0
check_fn clef_negEscapingCalleeView      0 1 0
check_fn clef_negTransitiveEscapingCallee 0 1 0
check_fn clef_negSelfRecSwapConstView    0 1 0
check_fn clef_negSelfRecSwapDynView      0 1 0
check_fn clef_negSelfRecBorrowSliceView  0 1 0
check_fn clef_negSelfRecSwapConstArr     0 1 0
check_fn clef_negSelfRecSwapDynArr       0 1 0
check_fn clef_negMutualRecSwapView       0 1 0
check_fn clef_negShadowedView            0 1 0
check_fn clef_negMatchBinderShadowView   0 1 0
check_fn clef_negForBinderShadowView     0 1 0
check_fn clef_negTupleBinderShadowView   0 2 0
check_fn clef_negMutableView             0 1 0
check_fn clef_negLambdaCaptureView       0 2 0
check_fn clef_negBranchReturnView        0 1 0
check_fn clef_negSecondViewEscapes       0 1 0
check_fn clef_negAnonViewArgEscape       0 1 0
check_fn clef_negDepth9BorrowHeap        0 1 0
check_fn clef_negWhileCondAnonViewNoAlloca 0 1 0
check_fn clef_negWhileCondLetViewNoAlloca 0 1 1
check_fn clef_negWhileCondDynDirectArrDealloc 0 1 1
check_fn clef_negLoopIndexAnonViewNoAlloca 0 1 0
check_fn clef_negLoopAssignIdxAnonViewNoAlloca 0 1 0
check_fn clef_negLoopForBoundAnonViewNoAlloca 0 1 0
check_fn clef_negArrCompForRangeAnonNoAlloca 0 2 1
check_fn clef_negArrCompForInAnonNoAlloca 0 2 1
check_fn clef_negDeepLoopChainDepth23NoAlloca 0 1 0
check_fn clef_negSeqForAnonViewNoAlloca  0 2 0
check_fn clef_negWhileCondNestedBinopLetDealloc 0 1 1
check_fn clef_negDirectDepth9BorrowHeap  0 1 0
check_fn clef_negArrCompBinderShadowView 0 2 1
check_fn clef_negLambdaBinderShadowView  0 1 0
check_fn clef_negSeqForDeferredBoundInWhileNoAlloca 0 2 1
check_fn clef_negSeqForDeferredAnonBoundInWhileNoAlloca 0 2 0

echo "BAV_11_VERIFICATION_PASS: 53/53 MLIR controls (incl. balanced lexical alloca_scope check) + native clobberStack & loop runtime OK"
