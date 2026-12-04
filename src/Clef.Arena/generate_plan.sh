#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
cp "$here/plan_extract.v" "$here/emit_plan.ml" .
bash "$root/rocq.sh" compile -Q "$root/theories" RelationalParsing plan_extract.v
export PATH="$HOME/.local/bin:$PATH"
opam exec --switch="${ROCQ_SWITCH:-ranvier-proofs}" -- ocamlopt -o emit plan_desc.mli plan_desc.ml emit_plan.ml
./emit > GeneratedPlan.fs
case "${1:-}" in
  --check) cmp GeneratedPlan.fs "$here/GeneratedPlan.fs" ;;
  "") cp GeneratedPlan.fs "$here/GeneratedPlan.fs" ;;
  *) echo "usage: generate_plan.sh [--check]" >&2; exit 2 ;;
esac
