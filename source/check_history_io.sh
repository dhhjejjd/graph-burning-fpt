#!/usr/bin/env bash
# Invoked from the Mathlib Lake project by verify_lean.sh.
set -euo pipefail
build="$1"
here="$2"
lean_run() { lake env lean -j 1 --run "$build/$1.lean" "${@:2}"; }
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

lean_run HistorySmoke
# The example was solved by system libz3, not the Lean evaluator.
lean_run HistoryCli model 12 "$here/compact_example_graph.json" "$here/compact_example_z3_model.json" >"$work/model-history.json"
lean_run HistoryCli check 12 "$here/compact_example_graph.json" "$work/model-history.json"

# A compressed run, independently constructed in earlier rounds.
lean_run HistoryCli cover 1000 "$build/fixtures/direct-shortcut.json" >"$work/cover-history.json"
lean_run HistoryCli check 1000 "$build/fixtures/direct-shortcut.json" "$work/cover-history.json"

# Never expand the already verified 10^30-scale fixture on this path.
if lean_run HistoryCli cover 10 "$here/round12_compact_example.json" >"$work/too-large" 2>&1; then
  echo "oversized cover unexpectedly expanded" >&2; exit 1
fi
grep -q "expansion limit exceeded" "$work/too-large"

python3 - "$work/model-history.json" "$work/repeated-history.json" <<'PY'
import json, sys
from pathlib import Path
p = json.loads(Path(sys.argv[1]).read_text())
assert len(p) == 2
Path(sys.argv[2]).write_text(json.dumps([p[0], p[0]]))
PY
if lean_run HistoryCli check 12 "$here/compact_example_graph.json" "$work/repeated-history.json" >"$work/reject" 2>&1; then
  echo "repeated ignition unexpectedly accepted" >&2; exit 1
fi
grep -q "REJECTED" "$work/reject"
echo "History CLI: solver-model and compressed-run round trips, expansion cap, and repeated ignition checks passed."

for type in nonzero_small one_tail; do
  graph="$here/${type}_example_graph.json"
  lean_run HistoryCli model 300 "$graph" "$here/${type}_example_model.json" >"$work/$type-history.json"
  cmp "$work/$type-history.json" "$here/${type}_example_history.json"
  lean_run HistoryCli check 300 "$graph" "$work/$type-history.json"
done
