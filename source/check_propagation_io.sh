#!/usr/bin/env bash
set -euo pipefail
build="$1"
here="$2"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
r="$here/raw_single_optimal_graph.json"
lake env lean -j 1 --run "$build/RefuteExactCli.lean" optimal "$r" >"$work/single.json"
lake env lean -j 1 --run "$build/RefuteExactCli.lean" verify "$r" "$work/single.json"
python3 - "$work/single.json" <<'PY'
import json,sys
x=json.load(open(sys.argv[1]))
if x.get("kind")!="optimal" or x.get("firing")!=["唯一"] or not x.get("proofs"):
    raise SystemExit("expected the one-round singleton optimum and a lower certificate")
PY
echo "Lean presolve: singleton optimizer emitted a replayed one-round optimum."

lake env lean -j 1 --run "$build/RefuteCli.lean" box-optimal 512 \
  "$here/raw_cycle_five_graph.json" "$here/raw_cycle_five_firing.json" "$here/raw_cycle_five_bundle.json"
python3 - "$here/raw_cycle_five_bundle.json" "$work/mutated.json" <<'PYX'
import json,sys
x=json.load(open(sys.argv[1]))
assert x["proofs"][0][0] == 1  # first path-scoped derived cut
x["proofs"][0][1] = 0
with open(sys.argv[2],"w") as f: json.dump(x,f)
PYX
if lake env lean -j 1 --run "$build/RefuteCli.lean" box-optimal 512 \
    "$here/raw_cycle_five_graph.json" "$here/raw_cycle_five_firing.json" "$work/mutated.json" >"$work/reject.log" 2>&1; then
  echo "unexpected acceptance after zero-divisor mutation" >&2
  exit 1
fi
grep -q '^REJECTED:' "$work/reject.log"
echo "Five-cycle original-graph optimum accepted; a mutated zero-divisor trail rejected."
