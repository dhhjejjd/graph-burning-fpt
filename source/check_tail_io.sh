#!/usr/bin/env bash
set -euo pipefail
build="$1"
here="$2"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
run() { lake env lean -j 1 --run "$build/$1.lean" "${@:2}"; }
run OddGuardSmoke
run OwnerCli groups 3200 "$here/two_tail_example_graph.json" "$here/two_tail_example_model.json" >"$work/groups.json"
python3 - "$work/groups.json" <<'PY'
import json,sys
o=json.load(open(sys.argv[1]))
K=o["decoded"]
g0,g1=o["groups"]
assert K["cut"]==0
assert sorted(g0+g1+K["radii"])==list(range(3200))
assert o["weights"]==[4200000,6039999]
print("Accepted solver model, no graph expansion: two groups of sizes", len(g0), len(g1))
PY
if run OwnerCli groups 3199 "$here/two_tail_example_graph.json" "$here/two_tail_example_model.json" >"$work/rejected" 2>&1; then
  echo "one-too-small radius scan limit was not rejected" >&2; exit 1
fi
grep -q "radius scan limit exceeded" "$work/rejected"
echo "Two-tail owner interface: exact partition and resource guard passed."
