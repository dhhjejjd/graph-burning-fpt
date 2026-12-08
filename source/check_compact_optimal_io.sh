#!/usr/bin/env bash
set -euo pipefail
tmp="$1" here="$2"
run() { lake env lean -j 1 --run "$tmp/CompactOptimalCli.lean" "$@"; }
for item in path_five:3 cycle_five:3 single_optimal:1 empty_opt:0 disconnected_opt:2; do
  name="${item%:*}" rounds="${item#*:}"
  graph="$here/raw_${name}_graph.json"
  cert="$tmp/${name}_interval.json"
  names="$tmp/${name}_names.json"
  run optimize "$graph" >"$cert"
  run verify "$graph" "$cert" | grep -Fx "{\"accepted\":true,\"rounds\":$rounds}"
  run names "$graph" "$cert" >"$names"
  python3 -O "$here/check_compact_optimal.py" "$graph" "$cert" "$names"
done
python3 -O "$here/check_compact_optimal_suite.py" "$tmp/CompactOptimalCli.lean" \
  "$here/raw_path_five_graph.json" "$tmp/path_five_interval.json"

# Independent provided model and lower proof, with labels containing spaces,
# a quotation mark, a backslash and non-ASCII characters.
python3 - "$here/path_five_optimal_box_bundle.json" "$tmp/lower_box.json" <<'PY_DEPTH'
import json,sys
with open(sys.argv[1]) as f:
    d=json.load(f)
def depth(p):
    if p[0] in (0,3):
        return 1
    if p[0] == 1:
        return 1+depth(p[3])
    return 1+max(depth(p[3]),depth(p[4]))
d["depth"]=max(map(depth,d["proofs"]),default=0)
with open(sys.argv[2],"w") as f:
    json.dump(d,f,separators=(",",":"))
PY_DEPTH
run wrap "$here/raw_named_example_graph.json" 3 "$here/raw_named_example_model.json" \
  "$tmp/lower_box.json" >"$tmp/wrapped_interval.json"
run verify "$here/raw_named_example_graph.json" "$tmp/wrapped_interval.json" | \
  grep -Fx '{"accepted":true,"rounds":3}'
run names "$here/raw_named_example_graph.json" "$tmp/wrapped_interval.json" >"$tmp/wrapped_names.json"
python3 -O "$here/check_compact_optimal.py" "$here/raw_named_example_graph.json" \
  "$tmp/wrapped_interval.json" "$tmp/wrapped_names.json"
