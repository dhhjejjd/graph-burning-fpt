#!/usr/bin/env bash
set -euo pipefail
tmp="$1" here="$2"
run() { lake env lean -j 1 --run "$tmp/RunModelCli.lean" "$@"; }
run plan "$here/huge_budget_cycle_graph.json" "$here/huge_budget_cycle_model.json" >"$tmp/cycle_plan.json"
run check "$here/huge_budget_cycle_graph.json" "$tmp/cycle_plan.json"
python3 - "$tmp/cycle_plan.json" "$tmp/cycle_home_zero.json" <<'PY_HOME'
import json, sys
with open(sys.argv[1]) as f:
    d=json.load(f)
d["specials"][0]["center"]=[1,0,0]
with open(sys.argv[2],"w") as f:
    json.dump(d,f)
PY_HOME
run check "$here/huge_budget_cycle_graph.json" "$tmp/cycle_home_zero.json"
python3 -O "$here/check_run_graph.py" "$here/huge_budget_cycle_graph.json" "$tmp/cycle_home_zero.json"
echo 'ACCEPTED corridor home at offset zero' 
radius=9999999999999999999999999999999999999999
run center "$here/huge_budget_cycle_graph.json" "$here/huge_budget_cycle_model.json" "$radius" >"$tmp/first_center.json"
grep -Fx '[1,0,130]' "$tmp/first_center.json"
run point "$here/huge_budget_cycle_graph.json" "$here/huge_budget_cycle_model.json" 0 1 >"$tmp/inverse_point.json"
grep -Fx "{\"center\":[1,0,130],\"radius\":$radius}" "$tmp/inverse_point.json"
if run point "$here/huge_budget_cycle_graph.json" "$here/huge_budget_cycle_model.json" 0 0 >"$tmp/at_marker" 2>"$tmp/at_marker.err"; then
  echo "Unexpected ordinary witness at the marker" >&2; exit 1
fi
grep -F 'position is not in the ordinary uncovered interval' "$tmp/at_marker.err"
run fire "$here/huge_budget_cycle_graph.json" "$here/huge_budget_cycle_model.json" 260 >"$tmp/cycle_seq.json"
python3 -O "$here/check_run_graph.py" "$here/huge_budget_cycle_graph.json" "$tmp/cycle_plan.json" "$tmp/cycle_seq.json"
lake env lean -j 1 --run "$tmp/HistoryCli.lean" check 260 "$here/huge_budget_cycle_graph.json" "$tmp/cycle_seq.json"
if lake env lean -j 1 --run "$tmp/HistoryCli.lean" model 260 "$here/huge_budget_cycle_graph.json" "$here/huge_budget_cycle_model.json" >"$tmp/old" 2>"$tmp/old.err"; then
  echo "Unexpected old explicit-radius acceptance" >&2; exit 1
fi
grep -F 'radius range above the expansion limit' "$tmp/old.err"
run plan "$here/giant_two_tail_graph.json" "$here/giant_two_tail_model.json" >"$tmp/giant_plan.json"
run check "$here/giant_two_tail_graph.json" "$tmp/giant_plan.json"
python3 -O "$here/check_run_graph.py" "$here/giant_two_tail_graph.json" "$tmp/giant_plan.json"
if run fire "$here/giant_two_tail_graph.json" "$here/giant_two_tail_model.json" 260 >"$tmp/too_large" 2>"$tmp/too_large.err"; then
  echo "Unexpected explicit oversize acceptance" >&2; exit 1
fi
grep -F 'vertex expansion limit exceeded' "$tmp/too_large.err"
python3 -O "$here/check_run_graph_suite.py" "$tmp/RunModelCli.lean" "$here/huge_budget_cycle_graph.json" "$tmp/cycle_plan.json"
