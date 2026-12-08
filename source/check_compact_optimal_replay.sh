#!/usr/bin/env bash
set -euo pipefail
tmp="$1" here="$2"
run() { lake env lean -j 1 --run "$tmp/CompactOptimalCli.lean" "$@"; }
for g in empty single isolates cycle; do
  case "$g" in
    empty) raw=raw_empty_opt_graph.json; cert=empty_interval.json; k=0;;
    single) raw=raw_single_optimal_graph.json; cert=single_interval.json; k=1;;
    isolates) raw=raw_optimal_example_graph.json; cert=isolates_direct_interval.json; k=2;;
    cycle) raw=raw_cycle_five_graph.json; cert=cycle_five_direct_interval.json; k=3;;
  esac
  run verify "$here/$raw" "$here/$cert" | grep -Fx "{\"accepted\":true,\"rounds\":$k}"
  run names "$here/$raw" "$here/$cert" >"$tmp/replayed_$g.json"
  python3 -O "$here/check_compact_optimal.py" "$here/$raw" "$here/$cert" "$tmp/replayed_$g.json"
done
run optimize "$here/raw_single_optimal_graph.json" >"$tmp/regenerated_single.json"
cmp "$tmp/regenerated_single.json" "$here/single_interval.json"
python3 -O "$here/check_compact_optimal_suite.py" "$tmp/CompactOptimalCli.lean" \
  "$here/raw_single_optimal_graph.json" "$here/single_interval.json"
if [ "${OPTIMIZE_LARGER:-0}" = 1 ]; then
  bash "$here/check_compact_optimal_io.sh" "$tmp" "$here"
fi
