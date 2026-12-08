#!/usr/bin/env bash
set -euo pipefail
tmp="$1" here="$2"
run() { lake env lean -j 1 --run "$tmp/HybridCli.lean" "$@"; }

for tag in path_five cycle_five weighted_strict; do
    case "$tag" in
       path_five|cycle_five) g="$here/raw_${tag}_graph.json"; cert="$here/${tag}_volume_interval.json"; k=3;;
       *) g="$here/${tag}_graph.json"; cert="$here/${tag}_interval.json"; k=4;;
    esac
    run verify "$g" "$cert" | grep -Fx "{\"accepted\":true,\"rounds\":$k}"
    run names "$g" "$cert" >"$tmp/${tag}_names.json"
    python3 -O "$here/check_volume_certificate.py" "$g" "$cert" "$tmp/${tag}_names.json"
done
# The formal 19-vertex example is checked when ConnectedVolume is compiled.
# Also replay the explicit raw history independently without demanding the
# much slower raw-to-compressed upper checker on this high-degree tree.
python3 -O "$here/check_volume_certificate.py" "$here/connected_target_graph.json" "$here/connected_target_lower.json" "$here/connected_target_names.json"
run auto "$here/raw_cycle_five_graph.json" 3 "$here/cycle_five_volume_cover.json" >"$tmp/cycle_auto.json"
run verify "$here/raw_cycle_five_graph.json" "$tmp/cycle_auto.json" | grep -Fx '{"accepted":true,"rounds":3}'
run profile "$here/raw_cycle_five_graph.json" 2 | grep -Fx '{"available":4,"blocked":true,"caps":[1,3],"required":5}'
run profile "$here/connected_target_graph.json" 3 | grep -Fx '{"available":27,"blocked":false,"caps":[1,11,15],"required":19}'
run profile "$here/connected_target_graph.json" 3 "$here/connected_target_labels.json" | grep -Fx '{"available":3,"blocked":true,"caps":[1,1,1],"required":4}'
run weights "$here/weighted_strict_graph.json" 3 "$here/weighted_strict_weights.json" | grep -Fx '{"available":9,"blocked":true,"caps":[3,3,3],"required":10}'
run profile "$here/connected_target_graph.json" 10000000000000000000000000000000000000000 | grep -Fx '{"blocked":false,"reason":"budget already at least the vertex count"}'
# Backward-compatible boxed path; this graph does not need any volume certificate in its old file.
run verify "$here/raw_single_optimal_graph.json" "$here/single_interval.json" | grep -Fx '{"accepted":true,"rounds":1}'
# Accept an actual integer positive model while using no boxed lower proof.
run from-model "$here/raw_named_example_graph.json" 3 "$here/raw_named_example_model.json" "$here/all_targets.json" >"$tmp/named_model_hybrid.json"
run verify "$here/raw_named_example_graph.json" "$tmp/named_model_hybrid.json" | grep -Fx '{"accepted":true,"rounds":3}'
run names "$here/raw_named_example_graph.json" "$tmp/named_model_hybrid.json" >"$tmp/named_model_names.json"
python3 -O "$here/check_volume_certificate.py" "$here/raw_named_example_graph.json" "$tmp/named_model_hybrid.json" "$tmp/named_model_names.json"
python3 -O "$here/check_hybrid_bad.py" "$tmp/HybridCli.lean" "$here"
