#!/usr/bin/env bash
set -euo pipefail
tmp="$1" here="$2"
python3 -O "$here/check_adaptive_runtime.py" "$tmp/HybridCli.lean" "$here"
python3 -O "$here/check_wide_runtime.py" "$tmp/HybridCli.lean" "$here"
lake env lean -j 1 --run "$tmp/AdaptiveModelSmoke.lean" "$here/raw_named_example_graph.json" "$here/raw_named_example_model.json" >"$tmp/adaptive-model.json"
lake env lean -j 1 --run "$tmp/HybridCli.lean" verify "$here/raw_named_example_graph.json" "$tmp/adaptive-model.json" |
  grep -Fx '{"accepted":true,"rounds":3}'
python3 -O "$here/check_adaptive_cert.py" "$here/raw_named_example_graph.json" "$tmp/adaptive-model.json"
lake env lean -j 1 --run "$tmp/HybridCli.lean" bounded-nodes "$here/raw_heawood_graph.json" 3 |
  grep -Fx '{"feasible":false,"nodes":2955}'
lake env lean -j 1 --run "$tmp/HybridCli.lean" bounded-nodes "$here/raw_forest_3222.json" 4 |
  grep -Fx '{"feasible":false,"nodes":7381}'
lake env lean -j 1 --run "$tmp/HybridCli.lean" verify "$here/raw_forest_3222.json" "$here/forest_3222_certificate.json" |
  grep -Fx '{"accepted":true,"rounds":5}'
python3 -O "$here/check_adaptive_cert.py" "$here/raw_forest_3222.json" "$here/forest_3222_certificate.json"
