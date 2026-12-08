#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
if [ "$#" != 1 ]; then echo "Usage: $0 path-to-matching-mathlib-lake-project" >&2; exit 2; fi
if [ -f "$here/SHA256SUMS" ]; then (cd "$here" && sha256sum -c --quiet SHA256SUMS); fi
dst="$(mktemp -d)"
trap 'rm -rf "$dst"' EXIT
cp "$here"/*.lean "$dst/"
python3 - "$dst" <<'PY' >"$dst/build_order.txt"
from pathlib import Path
import sys
d=Path(sys.argv[1])
seen=set()
def visit(name):
    p=d/(name+'.lean')
    if name in seen or not p.exists():
        return
    seen.add(name)
    for line in p.read_text().splitlines():
        if line.startswith('import '):
            for dep in line[7:].split():
                visit(dep)
    print(name)
for root in ('FlatnessStatement', 'GraphBound', 'FarkasSmoke63', 'HeightSmoke61', 'ActiveChartHeight', 'OutputBudget', 'ChartSmoke59', 'TreeSmoke60', 'NoSeedSmoke', 'StreamCli', 'SpatialCli', 'ChartSweep'):
    visit(root)
PY
cd "$1"
lake -Kjobs=2 build Mathlib.LinearAlgebra.Matrix.Adjugate Mathlib.LinearAlgebra.Matrix.AbsoluteValue Mathlib.LinearAlgebra.Dimension.Finite Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.Analysis.Convex.Basic Mathlib.Topology.Instances.Real.Lemmas Mathlib.Topology.Order.Compact
export LEAN_PATH="$dst"
while read -r mod; do
  printf "rebuild %s\n" "$mod"
  if ! output="$(lake env lean -j 1 --root="$dst" -o "$dst/$mod.olean" "$dst/$mod.lean" 2>&1)"; then
    printf '%s\n' "$output" >&2
    exit 1
  fi
  printf '%s\n' "$output"
  if grep -Eq "sorryAx|declaration uses .sorry." <<< "$output"; then exit 1; fi
done < "$dst/build_order.txt"
if [ "${KERNEL_REPLAY:-1}" = 1 ]; then
  while read -r mod; do
    printf "kernel replay %s\n" "$mod"
    lake env leanchecker "$mod"
  done < "$dst/build_order.txt"
fi
if [ "${VERIFY_RUNTIME:-1}" = 1 ]; then
  lake env lean --run "$dst/HeightSmoke61.lean"
  lake env lean --run "$dst/FarkasSmoke63.lean"
  lake env lean --run "$dst/ChartSmoke59.lean"
  lake env lean --run "$dst/TreeSmoke60.lean"
  lake env lean --run "$dst/NoSeedSmoke.lean" "$here/isolates3_raw.json"
  for case in empty_raw graph_edge_raw path4_raw isolates3_raw; do
    printf 'graph fixture %s\n' "$case"
    lake env lean --run "$dst/StreamCli.lean" optimize "$here/$case.json" >"$dst/$case.result.json"
    lake env lean --run "$dst/StreamCli.lean" verify "$here/$case.json" "$dst/$case.result.json"
    lake env lean --run "$dst/StreamCli.lean" expand "$dst/$case.result.json" >"$dst/$case.old.json"
    lake env lean --run "$dst/SpatialCli.lean" verify-optimum "$here/$case.json" "$dst/$case.old.json"
  done
fi
