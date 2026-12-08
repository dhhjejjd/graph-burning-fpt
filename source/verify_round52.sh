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
for root in ('Round52', 'MeasuredCli', 'SpatialCli'):
    visit(root)
PY
cd "$1"
export LEAN_PATH="$dst"
while read -r mod; do
  output="$(lake env lean -j 1 --root="$dst" -o "$dst/$mod.olean" "$dst/$mod.lean")"
  printf '%s\n' "$output"
  if grep -Eq "sorryAx|declaration uses .sorry." <<< "$output"; then exit 1; fi
done < "$dst/build_order.txt"
if [ "${KERNEL_REPLAY:-1}" = 1 ]; then
  while read -r mod; do
    case "$mod" in
      SpatialTetra|SpatialVertexWidth|SpatialIntegerBasis|RationalGram3|Measured*|PreferNative3|FastSharp|SpatialLLLProposer|RoundedEnergy3|GramCorrection3|TetraPlacement|TetraRounding|ElementarySpatial|SpatialRank|AffineSpatialSolver|GraphMeasured|Round52)
        lake env leanchecker "$mod";;
    esac
  done < "$dst/build_order.txt"
fi
if [ "${VERIFY_RUNTIME:-1}" = 1 ]; then
  lake env python3 "$here/check52.py" "$dst/MeasuredCli.lean" "$dst/SpatialCli.lean" "$dst"
fi
