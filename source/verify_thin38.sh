#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
if [ "$#" != 1 ]; then echo "Pass the matching Mathlib Lake project" >&2; exit 2; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here"/*.lean "$tmp/"
python3 - "$tmp" <<'PY' >"$tmp/build_order.txt"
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
for root in ('ThinCli', 'ThinConservation', 'ThinAudit'):
    visit(root)
PY
cd "$1"
export LEAN_PATH="$tmp"
while read -r name; do
  output="$(lake env lean -j 1 --root="$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean")"
  printf '%s\n' "$output"
  if grep -Eq "sorryAx|declaration uses .sorry." <<< "$output"; then exit 1; fi
done < "$tmp/build_order.txt"
if [ "${VERIFY_THIN_RUNTIME:-0}" = 1 ]; then
  python3 -O "$here/check_thin38.py" "$tmp/ThinCli.lean" "$here"
fi
if [ "${KERNEL_REPLAY:-0}" = 1 ]; then
  for name in ThinColumns ThinAllocation ThinGeometry ThinMatrix ThinRecovery ThinLedger ThinGroup ThinReplay ThinNamed ThinAccount ThinRawExact ThinConservation ThinRawBounds ThinStage ThinWire ThinCli; do
    lake env leanchecker "$name"
    printf 'Kernel replay: %s\n' "$name"
  done
fi
