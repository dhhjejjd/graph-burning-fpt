#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
if [ "$#" != 1 ]; then echo "Pass the matching Mathlib Lake project" >&2; exit 2; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here"/*.lean "$tmp"
cd "$1"
export LEAN_PATH="$tmp"
for name in OrdinaryPacking OddStreams BatchFit BatchRuns BatchCount BinLedger \
            MirrorArithmetic ReserveRequests BinaryRefill ReserveLayout Round7Arithmetic \
            ExactOddPartition ReserveExec RefillExec ExactExec Round6Theorem OddExec \
            CapacityPolicy OddChecked CompactOdd CompactCutoff CompactOddSize CompactOddCheck \
            CompactOddCli CompactOddVerifyCli; do
  output="$(lake env lean -j 1 --root="$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean")"
  printf '%s\n' "$output"
  if grep -Eq 'sorryAx|declaration uses .sorry.' <<< "$output"; then exit 1; fi
done
inp="$here/compact_odd_giant_input.json"
cert="$tmp/compact_odd_giant.json"
lake env lean -j 1 --run "$tmp/CompactOddCli.lean" "$inp" > "$cert"
python3 -O "$here/check_compact_odd.py" "$inp" "$cert"
lake env lean -j 1 --run "$tmp/CompactOddVerifyCli.lean" "$inp" "$cert"
python3 -O "$here/check_compact_odd_suite.py" "$tmp/CompactOddVerifyCli.lean"
if [ "${KERNEL_REPLAY:-0}" = 1 ]; then
  for name in BatchFit BatchRuns BatchCount CompactOdd CompactCutoff CompactOddSize CompactOddCheck CompactOddVerifyCli; do
    lake env leanchecker "$name"
    printf 'Kernel replay: %s\n' "$name"
  done
fi
