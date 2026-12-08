#!/usr/bin/env bash
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
if [ "$#" -ne 1 ]; then echo "Pass a Mathlib Lake project" >&2; exit 2; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here"/*.lean "$tmp/"
cd "$1"
export LEAN_PATH="$tmp"
for name in BurningSemantics CorridorRecovery RecordRecovery CheckedHugeExample FirstFitReplay Round7Arithmetic GlobalBudget MirrorArithmetic LinearBudget CompactArithmetic BatchArithmetic; do
  output="$(lake env lean --root="$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean")"
  printf '%s\n' "$output"
  if grep -Eq "sorryAx|declaration uses .sorry." <<< "$output"; then exit 1; fi
done
