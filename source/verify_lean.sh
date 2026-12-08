#!/usr/bin/env bash
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
if [ "$#" -ne 1 ]; then echo "Pass a Mathlib Lake project" >&2; exit 2; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here"/*.lean "$tmp/"
python3 "$here/make_fixtures.py" "$tmp/fixtures"
cd "$1"
export LEAN_PATH="$tmp"
for name in BurningSemantics CorridorRecovery RecordRecovery CheckedHugeExample ReplayCore ShortestRoutes ExpandedShortest PointDistance ReplayCheck ExactSpan ReplayComplete SemanticComplete MarkerContact ReplayJson JsonComplete NormalForm CorridorCapacity NormalFormIff CapacityEncoding Round7Arithmetic GlobalBudget MirrorArithmetic LinearBudget CompactArithmetic BatchArithmetic FirstFitReplay GraphBurningVerified; do
  output="$(lake env lean --root="$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean")"
  printf '%s\n' "$output"
  if grep -Eq "sorryAx|declaration uses .sorry." <<< "$output"; then exit 1; fi
done
lake env lean --run "$tmp/ReplayCli.lean" "$here/round12_compact_example.json"
lake env lean --run "$tmp/ReplaySuite.lean" "$tmp/fixtures/manifest.txt"
python3 "$here/check_distances.py" "$tmp/DistanceCli.lean" "$tmp"