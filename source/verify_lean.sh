#!/usr/bin/env bash
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
if [ "$#" -ne 1 ]; then echo "Pass a Mathlib Lake project" >&2; exit 2; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here"/{Round7Arithmetic,GlobalBudget,MirrorArithmetic,LinearBudget,CompactArithmetic,BatchArithmetic}.lean "$tmp/"
cd "$1"
lake env lean --root="$tmp" -o "$tmp/Round7Arithmetic.olean" "$tmp/Round7Arithmetic.lean"
out="$(LEAN_PATH="$tmp" lake env lean "$tmp/GlobalBudget.lean")"
out="$out
$(lake env lean "$tmp/MirrorArithmetic.lean")
$(lake env lean "$tmp/LinearBudget.lean")
$(lake env lean "$tmp/CompactArithmetic.lean")
$(lake env lean "$tmp/BatchArithmetic.lean")"
printf '%s\n' "$out"
if grep -q sorryAx <<< "$out"; then exit 1; fi
