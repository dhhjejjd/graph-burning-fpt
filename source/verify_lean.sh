#!/usr/bin/env bash
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
if [ "$#" -ne 1 ]; then echo "Pass a Lake project with Mathlib" >&2; exit 2; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here"/{Round7Arithmetic,GlobalBudget,MirrorArithmetic}.lean "$tmp/"
cd "$1"
out="$(lake env lean --root="$tmp" -o "$tmp/Round7Arithmetic.olean" "$tmp/Round7Arithmetic.lean")"
printf '%s\n' "$out"
out="$(LEAN_PATH="$tmp" lake env lean "$tmp/GlobalBudget.lean")"
printf '%s\n' "$out"
if grep -q sorryAx <<< "$out"; then exit 1; fi
