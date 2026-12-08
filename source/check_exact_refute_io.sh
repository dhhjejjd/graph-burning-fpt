#!/usr/bin/env bash
set -euo pipefail
build="$1"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
exact_run() { lake env lean -j 1 --run "$build/RefuteExactCli.lean" "$@"; }
check_run() { lake env lean -j 1 --run "$build/RefuteCli.lean" "$@"; }
cat >"$work/neg" <<'JSON'
{"width":1,"rows":[{"terms":[[0,2]],"rhs":1},{"terms":[[0,-2]],"rhs":-1}]}
JSON
cat >"$work/pos" <<'JSON'
{"width":1,"rows":[{"terms":[[0,1]],"rhs":1},{"terms":[[0,-1]],"rhs":-1}]}
JSON
cat >"$work/raw" <<'JSON'
{"vertices":[],"edges":[],"m":0}
JSON
exact_run matrix 2 "$work/neg" >"$work/n-out"
exact_run matrix 2 "$work/pos" >"$work/p-out"
python3 - "$work" <<'PY'
import json,sys
from pathlib import Path
p=Path(sys.argv[1])
get=lambda n: json.loads((p/n).read_text())
N,P=get("n-out"),get("p-out")
if N["kind"]!="refutation" or type(N["depth"]) is not int: raise SystemExit(N)
if P!={"kind":"model","values":[1]}: raise SystemExit(P)
Q=get("neg")
Q["rows"] += [{"terms":[[0,-1]],"rhs":2},{"terms":[[0,1]],"rhs":2}]
(p/"abox").write_text(json.dumps(Q))
(p/"aproof").write_text(json.dumps(N["proof"]))
(p/"depth").write_text(str(N["depth"]))
PY
check_run matrix "$(cat "$work/depth")" "$work/abox" "$work/aproof"
exact_run optimal "$work/raw" >"$work/opt"
exact_run verify "$work/raw" "$work/opt"
echo "Exact Lean search produced both alternatives; a serialized tree and optimizer result replayed."
