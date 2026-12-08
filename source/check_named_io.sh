#!/usr/bin/env bash
set -euo pipefail
build="$1"
here="$2"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
run() { lake env lean -j 1 --run "$build/NamedCli.lean" "$@"; }
python3 - "$work" <<'PY'
from pathlib import Path
import json, sys
p=Path(sys.argv[1])
def put(name,x): (p/(name+".json")).write_text(json.dumps(x,ensure_ascii=False))
a=["火 起点",'quote " label',"带 空格","B\\结束","π"]
put("raw",{"vertices":a,"edges":list(zip(a,a[1:])),"m":3})
# Pure 3-cycle, theta with three distinct parallel corridors, isolated vertex.
b=list("abcxyuvwz")
put("mixed",{"vertices":b,"edges":[list(x) for x in ("ab","bc","ca","xu","uy","xv","vy","xw","wy")],"m":9})
put("empty",{"vertices":[],"edges":[],"m":0})
# Same n, same degree sequence, same total edge count, but different edges.
q=list("abcdef")
put("triangles",{"vertices":q,"edges":[list(x) for x in ("ab","bc","ca","de","ef","fd")],"m":6})
put("hexagon",{"vertices":q,"edges":[list(x) for x in ("ab","bc","cd","de","ef","fa")],"m":6})
put("dupNames",{"vertices":["x","x"],"edges":[],"m":0})
PY
for g in raw mixed hexagon; do
  python3 "$here/propose_corridors.py" "$work/$g.json" "$work/$g-map.json"
  run verify "$work/$g.json" "$work/$g-map.json" >"$work/$g-compact.json"
  run compress "$work/$g.json" >"$work/$g-auto.json"
  run verify "$work/$g.json" "$work/$g-auto.json" >"$work/$g-auto-compact.json"
  cmp "$work/$g-compact.json" "$work/$g-auto-compact.json"
done
run fallback "$work/mixed.json" >"$work/fallback.json"
run verify "$work/mixed.json" "$work/fallback.json" >"$work/fallback-compact.json"
run empty "$work/empty.json" >"$work/empty-seq.json"
run check "$work/empty.json" "$work/empty-seq.json"
run direct "$work/mixed.json" >"$work/mixed-direct.json"
run check "$work/mixed.json" "$work/mixed-direct.json"
run matrices-auto "$work/raw.json" >"$work/matrices.json"
python3 "$here/compact_z3_demo.py" "$work/matrices.json" "$work/model.json"
run model-auto 5 "$work/raw.json" "$work/model.json" >"$work/out.json"
run model 5 "$work/raw.json" "$work/raw-map.json" "$work/model.json" >"$work/out-proposed.json"
cmp "$work/out.json" "$work/out-proposed.json"
run check "$work/raw.json" "$work/out.json"
python3 - "$work" <<'PY'
from pathlib import Path
import copy,json,sys
p=Path(sys.argv[1])
def get(name): return json.loads((p/(name+".json")).read_text())
def put(name,x): (p/(name+".json")).write_text(json.dumps(x))
M=get("mixed-compact")
if M["h"] != 4 or M["edges"] != [[0,0,3],[1,2,2],[1,2,2],[1,2,2]]: raise SystemExit(M)
F=get("fallback-compact")
if F["h"] != 9 or len(F["edges"]) != 9: raise SystemExit(F)
if len(get("out"))>3 or not set(get("out"))<=set(get("raw")["vertices"]): raise SystemExit("bad output")
for k in ("budget","duplicate","swap","oversize","endpoint"):
  X=copy.deepcopy(get("raw-map"))
  if k=="budget": X["graph"]["m"]+=1
  if k=="duplicate": X["positions"][1]=X["positions"][2]
  if k=="swap": X["positions"][1],X["positions"][2]=X["positions"][2],X["positions"][1]
  if k=="oversize": X["graph"]["edges"][0][2]=10**40
  if k=="endpoint": X["positions"][1]=[1,0,4]
  put(k,X)
put("unknown",["not in input"])
put("repeat",[get("out")[0],get("out")[0]])
print("Recovered and replayed original firing names:",get("out"))
PY
reject() {
  if run "$@" >"$work/reject.log" 2>&1; then echo "unexpected acceptance: $*" >&2; exit 1; fi
}
for k in budget duplicate swap oversize endpoint; do
  reject verify "$work/raw.json" "$work/$k.json"
done
reject verify "$work/triangles.json" "$work/hexagon-map.json"
reject fallback "$work/dupNames.json"
reject direct "$work/raw.json"
reject model 4 "$work/raw.json" "$work/raw-map.json" "$work/model.json"
reject check "$work/raw.json" "$work/unknown.json"
reject check "$work/raw.json" "$work/repeat.json"
echo "Named original graph, mixed corridors, independent replay and 11 rejected mutations."
