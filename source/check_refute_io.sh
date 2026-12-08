#!/usr/bin/env bash
set -euo pipefail
build="$1"
here="$2"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
run() { lake env lean -j 1 --run "$build/RefuteCli.lean" "$@"; }
accept() {
  run "$@" >"$work/check.log" 2>&1 || { cat "$work/check.log" >&2; exit 1; }
  grep -qx ACCEPTED "$work/check.log"
}
reject() {
  if run "$@" >"$work/check.log" 2>&1; then
    echo "unexpected acceptance: $*" >&2
    exit 1
  fi
  grep -q '^REJECTED:' "$work/check.log"
}
python3 - "$work" "$here" <<'PY'
import copy,json,sys
from pathlib import Path
w,h=map(Path,sys.argv[1:])
def put(n,v): (w/(n+".json")).write_text(json.dumps(v,ensure_ascii=False)+"\n")
def row(a,b): return {"terms":a,"rhs":b}
def system(n,rs): return {"width":n,"rows":rs}
m0=system(1,[row([[0,-3],[0,1]],-1),row([[0,2]],1)])
p0=[1,2,[[0,1]],[0,[[0,2],[2,1]]]]
put("half",m0)
put("half-p",p0)
put("zero-div",[1,0,p0[2],p0[3]])
put("wrong-div",[1,3,p0[2],p0[3]])
put("bad-ref",[0,[[999,0]]])
put("negative",[0,[[0,-1]]])
put("empty-leaf",[0,[]])
put("wrong-sign",[0,[[0,1],[1,1]]])
put("unknown-rule",[4,[]])
put("arity",[0,[[0,1]],"ignored?"])
put("outside-col",system(1,[row([[1,1]],0),row([[1,-1]],-1)]))
put("outside-cancel",[0,[[0,1],[1,1]]])
m1=system(2,[row([[0,2],[1,-2]],1),row([[0,-2],[1,2]],-1)])
p1=[2,[[0,1],[1,-1]],0,[0,[[0,2],[2,1]]],[0,[[0,2],[1,1]]]]
put("phase",m1)
put("phase-p",p1)
bad=copy.deepcopy(p1); bad[4]=bad[3]; put("omitted-branch",bad)
bad=copy.deepcopy(p1); bad[1]=[[8,1]]; put("wrong-split",bad)
put("site",system(1,[row([[0,-1]],-2),row([[0,1]],2),row([[0,3]],5)]))
put("site-p",[3,2,[[2,0,1]]])
put("site-bad",[3,2,[[2,1,0]]])
put("site-short",[3,2,[]])
put("constant",system(0,[row([],-1)]))
put("constant-p",[0,[[0,1]]])
p=json.loads((h/"raw_refute_example_bundle.json").read_text())
put("missing",{"proofs":p["proofs"][:-1]})
put("extra",{"proofs":p["proofs"]+[p["proofs"][0]]})
put("empty",{"vertices":[],"edges":[],"m":0})
put("empty-ps",{"proofs":[]})
put("empty-firing",[])
put("illegal-firing",["甲","甲"])
PY
for tag in half phase site constant; do accept matrix 12 "$work/$tag.json" "$work/$tag-p.json"; done
for tag in zero-div wrong-div bad-ref negative empty-leaf wrong-sign unknown-rule arity; do
  reject matrix 12 "$work/half.json" "$work/$tag.json"
done
reject matrix 1 "$work/half.json" "$work/half-p.json"
reject matrix 12 "$work/outside-col.json" "$work/outside-cancel.json"
for tag in omitted-branch wrong-split; do reject matrix 12 "$work/phase.json" "$work/$tag.json"; done
for tag in site-bad site-short; do reject matrix 12 "$work/site.json" "$work/$tag.json"; done
accept no 32 "$here/raw_refute_example_graph.json" "$here/raw_refute_example_bundle.json"
accept optimal 32 "$here/raw_optimal_example_graph.json" "$here/raw_optimal_example_firing.json" "$here/raw_refute_example_bundle.json"
accept optimal 32 "$work/empty.json" "$work/empty-firing.json" "$work/empty-ps.json"
reject no 32 "$work/empty.json" "$work/empty-ps.json"
reject no 32 "$here/raw_optimal_example_graph.json" "$here/raw_refute_example_bundle.json"
reject optimal 32 "$here/raw_optimal_example_graph.json" "$work/illegal-firing.json" "$here/raw_refute_example_bundle.json"
for tag in missing extra; do
  reject no 32 "$here/raw_refute_example_graph.json" "$work/$tag.json"
done
if [ -f "$here/raw_refute_box_bundle.json" ]; then
  accept box-no 32 "$here/raw_refute_example_graph.json" "$here/raw_refute_box_bundle.json"
  accept box-optimal 32 "$here/raw_optimal_example_graph.json" "$here/raw_optimal_example_firing.json" "$here/raw_refute_box_bundle.json"
  reject box-no 32 "$here/raw_optimal_example_graph.json" "$here/raw_refute_box_bundle.json"
fi
if [ -f "$here/path_five_optimal_box_bundle.json" ]; then
  accept box-optimal 512 "$here/raw_named_example_graph.json" "$here/raw_named_example_firing.json" "$here/path_five_optimal_box_bundle.json"
fi
echo "Refutation rules and named-graph optimality: replayed exact positives and rejected adversarial mutations."
