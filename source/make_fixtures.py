import json
import sys
from copy import deepcopy
from pathlib import Path

out=Path(sys.argv[1]); out.mkdir(parents=True,exist_ok=True)
source=Path(__file__).with_name("round12_compact_example.json")
original=json.loads(source.read_text())
manifest=[]

def add(name,expected,data):
    p=out/(name+".json")
    p.write_text(json.dumps(data))
    manifest.append(f"{int(expected)}\t{p}\n")

def case(name, h, edges, m, homes, radii, positions, blocks):
    add(name,True,dict(h=h,edges=edges,m=m,branch=dict(homes=homes),
                       radii=radii,positions=positions,blocks=blocks))

manifest.append(f"1\t{source}\n")
case("four-mark-path",4,[[0,1,1],[1,2,1],[2,3,1]],4,[0],[3],[0],[])
case("marker-triangle",2,[[0,1,1],[0,1,2]],2,[0],[1],[0],[])
case("interior-left",1,[[0,0,8]],3,[1],[2],[2],[[1,1,0,5,None]])
case("interior-right",1,[[0,0,8]],3,[1],[2],[6],[[1,1,0,1,None]])
case("singleton",1,[],1,[0],[0],[0],[])
case("short-block",1,[[0,0,8]],3,[1],[2],[2],[[1,1,0,5,3]])
case("direct-shortcut",2,[[0,1,15],[0,1,1]],4,[0],[3],[0],
     [[0,2,0,4,None]])

mutants={
    "drop-block": lambda z:z["blocks"].pop(),
    "duplicate-block": lambda z:z["blocks"].append(z["blocks"][0]),
    "shift-block": lambda z:z["blocks"][0].__setitem__(3,z["blocks"][0][3]+1),
    "out-of-range-radius":lambda z:z["radii"].__setitem__(0,z["m"]),
    "bad-home":lambda z:z["branch"]["homes"].__setitem__(0,99),
    "edge-length-one-loop":lambda z:z["edges"][0].__setitem__(2,1),
    "edge-plus-one":lambda z:z["edges"][1].__setitem__(2,z["edges"][1][2]+1),
    "too-long-short":lambda z:z["blocks"][0].__setitem__(4,999999),
    "remove-special":lambda z:(z["radii"].clear(),z["positions"].clear(),z["branch"]["homes"].clear()),
    "broken-array-length":lambda z:z["positions"].append(0),
}
for name,mutate in mutants.items():
    q=deepcopy(original)
    mutate(q)
    add(name,False,q)
# The verifier checks coverage data, not attached optimization diagnostics.
q=deepcopy(original)
for k in ("tail","demands","gap_mode"):
    q.pop(k,None)
add("only-coverage-data",True,q)
(out/"manifest.txt").write_text("".join(manifest))
