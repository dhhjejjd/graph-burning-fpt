#!/usr/bin/env python3
"""Executable diagnostics, never the proof of a general case."""
import json
import subprocess
import sys
import time
from pathlib import Path

here = Path(__file__).resolve().parent
new, old = map(Path, sys.argv[1:3])
out = Path(sys.argv[3]) if len(sys.argv) > 3 else here

def run(cli, command, *args, code=0):
    start = time.monotonic()
    args=list(map(str,args))
    proc = subprocess.run(["lean", "--run", str(cli), command, *args], text=True,
                          capture_output=True, timeout=90, check=False)
    if proc.returncode!=code:
        raise RuntimeError((proc.returncode,proc.stdout,proc.stderr))
    print(f"{command:15} {' '.join(Path(x).name for x in args):65} {time.monotonic()-start:.3f}s", flush=True)
    return proc.stdout.strip()

def need(condition, why):
    if not condition:
        raise RuntimeError(why)

def width(name):
    return json.loads(run(new,"width2",here/f"{name}.json"))

def shape(p):
    if p[0]==0:
        return 1,1
    need(p[0]==2, "non-pure node")
    x,l=shape(p[3]); y,r=shape(p[4])
    return 1+x+y,l+r

def solve(name,dim):
    raw=run(new,f"solve{dim}",here/f"{name}.json")
    val=json.loads(raw)
    if val is not None:
        f=out/f"{name}_answer.json"
        f.write_text(raw+"\n")
        need(run(old,"verify",here/f"{name}.json",f,512)=="ACCEPTED","matrix certificate replay")
    return val

f=width("wide_triangle")
need(f["width"]==[12,5] and f["firstGaussWidth"]==[24,5],"exact triangle optimum")
f=width("narrow_triangle")
need(f["width"]==[9,10] and f["firstGaussWidth"]==[9,5],"narrow triangle optimum")
f=width("huge_shear_triangle")
S=10**40+7
need(f["width"]==[9,10] and f["direction"] in [[-S,1],[S,-1]],"huge shear minimum")
need(width("flat_rational")["width"]==[0,1],"affine degeneracy")
need(width("wide_square")["width"]==[3,1],"strict boundary")
need(width("rational_empty")["status"]=="rational-empty","empty")
need(width("unbounded")["status"]=="unbounded","unbounded")
need(shape(solve("narrow_triangle",2)["certificate"])==(3,2),"narrow triangle proof")
need(shape(solve("flat_rational",2)["certificate"])==(3,2),"flat proof")
need(shape(solve("huge_shear_triangle",2)["certificate"])==(3,2),"shear proof")
need(solve("wide_square",2) is None,"no certificate for feasible square")
need(json.loads(run(new,"direction3",here/"four_layers.json"))["direction"] == [0,0,1],"four root levels")
ref=solve("four_layers",3)
need(shape(ref["certificate"])==(19,10),"four-layer proof structure")
print("four-layer proof: 19 nodes, 10 leaves", flush=True)
p=ref["certificate"]
p[4][3][3][1]=[]
bad=out/"four_layers_bad.json"
bad.write_text(json.dumps(ref,separators=(",",":"))+"\n")
need(run(old,"verify",here/"four_layers.json",bad,512,code=1)=="REJECTED","tampering rejection")
v=run(new,"optimize",here/"graph_edge_raw.json")
q=out/"graph_sharp_optimum.json"
q.write_text(v+"\n")
need(json.loads(v)["rounds"]==2,"graph optimum")
need(run(old,"verify-optimum",here/"graph_edge_raw.json",q)=="ACCEPTED","graph independent replay")
