#!/usr/bin/env python3
"""Execution diagnostics only. General correctness is in Lean."""
import json
import subprocess
import sys
import time
from pathlib import Path

here = Path(__file__).resolve().parent
width_cli, old_cli = map(Path, sys.argv[1:3])
out = Path(sys.argv[3]) if len(sys.argv) > 3 else here

def run(cli, args, *, code=0, timeout=90):
    start = time.monotonic()
    p = subprocess.run(["lean", "--run", str(cli), *map(str,args)], capture_output=True,
                       text=True, timeout=timeout, check=False)
    if p.returncode != code:
        raise RuntimeError((cli,args,p.returncode,p.stdout,p.stderr))
    print(f"{' '.join(map(str,args)):50s} {time.monotonic()-start:8.3f}s", flush=True)
    return p.stdout.strip()

def need(b):
    if not b:
        raise RuntimeError("diagnostic check failed")

def shape(p):
    if p[0] != 2:
        need(p[0] == 0)
        return 1,1
    x, a = shape(p[3])
    y, b = shape(p[4])
    return 1+x+y,a+b

def width(case,k):
    return json.loads(run(width_cli,["direction",here/f"{case}.json",k]))

def solve(case,k):
    s=run(width_cli,["solve-width",here/f"{case}.json",k])
    result=json.loads(s)
    if result is not None:
        f=out/f"{case}_answer.json"
        f.write_text(s+"\n")
        need(run(old_cli,["verify",here/f"{case}.json",f,512])=="ACCEPTED")
    return result

p=width("triangular_prism",4)
need(p=={"direction":[2,3,5],"status":"narrow"} or
     p=={"direction":[-2,-3,-5],"status":"narrow"})
need(width("cube_4",4)=={"direction":None,"status":"no-short-direction"})
need(width("cube_3",3)=={"direction":None,"status":"no-short-direction"})
need(width("cube_3",4)["direction"] is not None)
need(width("rational_empty",4)=={"direction":None,"status":"rational-empty"})
need(width("unbounded",4)=={"direction":None,"status":"unbounded"})
need(width("point",4)["status"]=="narrow")
need(solve("cube_4",4) is None)
need("model" in solve("cube_3",4))
need("certificate" in solve("rational_empty",4))
ref=solve("triangular_prism",4)
need("certificate" in ref)
print("prism certificate:",shape(ref["certificate"]),flush=True)
mut=ref["certificate"]
mut[3][1]=[]
bad=out/"triangular_prism_bad.json"
bad.write_text(json.dumps(ref,separators=(",",":"))+"\n")
need(run(old_cli,["verify",here/"triangular_prism.json",bad,512],code=1)=="REJECTED")
s=run(width_cli,["optimize",here/"graph_edge_raw.json"])
p=out/"graph_edge_width_optimum.json"
p.write_text(s+"\n")
need(json.loads(s)["rounds"]==2)
need(run(old_cli,["verify-optimum",here/"graph_edge_raw.json",p])=="ACCEPTED")
