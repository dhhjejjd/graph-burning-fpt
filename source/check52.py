#!/usr/bin/env python3
"""Routine execution checks. Universal claims are proved in Lean."""
import json
from pathlib import Path
import subprocess
import sys
import time
here = Path(__file__).resolve().parent
new, old = map(Path, sys.argv[1:3])
out = Path(sys.argv[3]) if len(sys.argv)>3 else here

def run(cli,args):
    t=time.monotonic()
    args=list(map(str,args))
    r=subprocess.run(["lean","--run",str(cli),*args],text=True,capture_output=True,timeout=100,check=True)
    print(f'{args[0]:13s} {Path(args[1]).name:31s} {time.monotonic()-t:.3f}s',flush=True)
    return r.stdout.strip()

def need(x, why):
    if not x: raise RuntimeError(why)

def result(mode,file,*rest):
    return json.loads(run(new,[mode,here/f'{file}.json',*rest]))

def verified(mode,file):
    s=run(new,[mode,here/f'{file}.json',128])
    r=json.loads(s)
    f=out/f'{file}_{mode}_answer.json'
    f.write_text(s+'\n')
    need(run(old,["verify",here/f'{file}.json',f,256])=="ACCEPTED",f"independent replay {file} {mode}")
    return r

def nodes(p):
    if p[0]==0: return 1
    need(p[0]==2,"pure split node")
    return 1+nodes(p[3])+nodes(p[4])

a=result('native','basis_columns_miss',128)
need(a["status"]=="minimum" and a["width"]==[5,2] and a["direction"] in [[1,1,0],[-1,-1,0]],"combination beats all coordinate directions")
b=result('native','huge_prism',128)
D=5*(10**40+7)-2
need(b["status"]=="minimum" and b["width"]==[1,2] and b["direction"] in [[D,-3,-5],[-D,3,5]],"huge shear exact optimum")
need(nodes(verified('solve','huge_prism')['certificate'])==3,"native 67 branch returns 3 nodes")
need('model' in verified('elementary','coarse_cube'),"high energy integer rounding")
need(nodes(verified('elementary','huge_prism')['certificate'])<=2643,"low energy refutation")
