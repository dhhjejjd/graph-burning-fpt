#!/usr/bin/env python3
"""Reproducible diagnostics; not a substitute for the general theorems."""
import json
import subprocess
import sys
from pathlib import Path
import time
here=Path(__file__).resolve().parent
new,old=map(Path,sys.argv[1:3])
out=Path(sys.argv[3]) if len(sys.argv)>3 else here

def run(tool,args):
    start=time.monotonic()
    args=list(map(str,args))
    res=subprocess.run(["lean","--run",str(tool),*args],text=True,capture_output=True,timeout=90,check=True)
    print(f'{args[0]:14} {Path(args[1]).name:30} {time.monotonic()-start:.3f}s',flush=True)
    return res.stdout.strip()

def want(cond, label):
    if not cond: raise RuntimeError(label)

def result(mode,file):
    return json.loads(run(new,[mode,here/f'{file}.json']))

def replay(mode,file):
    p=here/f'{file}.json'
    raw=run(new,[mode,p])
    f=out/f'{file}_{mode}_answer.json'
    f.write_text(raw+'\n')
    want(run(old,['verify',p,f,256])=="ACCEPTED",file)
    return json.loads(raw)

def tree(p):
    if p[0]==0: return (1,1)
    want(p[0]==2,"not a pure split tree")
    a,n=tree(p[3]); b,m=tree(p[4])
    return (a+b+1,n+m)

def budget(t, wantswap_12,wantswap_23,wantdet):
    a=result('trace',t)
    want(a['finished'] and a['steps']<=a['budget'],"fuel exhausted")
    want(a['swap12']==wantswap_12 and a['swap23']==wantswap_23 and a['det']==wantdet,"determinant / swap regression")
    print(a,flush=True)

a0=result("trace","unit_tetra")
want(a0["budget"]==2 and a0["steps"]==2 and a0["finished"],"minimal positive potential")
budget("huge_prism",2,2,1)
budget("tet_253",0,1,-1)
budget("tet_325",1,0,-1)
a=result('minimum','huge_prism')
D=5*(10**40+7)-2
want(a['width']==[1,2] and a['direction'] in [[D,-3,-5],[-D,3,5]],"huge result")
c=result('minimum','basis_columns_miss')
want(c['width']==[5,2] and c['direction'] in [[1,1,0],[-1,-1,0]],"non-basis optimum")
want(result('minimum','flat3')['width']==[0,1],"affine optimum")
want(result('minimum','unbounded3')['status']=='unbounded',"unbounded status")
want(result('minimum','empty3')['status']=='rational-empty',"empty status")
want('model' in replay('elementary','coarse_cube'),"adjusted high-energy model")
want(tree(replay('elementary','empty3')['certificate'])==(1,1),"rational closure")
want(tree(replay('elementary','huge_prism')['certificate'])==(3,2),"large exact certificate")
want(tree(replay('elementary','flat3')['certificate'])[0]<=63,"affine budget")
want(tree(replay('sharp','huge_prism')['certificate'])==(3,2),"sharp route")
q=out/'graph_certified_optimum.json'
q.write_text(run(new,['optimize',here/'graph_edge_raw.json'])+'\n')
want(json.loads(q.read_text())['rounds']==2,'raw graph optimum')
want(run(old,['verify-optimum',here/'graph_edge_raw.json',q])=='ACCEPTED','full graph independent replay')
