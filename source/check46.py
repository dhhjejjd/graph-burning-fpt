#!/usr/bin/env python3
"""CLI regression checks; the universal statements are independent Lean proofs."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
cli = Path(sys.argv[1]).resolve()
generate = "--generate" in sys.argv[2:]

def run(*args, ok=True, limit=60):
    p = subprocess.run(["lean","--run",str(cli),*map(str,args)],
                       text=True,capture_output=True,timeout=limit)
    if (p.returncode==0) != ok:
        raise RuntimeError(f"{args}: {p.returncode}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def save(where, name, value):
    f = where/name
    f.write_text(json.dumps(value,separators=(",",":"))+"\n")
    return f

def shape(t):
    if t[0] in (0,3):
        return (1,1,1)
    if t[0]==1:
        n,l,d=shape(t[3])
        return (1+n,l,1+d)
    n,l,d=shape(t[3]); m,k,h=shape(t[4])
    return (1+n+m,l+k,1+max(d,h))

with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    tri = root/"window_triangle.json"
    tx = root/"request_x1.json"
    t0 = root/"request_x0.json"
    require(json.loads(run("inspect",tri,tx))=={"empty":False,"lo":[1,10],"hi":[9,5],"levels":[1,1]},"triangle projection")
    run("auto",tri,t0,ok=False)
    for args,name in [(("auto",tri,tx),"triangle_auto_proof.json"),(("dimension",tri),"triangle_dimension_proof.json")]:
        q = json.loads(run(*args))
        f = save(p,name,q)
        require(run("verify",tri,f,60)=="ACCEPTED","triangle proof replay")
        require(shape(q)[1]>=3,"triangle missing slice")
        if generate:
            save(root,name,q)
        print(name,shape(q),flush=True)
    bad = save(p,"bad_triangle.json",[0,[[0,1]]])
    run("verify",tri,bad,60,ok=False)
    for r in ("request_zero_normal.json","request_wrong_width.json"):
        run("inspect",tri,root/r,ok=False)

    ob = root/"oblique_parent.json"
    for stem,level,endpoints in (("oblique",0,[1,0]),("oblique_neg",-1,[0,-1])):
        req = root/f"request_{stem}.json"
        band = json.loads(run("inspect",ob,req))
        require(band["levels"]==endpoints,"wrong normalized signed projection")
        q = json.loads(run("auto",ob,req))
        require(shape(q)==(3,2,2) and q[2]==level,"wrong singleton split")
        require(run("verify",ob,save(p,stem+".json",q),10)=="ACCEPTED","oblique proof replay")
        if generate:
            save(root,stem+"_auto_proof.json",q)
    print("10^40 oblique and reflected sign, both 3 nodes",flush=True)

    feasible=save(p,"feasible.json",{"width":1,"rows":[{"terms":[[0,1]],"rhs":0},{"terms":[[0,-1]],"rhs":0}]})
    unbounded=save(p,"unbounded.json",{"width":1,"rows":[]})
    one=save(p,"one.json",{"normal":[1],"maxLevels":2})
    const_false=save(p,"const_false.json",{"width":0,"rows":[{"terms":[],"rhs":-1}]})
    run("dimension",feasible,ok=False)
    band=json.loads(run("inspect",unbounded,one))
    require(band=={"empty":False,"lo":None,"hi":None,"levels":None},"unbounded confused with empty")
    run("auto",unbounded,one,ok=False)
    q=json.loads(run("dimension",const_false))
    require(shape(q)==(1,1,1),"zero dimension leaf not immediate")
    require(run("verify",const_false,save(p,"zero.json",q),3)=="ACCEPTED","zero-dimensional replay")
    print("valid feasible, unbounded and zero-dimensional inputs separated",flush=True)

    raw=root/"graph_edge_raw.json"; plan=root/"graph_edge_positive.json"
    require(run("graph",raw,plan)=="ACCEPTED","edge graph positive and automatic negative")
    require(run("graph-mixed",raw,plan,root/"graph_edge_auto.json",40)=="ACCEPTED","edge mixed recipe")
    broken = save(p,"short_batch.json",json.loads((root/"graph_edge_auto.json").read_text())[:-1])
    run("graph-mixed",raw,plan,broken,40,ok=False)
    run("graph-lower",raw,2,ok=False)
    neg=json.loads(run("graph-lower",raw,1))
    require(len(neg)==8,"edge missing lower regimes")
    opt=json.loads(run("optimize",raw))
    require(opt["rounds"]==2 and len(opt["proofs"])==8,"edge full optimizer")
    cert=save(root if generate else p,"graph_edge_dim_optimum.json",opt)
    require(run("verify-optimum",raw,cert)=="ACCEPTED","edge optimum replay")
    opt["rounds"]=1
    run("verify-optimum",raw,save(p,"bad_optimum.json",opt),ok=False)
    print("edge raw optimizer -> replay accepted; eight lower-budget regimes",flush=True)
