#!/usr/bin/env python3
"""Independent regression using libz3 only to propose exact integer vectors."""
import json
import math
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from compact_z3_demo import solve
from check_compact_optimal import check_history

cli, root = (Path(p).resolve() for p in sys.argv[1:])

def need(ok, *reason):
    if not ok:
        raise RuntimeError(reason)

def call(*args, fail=False):
    p = subprocess.run(["lake", "env", "lean", "-j", "1", "--run", str(cli), *map(str,args)],
                       capture_output=True, text=True, timeout=100)
    if fail:
        need(p.returncode==1 and not p.stdout.strip(),p.stdout,p.stderr,args)
        return None
    need(p.returncode==0,p.stdout,p.stderr,args)
    return json.loads(p.stdout)

def positive(mat):
    model=solve(mat)
    need(model is not None, "Expected a usable positive model")
    A=mat[model["branch"]]
    v=model["values"]
    need(len(v)==A["width"] and all(sum(v[j]*k for j,k in row["terms"])<=row["rhs"]
          for row in A["rows"]), "external vector failed independent integer evaluation")
    return model

def write(p,x):
    p.write_text(json.dumps(x,ensure_ascii=False,separators=(",",":"))+"\n",encoding="utf-8")

def fixture(p,x):
    if os.environ.get("THIN_WRITE_FIXTURES")=="1":
        write(p,x)

def read(p):
    return json.loads(p.read_text(encoding="utf-8"))

def check_expanded(G,wire):
    h,m=G["h"],G["m"]
    adj={(0,i):set() for i in range(h)}
    for e,(a,b,L) in enumerate(G["edges"]):
        path=[(0,a),*((1,e,x) for x in range(1,L)),(0,b)]
        for x,y in zip(path,path[1:]):
            adj.setdefault(x,set()).add(y); adj.setdefault(y,set()).add(x)
    need(len(wire)<=m)
    burned=set()
    for x in map(tuple,wire):
        need(x in adj and x not in burned,"invalid physical ignition",x,burned)
        burned |= {x} | {y for v in burned for y in adj[v]}
    need(burned==set(adj),"replay missed vertices",burned,adj)

with tempfile.TemporaryDirectory() as tmp:
    tmp=Path(tmp)
    cert=tmp/"model.json"; hist=tmp/"history.json"; damaged=tmp/"damaged.json"
    if os.environ.get("THIN_PHASE","all") in ("all","square"):
        mixed=root/"thin38_cycle_graph.json"
        M=call("export",mixed)
        D=call("describe",mixed)
        need(D=={"markers":2,"corridors":2,"effectiveCorridors":1,"originalEdgeIds":[1],"cases":26},D)
        need(len(M)==26)
        need((sum((2+2)**q for q in range(3))*math.factorial(2)*3)==126)
        W=positive(M)
        write(cert,W)
        fixture(root/"thin38_cycle_model.json",W)
        need(M[W["branch"]]==call("case",mixed,W["branch"]),W)
        d=call("decode",mixed,cert)
        need(d["effectiveEdges"]==[1] and d["shortGapColumns"]==0 and len(d["gaps"])==1 and d["cut"]==1,d)
        pack=call("plan",mixed,cert,2)
        rr=[r for r,_ in d["slots"][0] if r>=0]
        need(pack["ordinary"][0]["radii"]==rr,pack)
        wire=call("fire",mixed,cert,4)
        write(hist,wire); fixture(root/"thin38_cycle_history.json",wire)
        need(call("verify",mixed,hist,4)=={"accepted":True})
        check_expanded(read(mixed),wire)
        print("Square: 126 old cases -> 26; positive model preserves the selected small slots; true replay",wire,flush=True)

        for bad in ({**W,"values":W["values"]+[0]},{**W,"branch":len(M)},
                    {**W,"values":[0]*len(W["values"])}):
            write(damaged,bad)
            call("decode",mixed,damaged,fail=True)
        call("fire",mixed,cert,3,fail=True)
        call("plan",mixed,cert,1,fail=True)
        call("case",mixed,26,fail=True)
        print("Rejected out-of-range case, overwide or zero vector, and both expansion limits",flush=True)

    if os.environ.get("THIN_PHASE","all") in ("all","raw"):
        raw=root/"thin38_raw_graph.json"
        info=call("raw-describe",raw)
        need(info["cases"]==26 and info["effectiveCorridors"]==1,info)
        r=positive([call("raw-case",raw,3)])
        r["branch"]=3
        write(cert,r); fixture(root/"thin38_raw_model.json",r)
        ns=call("raw-fire",raw,cert,4)
        fixture(root/"thin38_raw_history.json",ns)
        need(check_history(read(raw),ns,2)==2)
        empty=tmp/"empty.json"
        write(empty,{"vertices":[],"edges":[],"m":0})
        E=call("raw-export",empty)
        need(E==[{"width":0,"rows":[]}],E)
        write(cert,{"branch":0,"values":[]})
        need(call("raw-fire",empty,cert,0)==[])
        write(cert,{"branch":1,"values":[]})
        call("raw-fire",empty,cert,0,fail=True)
        print("Raw graph: original names replayed; unique dummy branch for the empty graph",ns,flush=True)

    if os.environ.get("THIN_PHASE","all") in ("all","tail"):
        large=root/"thin38_tail_graph.json"
        d=call("describe",large)
        need(d=={"markers":3,"corridors":4,"effectiveCorridors":2,"originalEdgeIds":[1,3],"cases":936},d)
        # q=0 has six choices; branch 6 is the first marker with a cut-0 plan.
        g=positive([call("case",large,6)])
        g["branch"]=6
        write(cert,g); fixture(root/"thin38_tail_model.json",g)
        T=call("plan",large,cert,3200)
        D=T["model"]
        need(D["cut"]==0 and [x["edge"] for x in T["ordinary"]]==[1,3],D)
        missing={s["r"] for s in D["sources"]}
        actual={x["edge"]:x["d"] for x in D["gaps"]}
        expect=4200000-2*D["sources"][0]["r"]
        need(actual=={1:expect,3:expect},D)
        seen=[]
        for row in T["ordinary"]:
            s=sum(2*i+1 for i in row["radii"])
            need(row["capacity"]==s and s>=actual[row["edge"]],row["edge"],s)
            seen+=row["radii"]
        need(len(seen)==len(set(seen)) and set(seen)==set(range(3200))-missing)
        need(T["ordinary"][0]["capacity"]==expect)
        call("fire",large,cert,3200,fail=True)
        fixture(root/"thin38_tail_plan.json",T)
        print("Two-tail plan without graph expansion; full original edge IDs",list(actual),
              "gaps",actual,"mass",[row["capacity"] for row in T["ordinary"]],flush=True)
    if os.environ.get("THIN_PHASE","all") in ("all","short"):
        short=root/"thin38_short_only_graph.json"
        desc=call("describe",short)
        need(desc["cases"]==7 and desc["effectiveCorridors"]==0,desc)
        p=positive([call("case",short,1)])
        p["branch"]=1
        fixture(root/"thin38_short_only_model.json",p)
        write(cert,p)
        X=call("plan",short,cert,2)
        need(X["ordinary"]==[] and X["model"]["gaps"]==[], X)
        w=call("fire",short,cert,2)
        fixture(root/"thin38_short_only_history.json",w)
        write(hist,w)
        need(call("verify",short,hist,2)=={"accepted":True})
        check_expanded(read(short),w)
        print("Nonempty p=0 graph: seven matrices, no gap/ordinary bins, accepted history.",flush=True)
