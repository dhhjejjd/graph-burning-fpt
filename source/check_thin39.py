#!/usr/bin/env python3
"""Graph/interval CLI regression; neither Z3 nor assertions constitute proofs."""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from compact_z3_demo import solve
from check_compact_optimal import check_history

cli, matrix_cli, root = (Path(p).resolve() for p in sys.argv[1:])
mode=os.environ.get("THIN39_PHASE","all")

def need(ok,*msg):
    if not ok:
        raise ValueError(msg)

def call(*args, reject=False, matrix=False):
    p=subprocess.run(["lake","env","lean","-j","1","--run",str(matrix_cli if matrix else cli),*map(str,args)],
                     text=True,capture_output=True,timeout=100)
    if reject:
        need(p.returncode==1 and p.stdout.strip()=="",args,p.stdout,p.stderr)
        return p.stderr.strip()
    need(p.returncode==0,args,p.stdout,p.stderr)
    return json.loads(p.stdout)

def write(p,x):
    p.write_text(json.dumps(x,ensure_ascii=False,separators=(",",":"))+"\n",encoding="utf-8")
def save(name,x):
    if os.environ.get("THIN39_WRITE_FIXTURES")=="1":
        write(root/name,x)
def read(p):
    return json.loads(p.read_text(encoding="utf-8"))
def proposed_matrix(g,j,cmd="case"):
    A=call(cmd,g,j,matrix=True)
    M=solve([A])
    need(M is not None,"expected a positive model for known instance")
    vs=M["values"]
    need(len(vs)==A["width"])
    need(all(sum(vs[i]*v for i,v in row["terms"])<=row["rhs"] for row in A["rows"]))
    return {"branch":j,"values":vs}

with tempfile.TemporaryDirectory() as dir:
    dir=Path(dir); mfile=dir/"model.json"; pfile=dir/"plan.json"; wrong=dir/"wrong.json"
    if mode in ("all","giant"):
        graph=root/"thin39_giant_graph.json"
        meta=call("describe",graph,matrix=True)
        need(meta["originalEdgeIds"]==[1,3] and meta["effectiveCorridors"]==2,meta)
        model=proposed_matrix(graph,6)
        write(mfile,model); save("thin39_giant_model.json",model)
        P=call("plan",graph,mfile); write(pfile,P); save("thin39_giant_plan.json",P)
        G=read(graph)
        need(P["m"]==10**40 and P["vertices"]>10**60)
        need(P["rows"][0]==[] and P["rows"][2]==[] and len(P["rows"])==4)
        (a,)=P["specials"]
        need(a["center"]==[0,0] and a["radius"]>=2,a)
        runs=[tuple(pair) for row in P["rows"] for pair in row]
        all_r=sorted(runs+[(a["radius"],a["radius"]+1)])
        need(all(0<=lo<hi<=P["m"] for lo,hi in all_r))
        need(all(b==c for (a,b),(c,d) in zip(all_r,all_r[1:])))
        need(all_r[0][0]==0 and all_r[-1][1]==P["m"])
        capacity=lambda rows:sum(hi*hi-lo*lo for lo,hi in rows)
        gap1=G["edges"][1][2]-1-2*a["radius"]
        gap3=G["edges"][3][2]-1-2*a["radius"]
        need(capacity(P["rows"][1])==gap1 and capacity(P["rows"][3])>=gap3)
        need(call("check",graph,pfile)=={"accepted":True})
        # Query the first and last point of each uncovered interval without expanding.
        for e in (1,3):
            for x in (a["radius"]+1,G["edges"][e][2]-a["radius"]-1):
                q=call("cert","point",graph,pfile,e,x)
                r=q["radius"]
                need(q["center"][:2]==[1,e] and abs(q["center"][2]-x)<=r,q)
                need(any(lo<=r<hi for lo,hi in P["rows"][e]),q)
                need(call("model","center",graph,mfile,r)==q["center"],q)
        need(call("cert","center",graph,pfile,a["radius"])==[0,0])
        call("cert","point",graph,pfile,0,0,reject=True)
        call("cert","center",graph,pfile,P["m"],reject=True)
        call("cert","fire",graph,pfile,10**6,reject=True)
        bad={**P,"vertices":P["vertices"]+1}; write(wrong,bad)
        need("vertex count" in call("check",graph,wrong,reject=True))
        bad={**P,"rows":[list(x) for x in P["rows"]]}
        bad["rows"][1].append(bad["rows"][1][0]); write(wrong,bad)
        call("check",graph,wrong,reject=True)
        bad={**P,"rows":[[],[],[],P["rows"][3]]}; write(wrong,bad)
        call("check",graph,wrong,reject=True)
        print(f"Giant: {P['vertices']} vertices, m={P['m']}, bands per corridor {[len(x) for x in P['rows']]}; four endpoint queries and exact range conservation",flush=True)

    if mode in ("all","small"):
        graph=root/"thin38_cycle_graph.json"; m=root/"thin38_cycle_model.json"
        P=call("plan",graph,m); write(pfile,P); save("thin39_cycle_plan.json",P)
        need(call("check",graph,pfile)=={"accepted":True})
        flat=call("cert","fire",graph,pfile,4)
        need(flat==read(root/"thin38_cycle_history.json"))
        # Short-only input: a spare radius on a zero-gap edge is forbidden
        # by the new canonical checker, even if the plain capacity holds.
        graph=root/"thin38_short_only_graph.json"; m=root/"thin38_short_only_model.json"
        P=call("plan",graph,m); write(pfile,P); need(call("check",graph,pfile)=={"accepted":True})
        need(P["rows"]==[[]])
        available=set(range(P["m"]))-{s["radius"] for s in P["specials"]}
        need(available,P)
        r=min(available)
        bad={**P,"rows":[[[r,r+1]]]}; write(wrong,bad)
        need("without interior" in call("check",graph,wrong,reject=True))
        # The special's physical location has not changed: the alias is rejected on shape.
        need(P["specials"][0]["center"]==[0,0],P)
        bad={**P,"specials":[{**P["specials"][0],"center":[1,0,0]}]}; write(wrong,bad)
        need("noncanonical" in call("check",graph,wrong,reject=True))
        print("Small plans replay identically to Round 38; reject short-edge ordinary row and coordinate-zero alias",flush=True)

    if mode in ("all","raw"):
        raw=root/"thin38_raw_graph.json"; m=root/"thin38_raw_model.json"
        P=call("raw-plan",raw,m); write(pfile,P); save("thin39_raw_plan.json",P)
        need(call("raw-check",raw,pfile)=={"accepted":True})
        ns=call("raw-fire",raw,m,4)
        need(check_history(read(raw),ns,2)==2 and ns==read(root/"thin38_raw_history.json"))
        bad={**P,"compression":{**P["compression"],"positions":[[0,0]]}}
        write(wrong,bad); need("compression" in call("raw-check",raw,wrong,reject=True))
        raw=root/"thin39_raw_one_giant.json"
        M=proposed_matrix(raw,1,"raw-case")
        write(mfile,M); save("thin39_raw_one_giant_model.json",M)
        ns=call("raw-fire",raw,mfile,1)
        need(ns==["唯"])
        print("Raw header recomputed and tamper rejected; m=10^40 single vertex fires within explicit vertex cap one",flush=True)

    if mode in ("all","sparse"):
        graph=root/"thin39_giant_graph.json"; model=root/"thin39_giant_model.json"
        W=call("sparse-plan",graph,model)
        write(pfile,W); save("thin39_giant_sparse_plan.json",W)
        F=read(root/"thin39_giant_plan.json")
        need(W["version"]==1 and W["edge_ids"]==[1,3],W["edge_ids"])
        need(W["effective_rows"]==[F["rows"][1],F["rows"][3]])
        need("rows" not in W)
        need(call("sparse-check",graph,pfile)=={"accepted":True})
        first=W["specials"][0]["radius"]+1
        q=call("sparse","point",graph,pfile,1,first)
        need(q["center"][:2]==[1,1] and abs(q["center"][2]-first)<=q["radius"],q)
        for field,val,error in (("edge_ids",[3,1],"edge ids"),("effective_rows",[],"number of effective"),
                                ("version",2,"unsupported sparse")):
            write(wrong,{**W,field:val})
            need(error in call("sparse-check",graph,wrong,reject=True))
        print("Sparse wire sends only rows 1 and 3; independent point query and id/version/row-count rejection",flush=True)
