"""Integration regressions. The Lean theorems, not these cases, prove correctness."""
from pathlib import Path
import json
import os
import shlex
import subprocess
import sys
import tempfile

from band_reference import Z3, conjunction, disjunction, eq, geometry, mark_distances
from fast_band_reference import guard_choices, thresholds

root = Path(__file__).resolve().parent
runner = shlex.split(os.environ.get("FAST42_LEAN", "lake env lean -j 1 --run"))
target = Path(sys.argv[1] if len(sys.argv)>1 else root/"FastRunCli.lean").resolve()

def need(p,*args):
    if not p:
        raise RuntimeError(args)

def invoke(*args, reject=False):
    p = subprocess.run([*runner,str(target),*map(str,args)],capture_output=True,text=True,timeout=180)
    if reject:
        need(p.returncode==1 and not p.stdout.strip(),args,p.returncode,p.stdout,p.stderr)
        return p.stderr.strip()
    need(p.returncode==0,args,p.returncode,p.stdout,p.stderr)
    return json.loads(p.stdout)

def save(path,v):
    path.write_text(json.dumps(v,ensure_ascii=False,separators=(",",":"))+"\n",encoding="utf-8")

def stable(name,v):
    if os.environ.get("FAST42_SAVE")=="1":
        save(root/name,v)

def giant(tmp):
    m=10**40
    X,Q,T=thresholds(5,1)
    exact=(1,X+16,X+17,10**60,10**60+5)
    E=[(0,1,1),(0,0,exact[0]+5),(0,0,exact[1]+5),(1,2,1),
        (0,0,exact[2]+5),(0,0,exact[3]+5),(0,0,exact[4]+5)]
    ids=(1,2,4,5,6)
    need(X<exact[1]<exact[2]<T<exact[3],X,T)
    G={"h":3,"m":m,"edges":E}
    projection={"specials":[{"center":[0,0],"radius":2}]}
    uppers=[v+2 for v in exact]
    names,common,menus=geometry(3,m,E,ids,mark_distances(3,E),[("mark",0)])
    branches=[disjunction(conjunction(option) for option in menu) for menu in menus]
    pins=[eq("x0",0),eq("r0",2),*(eq(f"d{j}",d) for j,d in enumerate(uppers))]
    oracle=Z3()
    candidates=guard_choices(m,1,((0,uppers[0]),),(1,2),(3,4),X,X,T)
    need(any(oracle(names,common+branches+pins+guard) for guard in candidates),"accepted mixed fast model")
    projection["solver_upper_gaps"]=uppers
    st=tmp/"src.json"; gf=tmp/"net.json"; cert=tmp/"doc.json"; bad=tmp/"bad.json"
    save(st,projection); save(gf,G)
    W=invoke("plan",gf,st); save(cert,W)
    need(W["edge_ids"]==list(ids) and W["specials"]==projection["specials"], W)
    rows=W["effective_rows"]
    capacity=[sum(b*b-a*a for a,b in rs) for rs in rows]
    need(capacity[:-1]==list(exact[:-1]) and capacity[-1]>=exact[-1],capacity)
    bands=sorted([(2,3),*(tuple(r) for row in rows for r in row)])
    need(bands[0][0]==0 and bands[-1][1]==m,"full selected support")
    need(all(a<b and b==d for (a,b),(d,e) in zip(bands,bands[1:])),"disjoint consecutive intervals")
    need(invoke("check",gf,cert)=={"accepted":True})
    for e in (5,6):
        for pos in (3,E[e][2]-1-2):
            w=invoke("query","point",gf,cert,e,pos)
            need(w["center"][:2]==[1,e] and abs(w["center"][2]-pos)<=w["radius"],w)
    invoke("query","fire",gf,cert,10**9,reject=True)
    save(bad,{**W,"edge_ids":[2,1,4,5,6]})
    invoke("check",gf,bad,reject=True)
    save(bad,{**W,"effective_rows":[rows[0],[],*rows[2:]]})
    invoke("check",gf,bad,reject=True)
    save(bad,{**projection,"specials":[{"center":[1,1,0],"radius":2}]})
    invoke("plan",gf,bad,reject=True)
    save(bad,{**projection,"specials":projection["specials"]*2})
    invoke("plan",gf,bad,reject=True)
    stable("fast42_giant_graph.json",G)
    stable("fast42_giant_projection.json",projection)
    stable("fast42_giant_sparse.json",W)
    print("Accepted relaxed 5-demand source model; verified exact gaps, capacities, 4 endpoint queries, and",len(bands),"interval records",flush=True)

def raw(tmp):
    gf=root/"thin38_raw_graph.json"
    known=json.loads((root/"thin39_raw_plan.json").read_text())
    projection={"specials":known["plan"]["specials"]}
    st=tmp/"src.json"; cert=tmp/"doc.json"
    save(st,projection)
    W=invoke("raw-plan",gf,st)
    save(cert,W)
    need(invoke("raw-check",gf,cert)=={"accepted":True},W)
    save(cert,{**W,"compression":{**W["compression"],"positions":[[0,0]]}})
    invoke("raw-check",gf,cert,reject=True)
    stable("fast42_raw_projection.json",projection)
    stable("fast42_raw_plan.json",W)
    print("Original named graph plan accepted; tampered compression rejected",flush=True)

with tempfile.TemporaryDirectory() as d:
    tmp=Path(d)
    mode=os.environ.get("FAST42_CASE","all")
    if mode in ("all","raw"):
        raw(tmp)
    if mode in ("all","giant"):
        giant(tmp)
