#!/usr/bin/env python3
"""CLI and certificate round-trip diagnostics, not universal proofs."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
cli = Path(sys.argv[1]).resolve()
generate = "--generate" in sys.argv[2:]

def run(*args, ok=True, limit=100):
    p = subprocess.run(["lean", "--run", str(cli), *map(str,args)],
                       capture_output=True, text=True, timeout=limit)
    if (p.returncode == 0) != ok:
        raise RuntimeError(f"{args}: {p.returncode}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()

def require(x, message):
    if not x:
        raise RuntimeError(message)

def save(folder, name, obj):
    p = folder / name
    p.write_text(json.dumps(obj,separators=(",",":"))+"\n")
    return p

def shape(t):
    if t[0] in (0,3):
        return (1,1,1)
    if t[0]==1:
        n,l,d = shape(t[3])
        return (n+1,l,d+1)
    n,l,d = shape(t[3]); m,k,h = shape(t[4])
    return (n+m+1,l+k,1+max(d,h))

with TemporaryDirectory() as td:
    p=Path(td)
    write=root if generate else p

    half=root/"oblique_parent.json"
    H=json.loads(run("choose",half))
    require(H["normal"] in [[1,-1],[-1,1]] and H["score"]==[0,[0,1]], "unexpected half equality score")
    q=json.loads(run("adaptive",half))
    require(shape(q)==(3,2,2),"oblique split not recovered automatically")
    require(run("verify",half,save(write,"half_adaptive_proof.json",q),10)=="ACCEPTED","giant oblique replay")
    print("10^40 half-equation: automatic 3 nodes, 2 leaves, depth 2",flush=True)

    for name, expected, tight in [("chain_boxed",57,4),("chain_unbounded",39,4)]:
        A=root/(name+".json")
        c=json.loads(run("choose",A))
        require(c["score"]==[1,[0,1]],"first chain slice should have one integer level")
        q=json.loads(run("adaptive",A))
        n,l,_=shape(q)
        require(4<=l<=6 and n<=expected,"chain shape")
        path=save(write,name+"_proof.json",q)
        require(run("verify",A,path,100)=="ACCEPTED","chain replay")
        rows=json.loads(run("tight",A))["rows"]
        require(len(rows)==tight,"exact tight row extraction")
        print(name,shape(q),"with",len(rows),"tight input rows",flush=True)

    skew=root/"skew_small.json"
    info=json.loads(run("choose",root/"skew_huge.json"))
    require(info["score"][0]>=3*10**40,"bad width score on large skew matrix")
    sq=json.loads(run("adaptive",skew))
    require(shape(sq)[1]>=14,"adaptive skew lower bound")
    require(run("verify",skew,save(write,"skew_adaptive_proof.json",sq),200)=="ACCEPTED","skew adaptive replay")
    ob=root/"request_oblique.json"
    oq=json.loads(run("supplied",root/"skew_huge.json",ob))
    require(shape(oq)==(3,2,2),"derived oblique slab should need one split")
    require(run("verify",root/"skew_huge.json",save(write,"skew_oblique_proof.json",oq),12)=="ACCEPTED","large oblique replay")
    print("skew triangle:",shape(sq),"at b=4; supplied oblique proof at b=10^40 has 3 nodes",flush=True)

    run("adaptive",root/"feasible_unbounded.json",ok=False)
    bad=save(p,"bad_indices.json",{"width":1,"rows":[{"terms":[[1,1]],"rhs":0}]})
    run("choose",bad,ok=False)
    run("adaptive",bad,ok=False)
    tampered=save(p,"corrupt_proof.json",[0,[[0,1]]])
    run("verify",half,tampered,40,ok=False)

    raw=root/"graph_edge_raw.json"
    g=json.loads(run("optimize",raw))
    require(g["rounds"]==2 and len(g["proofs"])==8,"wrong graph optimum")
    file=save(write,"edge_adaptive_optimum.json",g)
    require(run("verify-optimum",raw,file)=="ACCEPTED","graph optimum replay")
    g["proofs"].pop()
    run("verify-optimum",raw,save(p,"missing_case.json",g),ok=False)
    print("raw edge graph: optimum 2, 8 lower cases, independent replay accepted",flush=True)
