#!/usr/bin/env python3
"""Fixed-fixture regressions; universality is proved in Lean, not by this file."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_compact_optimal import check_history, load, require
from check_adaptive_cert import check_dense

cli, root = map(lambda x: Path(x).resolve(), sys.argv[1:])

def call(*args, accept=True):
    r = subprocess.run(["lake","env","lean","-j","1","--run",str(cli),*(str(a) for a in args)],
                       text=True,capture_output=True,timeout=100)
    if not accept:
        require(r.returncode==1 and "error:" not in r.stdout,r.stdout+r.stderr)
        return
    require(r.returncode==0,r.stdout+r.stderr)
    return json.loads(r.stdout)

forest=root/"raw_forest_3222.json"; heawood=root/"raw_heawood_graph.json"
path=root/"raw_path_five_graph.json"; empty=root/"raw_empty_graph.json"
isolates5=root/"raw_isolates_5.json"; isolates4=root/"raw_isolates_4.json"
weighted=root/"weighted_strict_graph.json"; weights=root/"weighted_strict_weights.json"

for graph,b,w,expected in (
    (forest,4,(),(False,7381,64,64,37)),
    (heawood,3,(),(False,2955,15,15,15)),
    (weighted,3,(weights,),(False,820,10,1,1)),
    (path,3,(),(True,20,10,10,10)),
    (empty,4,(),(True,0,0,0,0)),
):
    M=call("prune-report",graph,b,*w)
    values=tuple(M[h] for h in ("feasible","plain","cardinality","withWeights","memoized"))
    require(values==expected,f"{graph.name}: {M}")
    print(graph.name,"prune-report",json.dumps(M,sort_keys=True),flush=True)

for graph,b,fuel,weights_,status,nodes,left in (
    (forest,4,63,(),"unknown",63,0), (forest,4,64,(),"infeasible",64,0),
    (forest,4,65,(),"infeasible",64,1), (path,3,9,(),"unknown",9,0),
    (path,3,10,(),"feasible",10,0),
    (weighted,3,0,(weights,),"unknown",0,0),
    (weighted,3,1,(weights,),"infeasible",1,0),
    (empty,4,0,(),"feasible",0,0),
):
    R=call("bounded-limit",graph,b,fuel,*weights_)
    require((R["status"],R["nodes"],R["remaining"])==(status,nodes,left),str(R))
    if status=="feasible":
        ns=R["names"]; require(check_history(load(graph),ns,len(ns))<=b,"illegal returned history")
        if graph==path:
            require(ns==load(root/"path_five_generated_exact_three.json")["names"],
                    "first-success canonical history changed relative to round 33")
    else:
        require("names" not in R,"unknown or negative answer should not carry names")
    print(f"{graph.name}: budget {b}, fuel {fuel}, {status}, {nodes} used, {left} left",flush=True)

with tempfile.TemporaryDirectory() as td:
    t=Path(td); f=t/"generated.json"
    for g,fuel,route,k,ref in (
        (path,0,"unknown-used-adaptive",3,"adaptive-stats"),
        (heawood,1000,"feasible",4,"wide-stats"),
        (isolates5,1,"refuted",5,"wide-stats"),
        (isolates4,0,"skipped",4,"wide-stats"),
    ):
        R=call("capped-wide-stats",g,fuel)
        C=R["certificate"]
        require(R["route"]==route and C["rounds"]==k and R["cappedSeedNodes"]<=fuel,str(R))
        refR=call(ref,g)
        require((C,R["coreProbes"],R["hardCalls"])==(refR["certificate"],refR["probes"],refR["hardCalls"]),
                "observable reference policy changed")
        check_dense(load(g),C)
        f.write_text(json.dumps(C,ensure_ascii=False),encoding="utf-8")
        require(call("verify",g,f)=={"accepted":True,"rounds":k},"capped optimizer certificate rejected")
        print(f"{g.name}: {route}, optimum {k}, seed nodes {R['cappedSeedNodes']}, hard calls {R['hardCalls']}",flush=True)

    f.write_text(json.dumps([["v2",1],["v2",1]]),encoding="utf-8")
    call("prune-report",weighted,3,f,accept=False)
    call("bounded-limit",path,3,-1,accept=False)
    call("bounded-limit",path,10**90,4,accept=False)
    call("prune-report",path,5,accept=False)
    print("REJECTED duplicate weights, negative fuel, and unbounded row budgets",flush=True)
