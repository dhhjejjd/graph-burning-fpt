#!/usr/bin/env python3
"""Original graph CLI evidence. General claims use Lean, not these regressions."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_compact_optimal import check_history, load, require
from check_adaptive_cert import check_dense

cli, root = map(lambda x: Path(x).resolve(), sys.argv[1:])

def call(*args, accept=True):
    out = subprocess.run(["lake","env","lean","-j","1","--run",str(cli),*(str(a) for a in args)],
                         text=True,capture_output=True,timeout=100)
    if not accept:
        require(out.returncode==1 and "error:" not in out.stdout,out.stdout+out.stderr)
        return
    require(out.returncode==0,out.stdout+out.stderr)
    return json.loads(out.stdout)

forest = root/"raw_forest_3222.json"
heawood = root/"raw_heawood_graph.json"
path = root/"raw_path_five_graph.json"
weighted = root/"weighted_strict_graph.json"
weights = root/"weighted_strict_weights.json"
empty = root/"raw_empty_graph.json"

for g,k,w,tally in (
  (forest,4,(),(False,37,14,37,114,79,306)),
  (heawood,3,(),(False,15,15,15,91,91,434)),
  (path,3,(),(True,10,1,5,2,2,5)),
  (weighted,3,(weights,),(False,1,1,1,0,0,27)),
  (empty,4,(),(True,0,0,0,0,0,0)),
):
    M=call("compact-report",g,k,*w)
    fields=("feasible","nodes","cachedFailures","queries","depthTests","setTests","oldTailBallPositions")
    require(tuple(M[z] for z in fields)==tally,str(M))
    P=call("prune-report",g,k,*w)
    require((P["feasible"],P["memoized"],P["cachedFailures"])==tally[:3],"full-key comparison changed")
    print(g.name,"compact-report",json.dumps(M,sort_keys=True),flush=True)

last=10**10
for cap,nodes,entries in ((0,64,0),(1,64,1),(4,64,4),(13,37,13),(14,37,14),(15,37,14)):
    R=call("cache-cap-report",forest,4,cap)
    require(R=={"cachedFailures":entries,"capacity":cap,"feasible":False,"nodes":nodes},str(R))
    require(nodes<=last and R["cachedFailures"]<=cap,"entry limit / monotonicity is false")
    last=nodes
    print("forest capacity",cap,"nodes",nodes,"entries",entries,flush=True)

for cap in (0,1,10):
    R=call("cache-cap-solve",path,3,cap)
    same=load(root/"path_five_generated_exact_three.json")["names"]
    require(R=={"feasible":True,"names":same},str(R))
    require(check_history(load(path),R["names"],3)==3,"bad schedule")
require(call("cache-cap-solve",weighted,3,100,weights)=={"feasible":False},"weighted negative failed")
require(call("cache-cap-solve",empty,4,0)=={"feasible":True,"names":[]},"empty graph boundary")
require(call("bounded-limit",path,3,0)["status"]=="unknown","node fuel was conflated with cache entries")
print("Zero memory still solves; zero node fuel can return unknown",flush=True)

with tempfile.TemporaryDirectory() as tmp:
    t=Path(tmp); f=t/"cert.json"
    for g,k in ((heawood,4),(root/"raw_isolates_5.json",5)):
        expected=call("wide-solve",g)
        for cap in (0,14):
            R=call("memory-wide-solve",g,cap)
            require(R==expected and R["rounds"]==k,"optimizer JSON changed")
            check_dense(load(g),R)
            f.write_text(json.dumps(R,ensure_ascii=False),encoding="utf-8")
            require(call("verify",g,f)=={"accepted":True,"rounds":k},"verifier failed")
            print(f"{g.name}: memory-wide cap {cap}, same optimum certificate {k}",flush=True)
    f.write_text(json.dumps([["v2",1],["v2",2]]),encoding="utf-8")
    call("compact-report",weighted,3,f,accept=False)
    call("cache-cap-report",forest,5,1,accept=False)
    call("cache-cap-solve",path,3,-1,accept=False)
    print("REJECTED duplicate weights, unsafe row budget and negative capacity",flush=True)
