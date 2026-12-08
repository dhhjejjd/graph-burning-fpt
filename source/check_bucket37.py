#!/usr/bin/env python3
"""CLI and independent adjacency regressions, not premises of the Lean theorems."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_compact_optimal import check_history, load, require
from check_adaptive_cert import check_dense

cli, root = map(lambda p: Path(p).resolve(), sys.argv[1:])

def call(*args, fail=False):
    r = subprocess.run(["lake", "env", "lean", "-j", "1", "--run", str(cli), *map(str,args)],
                       capture_output=True, text=True, timeout=100)
    if fail:
        require(r.returncode == 1 and not r.stdout.strip(), r.stdout + r.stderr)
        return None
    require(r.returncode == 0, r.stdout + r.stderr)
    return json.loads(r.stdout)

forest = root/"raw_forest_3222.json"
heawood = root/"raw_heawood_graph.json"
path = root/"raw_path_five_graph.json"
weighted = root/"weighted_strict_graph.json"
weights = root/"weighted_strict_weights.json"
empty = root/"raw_empty_graph.json"
for g,k,cap,extra,expected in (
    (forest,4,14,(),(False,37,14,37,79,114)),
    (forest,4,13,(),(False,37,13,37,None,None)),
    (forest,4,0,(),(False,64,0,64,0,0)),
    (heawood,3,15,(),(False,15,15,15,91,91)),
    (path,3,10,(),(True,10,1,5,2,2)),
    (weighted,3,1,(weights,),(False,1,1,1,0,0)),
    (empty,4,0,(),(True,0,0,0,0,0)),
):
    r = call("bucket-report",g,k,cap,*extra)
    s = call("bucket-reference",g,k,cap,*extra)
    fields = ("feasible","nodes","cachedFailures","queries","setTests")
    require(tuple(r[f] for f in fields) == tuple(s[f] for f in fields), (r,s))
    require(r["candidateTests"] == r["setTests"] <= s["candidateTests"], (r,s))
    measured = (*[r[f] for f in fields],s["candidateTests"])
    require(all(v is None or v == m for v,m in zip(expected,measured)), measured)
    print(f"{g.name}, k={k}, cap={cap}: feasible={r['feasible']}, nodes={r['nodes']}, "
          f"entries={r['cachedFailures']}, queries={r['queries']}, "
          f"candidates flat/bucket={s['candidateTests']}/{r['candidateTests']}, "
          f"set equality both={r['setTests']}",flush=True)

schedule = call("bucket-solve",path,3,0)
require(schedule == call("cache-cap-solve",path,3,0), schedule)
require(check_history(load(path),schedule["names"],3)==3, schedule)
require(call("bucket-solve",empty,4,0)=={"feasible":True,"names":[]}, "empty graph")
require(call("bucket-solve",weighted,3,1,weights)=={"feasible":False}, "weighted search")

with tempfile.TemporaryDirectory() as tmp:
    w = Path(tmp)/"schedule.json"
    for g,k,cap in ((heawood,4,0),(root/"raw_isolates_5.json",5,14)):
        r = call("bucket-wide-solve",g,cap)
        require(r == call("memory-wide-solve",g,cap) and r["rounds"]==k, r)
        check_dense(load(g),r)
        w.write_text(json.dumps(r,ensure_ascii=False),encoding="utf-8")
        require(call("verify",g,w)=={"accepted":True,"rounds":k}, r)
        print(f"{g.name} -> verified identical optimizer certificate at cap {cap}, optimum {k}",flush=True)
    w.write_text(json.dumps([["v2",1],["v2",2]]),encoding="utf-8")
    call("bucket-report",weighted,3,1,w,fail=True)
    call("bucket-solve",forest,5,1,fail=True)
    call("bucket-wide-solve",path,-1,fail=True)
    print("Rejected duplicate weights, over-limit row budget, negative cache capacity",flush=True)
