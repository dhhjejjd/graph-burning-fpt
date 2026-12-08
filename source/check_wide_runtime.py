#!/usr/bin/env python3
"""CLI regression for the optional four-round preprobe and raw bounded solver."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from check_adaptive_cert import check_dense
from check_pair_certificate import check as check_pair
from check_compact_optimal import load,require,check_history

cli,root=map(lambda x:Path(x).resolve(),sys.argv[1:])

def call(*args,accepted=True):
    r=subprocess.run(["lake","env","lean","-j","1","--run",str(cli),*(str(p) for p in args)],
                     text=True,capture_output=True,timeout=120)
    if not accepted:
        require(r.returncode==1 and "error:" not in r.stdout,r.stdout+r.stderr)
        return
    require(r.returncode==0,r.stdout+r.stderr)
    return json.loads(r.stdout)

with tempfile.TemporaryDirectory() as tmp:
    t=Path(tmp); f=t/"wide.json"; certs={}
    for tag,k,p in [
      ("raw_heawood_graph.json",4,3),("raw_path_forest_322.json",4,3),
      ("connected_target_graph.json",4,3),("raw_edge_three_isolates.json",4,3),
      ("raw_path_five_graph.json",3,3),("raw_isolates_4.json",4,2),
      ("raw_isolates_5.json",5,1),("raw_isolates_6.json",6,2)
    ]:
        g=root/tag; R=call("wide-stats",g); C=R["certificate"]
        require(C["rounds"]==k and R["probes"]==p and R["hardCalls"]==0,str(R))
        check_dense(load(g),C)
        f.write_text(json.dumps(C,ensure_ascii=False),encoding="utf-8")
        require(call("verify",g,f)=={"accepted":True,"rounds":k},"wide certificate replay rejected")
        certs[tag]=C
        print(f"{tag}: optimum {k}, probes {p}, hard calls 0, original adjacency replay passed",flush=True)

    g=root/"raw_heawood_graph.json"
    require(call("bounded-solve",g,3)=={"feasible":False},"Heawood is not three-round feasible")
    B=call("bounded-solve",g,4)
    require(B["feasible"] and check_history(load(g),B["names"],len(B["names"]))==4,"bad constructed history")
    Q=call("solve-exact-four",g);C=Q["certificate"]
    require(Q["optimumFour"],"exact-four certificate not constructed")
    check_pair(load(g),C)
    f.write_text(json.dumps(C,ensure_ascii=False),encoding="utf-8")
    require(call("verify",g,f)=={"accepted":True,"rounds":4},"exact-four certificate failed")
    require(call("solve-exact-four",root/"raw_path_five_graph.json")=={"optimumFour":False},"optimum-three not excluded")
    require(call("solve-exact-four",root/"raw_isolates_5.json")=={"optimumFour":False},"optimum-five not excluded")
    print("Exact-four generation: accepted Heawood, excluded optima below and above four",flush=True)

    bad={**certs["raw_heawood_graph.json"],"lower":"four"}
    f.write_text(json.dumps(bad,ensure_ascii=False),encoding="utf-8")
    call("verify",g,f,accepted=False)
    call("bounded-solve",g,10**100,accepted=False)
    print("REJECTED fixed-four proof at wrong budget and oversized raw command",flush=True)
