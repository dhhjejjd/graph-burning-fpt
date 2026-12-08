#!/usr/bin/env python3
"""Direct end-to-end regression; general correctness comes from the Lean theorems."""
import copy
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from check_compact_optimal import check_history, load, require
from check_adaptive_cert import check_dense

cli, root = map(lambda x: Path(x).resolve(), sys.argv[1:])

def call(*args, accepted=True):
    r = subprocess.run(["lake","env","lean","-j","1","--run",str(cli),*(str(x) for x in args)],
                       text=True,capture_output=True,timeout=120)
    if not accepted:
        require(r.returncode == 1 and "error:" not in r.stdout,r.stdout+r.stderr)
        return
    require(r.returncode == 0,r.stdout+r.stderr)
    return json.loads(r.stdout)

with tempfile.TemporaryDirectory() as tmp:
    t=Path(tmp)
    output={}
    for stem,rounds,probes in [
        ("empty",0,0),("single_optimal",1,1),("two_isolates",2,1),
        ("path_five",3,3),("path_nine",3,3),("star_16",2,3),
        ("isolates_4",4,1),("isolates_5",5,2)
    ]:
        raw=root/f"raw_{stem}_graph.json" if stem in ("empty","single_optimal","two_isolates","path_five") else root/f"raw_{stem}.json"
        R=call("adaptive-stats",raw)
        C=R["certificate"]
        require(C["rounds"]==rounds and R["hardCalls"]==0 and R["probes"]==probes,
                f"{stem}: unexpectedly got {R}")
        check_dense(load(raw),C)
        out=t/"test.json";out.write_text(json.dumps(C,ensure_ascii=False),encoding="utf-8")
        require(call("verify",raw,out)=={"accepted":True,"rounds":rounds},"did not replay generated cert")
        output[stem]=(raw,C)
        print(f"{stem}: optimum {rounds}, probes {probes}, hard calls 0, original adjacency replay passed",flush=True)

    raw,C=output["path_five"]
    for name,patch in [
      ("zero forged",dict(rounds=0,names=[])),
      ("forged larger optimum",dict(rounds=4)),
      ("negative rounds",dict(rounds=-1)),
      ("giant rounds",dict(rounds=10**100)),
      ("repeated firing",dict(names=["甲","甲","戊"])),
      ("missing firing label",dict(names=["甲","丙","unknown"])),
      ("unknown lower",dict(lower="other")),
    ]:
        bad={**copy.deepcopy(C),**patch}
        f=t/"bad.json";f.write_text(json.dumps(bad,ensure_ascii=False),encoding="utf-8")
        call("verify",raw,f,accepted=False)
        print("REJECTED",name,flush=True)

    raw,C=output["isolates_5"]
    bad=copy.deepcopy(C)
    require(type(bad["lower"]) is dict,"isolates_5 did not use old-volume evidence")
    bad["lower"]["rounds"]=10**80
    f=t/"inner.json";f.write_text(json.dumps(bad),encoding="utf-8")
    require(call("verify",raw,f)=={"accepted":True,"rounds":5},"nested budget overrode certified outer budget")
    bad["rounds"]=4
    f.write_text(json.dumps(bad),encoding="utf-8")
    call("verify",raw,f,accepted=False)
    print("Nested certificate budget cannot change the outer optimum",flush=True)

    require(call("verify",root/"raw_heawood_graph.json",root/"heawood_pair_certificate.json")=={"accepted":True,"rounds":4},
            "backward compatible pair certificate refused")
    print("Legacy paired JSON still accepted",flush=True)
