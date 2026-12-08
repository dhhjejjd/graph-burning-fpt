#!/usr/bin/env python3
"""Interface regressions. The universal guarantees are proved by Lean."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_compact_optimal import check_history, load, require
from check_pair_certificate import check as check_pair

cli, here = (Path(x).resolve() for x in sys.argv[1:])
def call(*args, expected=True):
    p = subprocess.run(["lake","env","lean","-j","1","--run",str(cli),*(str(x) for x in args)],
                       text=True,capture_output=True,timeout=160)
    if not expected:
        require(p.returncode==1 and "error:" not in p.stdout,p.stdout+p.stderr)
        return
    require(p.returncode==0,p.stdout+p.stderr)
    return json.loads(p.stdout)

with tempfile.TemporaryDirectory() as td:
    t = Path(td)
    for stem,k,probes,hard in (("empty",0,0,0),("single_optimal",1,1,1)):
        graph=here/f"raw_{stem}_graph.json"
        out=call("solve-stats",graph)
        require(out["certificate"]["rounds"]==k,"wrong optimum")
        require((out["probes"],out["hardCalls"])==(probes,hard),"wrong call counts")
        cert=t/"opt.json"
        cert.write_text(json.dumps(out["certificate"]),encoding="utf-8")
        require(call("verify",graph,cert)=={"accepted":True,"rounds":k},"returned certificate did not replay")
        print(f"{stem}: optimum {k}, {probes} probes, {hard} hard calls",flush=True)
    probe=call("probe-info",here/"raw_path_five_graph.json",2)
    require(probe=={"hardCalls":0,"result":"target-volume"},"simple fast-path probe invoked backend")
    print("path five at budget two: rejected before the original solver",flush=True)
    for graph,cert in (("raw_heawood_graph.json","heawood_pair_certificate.json"),
                       ("raw_path_forest_322.json","forest_322_pair_certificate.json"),
                       ("connected_target_graph.json","connected_target_pair_certificate.json")):
        raw_path, cert_path = here/graph, here/cert
        raw, C=load(raw_path),load(cert_path)
        check_pair(raw,C)
        require(call("profile",raw_path,3)["blocked"] is False,"ordinary profile unexpectedly rejects")
        require(call("pair-profile",raw_path,3)=={"blocked":True},"pair should reject")
        require(call("verify",raw_path,cert_path)=={"accepted":True,"rounds":4},"paired certificate failed")
        require(check_history(raw,call("names",raw_path,cert_path),4)==4,"bad exposed history")
        print(f"{graph}: raw paired certificate accepted",flush=True)
    graph=here/"raw_path_five_graph.json"
    cert=here/"path_five_pair_certificate.json"
    check_pair(load(graph),load(cert))
    require(call("verify",graph,cert)=={"accepted":True,"rounds":3},"size-three paired certificate failed")
    print("path five: optimum-three raw paired certificate accepted",flush=True)
    for stem in ("path_five","empty","two_isolates"):
        graph=here/f"raw_{stem}_graph.json"
        result=call("solve-three",graph)
        require(result["feasible"] and len(result["names"])<=3,"missed a feasible budget three")
        require(check_history(load(graph),result["names"],len(result["names"]))<=3,"invalid constructed names")
        print(f"{stem}: constructed and replayed a legal history of {len(result['names'])} rounds",flush=True)
    for graph in ("raw_heawood_graph.json","raw_path_forest_322.json"):
        require(call("solve-three",here/graph)=={"feasible":False},"incorrect budget-three answer")
        print(f"{graph}: constructive three-round decision rejects",flush=True)
    P=here/"raw_path_five_graph.json"
    three=call("solve-exact-three",P)
    require(three["optimumThree"],"failed to produce exact-three certificate")
    out=t/"exact3.json";out.write_text(json.dumps(three["certificate"]),encoding="utf-8")
    require(call("verify",P,out)=={"accepted":True,"rounds":3},"returned exact-three certificate failed")
    require(call("solve-exact-three",here/"raw_two_isolates_graph.json")=={"optimumThree":False},"failed to exclude optimum below three")
    require(call("solve-exact-three",here/"raw_heawood_graph.json")=={"optimumThree":False},"failed to exclude optimum above three")
    print("exact-three generator: produced and replayed an optimum certificate, rejected optima below and above three",flush=True)
    original=load(here/"heawood_pair_certificate.json")
    for title, patch in [
      ("missing target", {"targets":["missing"]}),
      ("empty target", {"targets":[]}),
      ("duplicate labels",{"targets":["p0","p0"]}),
      ("illegal ignition",{"names":["p0","p0","p2","l2"]}),
      ("false budget",{"rounds":3}),
    ]:
        bad=copy.deepcopy(original);bad.update(patch)
        f=t/"bad.json";f.write_text(json.dumps(bad),encoding="utf-8")
        call("verify",here/"raw_heawood_graph.json",f,expected=False)
        print("REJECTED",title,flush=True)
