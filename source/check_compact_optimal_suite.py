#!/usr/bin/env python3
"""Negative and metamorphic regressions for the standalone paired certificate checker."""
import copy
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from check_compact_optimal import load


def changed(value,f):
    d=copy.deepcopy(value)
    f(d)
    return d


def main():
    if len(sys.argv) != 4:
        sys.exit("usage: check_compact_optimal_suite.py LEAN_CLI RAW CERT")
    cli,gp,cp=map(lambda x:str(Path(x).resolve()),sys.argv[1:])
    g,c=load(gp),load(cp)
    other = ({**g,"edges":[]} if len(g["vertices"]) > 1 else
             {**g,"vertices":g["vertices"]+["independent-isolated-vertex"],"edges":[]})
    cases=[
        ("raw budget is not the optimum", {**g,"m":10**40}, c, True),
        ("zero claim on nonempty graph", g, {**c,"rounds":0,"cover":None,"proofs":[]}, False),
        ("wrong certificate kind", g, {**c,"kind":"unrelated"}, False),
        ("incorrect smaller claim", g, {**c,"rounds":c["rounds"]-1}, False),
        ("incorrect larger claim", g, {**c,"rounds":c["rounds"]+1}, False),
        ("missing positive proof", g, {**c,"cover":None}, False),
        ("positive budget mismatch", g, changed(c,lambda j:j["cover"].update(m=j["rounds"]+1)), False),
        ("missing lower-bound case", g, {**c,"proofs":c["proofs"][:-1]}, False),
        ("fake lower-bound leaf", g, {**c,"proofs":[[0,[]],*c["proofs"][1:]]}, False),
        ("parser depth too small", g, {**c,"depth":0}, False),
        ("switch to a different graph", other, c, False),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        pg,pj=Path(tmp)/"graph.json",Path(tmp)/"proof.json"
        for name,graph,cert,expect in cases:
            pg.write_text(json.dumps(graph,ensure_ascii=False))
            pj.write_text(json.dumps(cert,ensure_ascii=False))
            p=subprocess.run(["lake","env","lean","-j","1","--run",cli,"verify",str(pg),str(pj)],
                             capture_output=True,text=True,timeout=120)
            if (p.returncode == 0)!=expect or (not expect and ("error:" in p.stdout or p.returncode!=1)):
                sys.exit(f"{name}: {p.returncode} {p.stdout} {p.stderr}")
            print(f"{'ACCEPTED' if expect else 'REJECTED'} {name}",flush=True)

if __name__ == "__main__":
    main()
