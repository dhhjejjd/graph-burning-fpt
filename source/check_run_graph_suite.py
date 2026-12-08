#!/usr/bin/env python3
"""Exercise untrusted compact-plan boundaries, not a substitute for the Lean theorems."""
import copy
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from check_run_graph import load, verify

if len(sys.argv) != 4:
    sys.exit("usage: check_run_graph_suite.py LEAN_CLI GRAPH BASELINE_PLAN")
cli, gp, cp = [str(Path(p).resolve()) for p in sys.argv[1:]]
graph, cert = load(gp), load(cp)
def updated(f):
    p = copy.deepcopy(cert)
    f(p)
    return p

def reject(c):
    try:
        verify(graph,c)
    except (ValueError, TypeError, KeyError):
        return
    sys.exit("independent verifier unexpectedly accepted damaged certificate")

cases = [
    ("changed budget", {**cert, "m":cert["m"]+1}),
    ("missing ordinary coverage", {**cert, "rows":[[]]}),
    ("overlap despite more than enough total weight", updated(lambda c:c["rows"][0].append(c["rows"][0][0]))),
    ("reuse of special radius", updated(lambda c:c["rows"][0].append([0,1]))),
    ("duplicate special radius", updated(lambda c:c["specials"].append(c["specials"][0]))),
    ("uncovered marker", {**cert,"specials":[]}),
    ("floating source", updated(lambda c:c["specials"][0].update(center=[1,0,2]))),
    ("empty run", updated(lambda c:c["rows"][0].append([2,2]))),
    ("upper endpoint above budget", updated(lambda c:c["rows"][0][0].__setitem__(1, c["m"]+1))),
]
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "test.json"
    for label,item in cases:
        reject(item)
        path.write_text(json.dumps(item))
        r = subprocess.run(["lake","env","lean","-j","1","--run",cli,"check",gp,str(path)],
                           capture_output=True,text=True,timeout=90)
        if r.returncode != 1 or "error:" in r.stdout:
            sys.exit(f"{label}: wrong outcome: {r.stdout} {r.stderr}")
        print(f"REJECTED {label}",flush=True)
