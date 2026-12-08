#!/usr/bin/env python3
"""Interface regressions; the all-instance claims are the Lean theorems."""
import copy
import json
import subprocess
import sys
import tempfile
from pathlib import Path

load = lambda p: json.loads(Path(p).read_text(encoding="utf-8"))
def tweak(c,f):
    c=copy.deepcopy(c)
    f(c)
    return c

if len(sys.argv) != 3:
    sys.exit("usage: check_hybrid_bad.py LEAN_CLI FIXTURE_DIR")
cli,here=Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve()
g=here/"weighted_strict_graph.json"
cg=here/"raw_cycle_five_graph.json"
w=load(here/"weighted_strict_interval.json")
v=load(here/"cycle_five_volume_interval.json")
cases=[
 ("equality is not a strict obstruction",g,tweak(w,lambda a:a["weights"][-1].__setitem__(1,2))),
 ("negative weight",g,tweak(w,lambda a:a["weights"][-1].__setitem__(1,-1))),
 ("duplicate weighted vertex",g,tweak(w,lambda a:a["weights"].append(a["weights"][0]))),
 ("unknown weighted vertex",g,tweak(w,lambda a:a["weights"][0].__setitem__(0,"missing"))),
 ("absent upper cover",g,{**w,"cover":None}),
 ("forged budget",g,{**w,"rounds":w["rounds"]-1}),
 ("duplicate unweighted target",cg,{**v,"targets":["A","A"]}),
 ("unknown unweighted target",cg,{**v,"targets":["missing"]}),
 ("empty target",cg,{**v,"targets":[]}),
 ("wrong positive cover budget",cg,tweak(v,lambda a:a["cover"].update(m=12))),
]
# One Lean process amortizes environment initialization, with a separate
# serialization and verifier execution for every independently damaged file.
driver = """
def main : List String → IO UInt32
  | [batch] => do
    let src ← IO.FS.readFile batch
    let parsed : Except String (List (List String)) := do
      let j ← Json.parse src
      let rows ← j.getArr?
      rows.toList.mapM fun (row : Json) => do
        let a : Array Json ← row.getArr?
        a.toList.mapM Json.getStr?
    match parsed with
    | .error e => IO.eprintln e; pure 2
    | .ok rows => do
      for cmd in rows do
        let code ← runCommand cmd
        IO.println ("case-status:" ++ toString code)
      pure 0
  | _ => pure 2
"""
with tempfile.TemporaryDirectory() as td:
    td=Path(td)
    cmds=[]
    for i,(title,graph,c) in enumerate(cases):
        p=td/f"bad_{i}.json"
        p.write_text(json.dumps(c),encoding="utf-8")
        cmds.append(["verify",str(graph),str(p)])
    spec=td/"cases.json"
    spec.write_text(json.dumps(cmds),encoding="utf-8")
    src=cli.read_text(encoding="utf-8")
    sig="def main : List String → IO UInt32"
    if src.count(sig)!=1:
        sys.exit("unexpected Lean CLI signature")
    f=td/"BatchAdversarial.lean"
    f.write_text(src.replace(sig,"def runCommand : List String → IO UInt32")+driver,encoding="utf-8")
    r=subprocess.run(["lake","env","lean","-j","1","--run",str(f),str(spec)],text=True,
                     capture_output=True,timeout=240)
    codes=[line for line in r.stdout.splitlines() if line.startswith("case-status:")]
    if r.returncode!=0 or len(codes)!=len(cases) or "error:" in r.stdout:
        sys.exit(f"unexpected verifier return: {r.returncode} {r.stdout} {r.stderr}")
    for (title,_,_),code in zip(cases,codes,strict=True):
        if code!="case-status:1":
            sys.exit(f"{title}: unexpectedly accepted\n{r.stdout}\n{r.stderr}")
        print("REJECTED",title,flush=True)
