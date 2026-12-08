#!/usr/bin/env python3
"""Executable regression fixtures; the universal theorems are proved in Lean."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
cli = Path(sys.argv[1]).resolve()
generate = "--generate" in sys.argv[2:]

def run(*args, ok=True, limit=100):
    p = subprocess.run(["lean","--run",str(cli),*map(str,args)],
                       capture_output=True,text=True,timeout=limit)
    if (p.returncode==0) != ok:
        raise RuntimeError(f"{args}: {p.returncode}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()

def require(condition, why):
    if not condition:
        raise RuntimeError(why)

def save(p,name,data):
    f=p/name
    f.write_text(json.dumps(data,separators=(",",":"))+"\n")
    return f

def shape(t):
    if t[0]==0:
        return (1,1,1)
    require(t[0]==2,"unexpected non-pure proof rule")
    n,l,d=shape(t[3]); m,k,h=shape(t[4])
    return n+m+1,l+k,1+max(d,h)

def row(a,b,c):
    return {"terms":[[0,a],[1,b]],"rhs":c}

def half(B):
    return {"width":2,"rows":[row(2,-2,1),row(-2,2,-1),row(1,0,B),
      row(-1,0,B),row(0,1,B),row(0,-1,B)]}

with TemporaryDirectory() as td:
    tmp=Path(td)
    write=root if generate else tmp
    fixtures=[("skew_huge",3),("skew_pair_huge",3),("oblique_parent",3),
      ("large_feasible_box",None),("window_triangle",7),("point_fractional",3),
      ("point_integral",None),("line_integer_level_no_model",7),
      ("line_integer_level_model",None),("line_fractional_level",3),("rational_empty",1)]
    for name,n in fixtures:
        A=root/(name+".json")
        if name.startswith("skew"):
            info=json.loads(run("choose",A))
            require(info["normal"] in [[1,-1],[-1,1]],"wrong skew normal")
            require(info["levels"][0]>info["levels"][1],"root should have zero integer levels")
        result=json.loads(run("solve",A))
        if n is None:
            require("model" in result,"missing feasible witness")
        else:
            require(shape(result["certificate"])[0]==n,"unexpected certificate shape: "+name)
        certificate=save(write,name+"_answer.json",result)
        require(run("verify",A,certificate,100)=="ACCEPTED","independent checker rejected "+name)
        print(name, ("model" if n is None else shape(result["certificate"])),flush=True)

    A=save(tmp,"14-levels.json",half(7))
    result=json.loads(run("supplied",A,1,0))
    require(shape(result["certificate"])[:2]==(59,30),"sharp cap diagnostic")
    require(run("verify",A,save(write,"window14_answer.json",result),100)=="ACCEPTED","cap witness")
    B=save(tmp,"16-levels.json",half(8))
    run("supplied",B,1,0,ok=False)
    run("supplied",A,2,0,ok=False)
    run("solve",root/"rational_unbounded.json",ok=False)
    run("verify",root/"skew_huge.json",save(tmp,"wrong_model.json",{"model":[0,0]}),100,ok=False)
    run("verify",root/"large_feasible_box.json",save(tmp,"false_certificate.json",{"certificate":[0,[[0,1]]]}),100,ok=False)
    print("14 equality levels reach 59 nodes and 30 leaves; 16 levels and nonprimitive normal rejected",flush=True)

    raw=root/"graph_edge_raw.json"
    plan=json.loads(run("optimize",raw))
    require(plan["rounds"]==2 and len(plan["proofs"])==8,"graph optimum")
    certificate=save(write,"edge_planar_optimum.json",plan)
    require(run("verify-optimum",raw,certificate)=="ACCEPTED","graph optimum independent replay")
    plan["proofs"].pop()
    run("verify-optimum",raw,save(tmp,"graph_missing_case.json",plan),ok=False)
    print("raw edge: optimum 2, eight independent lower cases accepted",flush=True)
