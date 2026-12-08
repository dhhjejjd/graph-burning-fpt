#!/usr/bin/env python3
"""Executable checks, separate from the universal Lean correctness proofs."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

root=Path(__file__).resolve().parent
spatial=Path(sys.argv[1]).resolve()
planar=Path(sys.argv[2]).resolve()
generate="--generate" in sys.argv[3:]

def run(*args, cli=spatial, ok=True, limit=100):
    p=subprocess.run(["lean","--run",str(cli),*map(str,args)],text=True,capture_output=True,timeout=limit)
    if (p.returncode==0)!=ok:
        raise RuntimeError(f"{args}: {p.returncode}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()

def need(ok, reason):
    if not ok: raise RuntimeError(reason)

def save(p,name,d):
    f=p/name
    f.write_text(json.dumps(d,separators=(",",":"))+"\n")
    return f

def shape(p):
    if p[0]==0: return (1,1,1)
    if p[0]==1:
        n,l,d=shape(p[3]);return (n+1,l,d+1)
    need(p[0]==2,"unexpected point or unknown node")
    n,l,d=shape(p[3]);m,k,h=shape(p[4])
    return n+m+1,l+k,1+max(d,h)

def same_sparse(source,out):
    need(source[0]==out[0],"tree rule changed")
    tag=source[0]
    if tag in (0,1):
        a,b=(source[1],out[1]) if tag==0 else (source[2],out[2])
        k=len(b)-len(a)
        need(k in (0,1) and b[k:]==a,"coefficient list not faithfully reused")
        if tag==0:return k
        need(source[1]==out[1],"rounding divisor changed")
        return k+same_sparse(source[3],out[3])
    need(source[2]==out[2],"integer split threshold shifted")
    return same_sparse(source[3],out[3])+same_sparse(source[4],out[4])

with TemporaryDirectory() as name:
    p=Path(name); out=root if generate else p
    shear=root/"spatial_sheared.json"
    skew=root/"spatial_skew.json"
    pos=root/"spatial_positive_late.json"
    A=json.loads(run("solve",shear,1,1,1,3))
    R=json.loads(run("solve",shear,-1,-1,-1,3))
    S=json.loads(run("auto",skew,3))
    H=json.loads(run("solve",pos,0,0,1,2))
    need("model" in H and H["model"][2]==-2,"negative level recovery did not find later feasible slice")
    for f,n in [(shear,"sheared"),(shear,"sheared_reversed"),(skew,"skew"),(pos,"positive_late")]:
        obj={"sheared":A,"sheared_reversed":R,"skew":S,"positive_late":H}[n]
        path=save(out,"spatial_"+n+"_answer.json",obj)
        need(run("verify",f,path,130)=="ACCEPTED","original matrix replay")
        if "certificate" in obj:
            metrics=shape(obj["certificate"])
            need(metrics[:2]==(15,8),"not the expected three lifted oblique slices")
        else: metrics=obj["model"]
        print(n,metrics,flush=True)
    run("solve",shear,1,1,1,2,ok=False)
    run("solve",shear,2,2,2,3,ok=False)
    run("solve",root/"spatial_unbounded.json",1,0,0,30,ok=False)
    run("verify",shear,save(p,"false-model.json",{"model":[0,0,0]}),100,ok=False)

    child=Path(p/"slice2.json"); ambient=Path(p/"ambient3.json")
    child.write_text(run("slice",shear,1,1,1,-4)+"\n")
    ambient.write_text(run("slice-ambient",shear,1,1,1,-4)+"\n")
    used=json.loads(run("solve",child,cli=planar))
    original=save(out,"sheared_child_proof.json",used)
    direct=json.loads(run("lift",shear,original,1,1,1,-4,100))
    independent=json.loads(run("recertify",shear,original,1,1,1,-4,100))
    base=used["certificate"]; q=direct["certificate"]
    need(shape(q)==shape(base)==shape(independent["certificate"]),"proof skeleton changed")
    extra=same_sparse(base,q)
    need(0<extra<=shape(q)[1],"missing or oversized equality cancellation")
    for n,z in [("direct",direct),("recertified",independent)]:
        need(run("verify",ambient,save(out,"sheared_"+n+"_slice_proof.json",z),100)=="ACCEPTED",
             "lift did not verify against exact ambient equality scope")
    need(run("verify",shear,save(p,"bad-root.json",direct),100,ok=False)=="REJECTED",
         "slice proof must not be accepted as unconditional")
    print("direct and independently recertified sheared slice",shape(q),
          "with",extra,"extra direct leaf uses",flush=True)

    child.write_text(run("slice",pos,0,0,1,-3)+"\n")
    ambient.write_text(run("slice-ambient",pos,0,0,1,-3)+"\n")
    n=save(p,"impossible-old-level.json",json.loads(run("solve",child,cli=planar)))
    patch=save(out,"positive_parent_slice_proof.json",json.loads(run("lift",pos,n,0,0,1,-3,100)))
    need(run("verify",ambient,patch,100)=="ACCEPTED","valid negative slice of feasible parent")
    run("verify",pos,patch,100,ok=False)
    print("negative slice proof rejected when its equality is removed from a feasible parent",flush=True)

    f=root/"spatial_cut.json"
    cq=root/"cut_child_certificate.json"
    outCut=json.loads(run("cut-lift",f,cq,1,0,0,5,120))
    orig=json.loads(cq.read_text())["certificate"]
    v=outCut["certificate"]
    need(shape(v)==shape(orig)==(3,1,3),"rounded cut tree changed")
    need(same_sparse(orig,v)==2,"expected two nonzero equality corrections")
    ambient.write_text(run("slice-ambient",f,1,0,0,5)+"\n")
    need(run("verify",ambient,save(out,"spatial_cut_answer.json",outCut),100)=="ACCEPTED","rounded cut lift")
    run("lift",f,cq,1,0,0,5,120,ok=False)
    v[2]=v[2][1:]
    run("verify",ambient,save(p,"cut_tampered.json",outCut),100,ok=False)
    print("two denominator-2 cuts lifted, negative floor preserved, removed correction rejected",flush=True)

    raw=root/"graph_edge_raw.json"
    result=json.loads(run("optimize",raw))
    need(result["rounds"]==2 and len(result["proofs"])==8,"unexpected graph optimum")
    need(run("verify-optimum",raw,save(out,"edge_spatial_optimum.json",result))=="ACCEPTED",
         "separate graph optimum verifier")
    print("raw edge optimum 2, all eight lower regimes replayed",flush=True)
