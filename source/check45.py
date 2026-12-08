#!/usr/bin/env python3
"""Executable entry point regressions; not assumptions of the proof."""
import json
import pathlib
import subprocess
import sys
import tempfile

here=pathlib.Path(__file__).resolve().parent
cli=pathlib.Path(sys.argv[1]).resolve()
generate="--generate" in sys.argv[2:]

def run(*args, ok=True):
    args=[str(x) for x in args]
    ret=subprocess.run(["lean","--run",str(cli),*args],capture_output=True,text=True,timeout=90)
    if (ret.returncode==0)!=ok:
        raise RuntimeError(f"{args}: {ret.returncode}\n{ret.stdout}\n{ret.stderr}")
    return ret.stdout.strip()

def data(f):
    return json.loads((here/f).read_text())

def save(folder,name,data):
    p=folder/name
    p.write_text(json.dumps(data,separators=(',',':'))+"\n")
    if generate and name in {"slice_parent_proof.json","slice_points_lifted.json",
                             "slice_negative_lifted.json","nested_parent_proof.json",
                             "hull_proof.json","hull_derived_proof.json","zero_parent_proof.json","oblique_proof.json",
                             "oblique_reverse_proof.json","window_triangle_proof.json"}:
        (here/name).write_text(p.read_text())
    return p

def shape(t):
    if t[0] in (0,3):
        return 1,1,1
    if t[0]==1:
        n,l,d=shape(t[3])
        return 1+n,l,1+d
    l,a,d=shape(t[3]); r,b,e=shape(t[4])
    return 1+l+r,a+b,1+max(d,e)

def expectGrowth(child,parent,rows):
    u,l,h=shape(child); v,b,k=shape(parent)
    if (v,b,k)!=(u+rows,l,h+rows):
        raise RuntimeError((shape(child),shape(parent),rows))

with tempfile.TemporaryDirectory() as d:
    tmp=pathlib.Path(d)
    parent=here/"slice_parent.json"; spec=here/"slice_request.json"
    reduced=json.loads(run("reduce",parent,spec))
    child=save(tmp,"child.json",reduced)
    raw=json.loads(run("short-refute",child))
    rawfile=save(tmp,"child_proof.json",raw)
    paths=[("slice_parent_proof.json",rawfile),("slice_points_lifted.json",here/"slice_points.json"),
           ("slice_negative_lifted.json",here/"slice_negative_round.json")]
    for name,p in paths:
        if run("verify",child,p,30)!="ACCEPTED":
            raise RuntimeError("invalid child demonstration")
        q=json.loads(run("lift",parent,spec,p,30))
        expectGrowth(json.loads(p.read_text()),q,len(data("slice_parent.json")["rows"]))
        qp=save(tmp,name,q)
        if run("verify",parent,qp,40)!="ACCEPTED":
            raise RuntimeError("invalid lifted proof")
        print(name,shape(q),flush=True)

    X=here/"nested_parent.json"; S1=here/"nested_first.json"; S2=here/"nested_second.json"
    Y=save(tmp,"mid.json",json.loads(run("reduce",X,S1)))
    Z=save(tmp,"end.json",json.loads(run("reduce",Y,S2)))
    p=json.loads(run("short-refute",Z))
    P=save(tmp,"nested_leaf.json",p)
    q=json.loads(run("lift",Y,S2,P,30))
    Q=save(tmp,"nested_mid_proof.json",q)
    last=json.loads(run("lift",X,S1,Q,50))
    LAST=save(tmp,"nested_parent_proof.json",last)
    if run("verify",Y,Q,50)!="ACCEPTED" or run("verify",X,LAST,60)!="ACCEPTED":
        raise RuntimeError("invalid recursive lifted proof")
    expectGrowth(p,last,2*len(data("nested_parent.json")["rows"]))
    print("nested widths 3 -> 2 -> 1", shape(p),"->",shape(last),flush=True)

    zp=here/"zero_parent.json"; zr=here/"zero_request.json"
    zm=json.loads(run("reduce",zp,zr))
    if zm["width"]!=0:
        raise RuntimeError("expected dimension zero")
    ZM=save(tmp,"zero_child.json",zm)
    u=json.loads(run("short-refute",ZM))
    U=save(tmp,"zero_child_proof.json",u)
    z=json.loads(run("lift",zp,zr,U,6))
    Z=save(tmp,"zero_parent_proof.json",z)
    expectGrowth(u,z,3)
    if run("verify",zp,Z,15)!="ACCEPTED":
        raise RuntimeError("zero-dimensional lifting failed")
    print("zero-width child",shape(u),"->",shape(z),flush=True)

    pos=here/"slice_positive.json"
    y=json.loads(run("project",pos,spec,here/"slice_model.json"))
    YP=save(tmp,"projected_value.json",y)
    x=json.loads(run("recover",pos,spec,YP))
    if x!=[5,-2]:
        raise RuntimeError((x,y))
    print("model roundtrip",x,y,x,flush=True)

    hum=here/"hull_parent.json"
    for cmd,cfg,dest in [("one-split","hull_split.json","hull_proof.json"),
                        ("derived-split","hull_derived.json","hull_derived_proof.json")]:
        t=json.loads(run(cmd,hum,here/cfg))
        h=save(tmp,dest,t)
        if run("verify",hum,h,10)!="ACCEPTED" or shape(t)!=(3,2,2):
            raise RuntimeError("invalid one-split fixture")
        print(cmd,shape(t),flush=True)

    oblique=here/"oblique_parent.json"
    for j in range(2):
        run("find-coordinate",oblique,j,ok=False)
    for name,cfg,b in [("oblique_proof.json","oblique_direction.json",0),
                       ("oblique_reverse_proof.json","oblique_reverse.json",-1)]:
        t=json.loads(run("find-direction",oblique,here/cfg))
        if shape(t)!=(3,2,2) or t[2]!=b:
            raise RuntimeError((t,b))
        P=save(tmp,name,t)
        if run("verify",oblique,P,10)!="ACCEPTED":
            raise RuntimeError("invalid automatic oblique direction")
        print("detected threshold",b,"with both coordinates insufficient",flush=True)
    triangle=here/"window_triangle.json"
    t=json.loads(run("window",triangle,here/"window_triangle_request.json"))
    P=save(tmp,"window_triangle_proof.json",t)
    if run("verify",triangle,P,20)!="ACCEPTED":
        raise RuntimeError("invalid finite window proof")
    print("finite window triangle",shape(t),flush=True)

    edited=data("slice_request.json")
    for name,m in [("bad equality rhs",{"rhs":6}),("swapped signs",{"pos":1,"neg":0}),
                   ("nonprimitive",{"normal":[2,0],"rhs":10})]:
        bad=save(tmp,"bad_slice.json",edited|m)
        run("reduce",parent,bad,ok=False)
        print("rejected",name,flush=True)
    corrupted=data("slice_parent.json")
    corrupted["rows"][0]["terms"].append([2,0])
    run("reduce",save(tmp,"bad_matrix.json",corrupted),spec,ok=False)
    print("rejected out-of-range column even with zero coefficient",flush=True)
    run("lift",parent,spec,save(tmp,"fake_child.json",[0,[]]),30,ok=False)
    print("rejected invalid child proof",flush=True)
    run("lift",parent,spec,here/"slice_points.json",1,ok=False)
    print("rejected insufficient proof depth",flush=True)
    wrong=data("hull_derived.json"); wrong["den"]=0
    run("derived-split",hum,save(tmp,"fake_divisor.json",wrong),ok=False)
    wrong=data("hull_derived.json"); wrong["pos"]=[[0,1]]
    run("derived-split",hum,save(tmp,"fake_combination.json",wrong),ok=False)
    run("one-split",hum,save(tmp,"wrong_split.json",{"terms":[[0,1]],"threshold":1}),ok=False)
    print("rejected zero divisor, invalid dual row and nonempty child",flush=True)

    gr=here/"graph_edge_raw.json"; gp=here/"graph_edge_positive.json"
    gt=here/"graph_edge_mixed.json"
    if run("verify-mixed",gr,gp,gt,30)!="ACCEPTED":
        raise RuntimeError("original graph did not verify with one sliced branch")
    print("original graph, one sliced branch and seven direct branches: ACCEPTED",flush=True)
    bad=data("graph_edge_mixed.json")
    bad[0]["slices"][0]["rhs"]=1
    run("verify-mixed",gr,gp,save(tmp,"bad_graph_recipe.json",bad),30,ok=False)
    short=data("graph_edge_mixed.json")[:-1]
    run("verify-mixed",gr,gp,save(tmp,"short_graph_recipe.json",short),30,ok=False)
    print("graph bundle: rejected altered slice and missing branch",flush=True)
