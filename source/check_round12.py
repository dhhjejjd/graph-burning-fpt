from random import Random
from copy import deepcopy
from json import dump
from batches import first_fit_runs,expand
from odd_reservoir import cutoff,threshold,wide_threshold,partition_certificate,weight
from compressed_certificate import verify as verify_allocation
from certificate import verify as verify_r8
from pure_branch import CorridorGraph,Branch,compile_branch,op
from compact_cover import construct,verify,Index,optimize_cover
from check_geometry import corridors,subdivided
from reference_solver import ball_union


def need(ok):
    if not ok:
        raise RuntimeError("round 12 regression failed")


def itemwise(m,lo,H,s):
    for r in range(m-1,lo-1,-1):
        if r in H:
            continue
        i=next((i for i,c in enumerate(s) if c>=2*r+1),None)
        if i is None:
            raise ValueError
        s[i]-=2*r+1
        yield r,i


def audit(f,*args):
    out=[]
    try:
        for x in f(*args):
            out.append(x)
    except ValueError:
        return False,out
    return True,out


def tests(write_example=None):
    rng=Random(121)
    cases=0
    for m in range(1,50):
        for k in range(21):
            lo=rng.randrange(m+1)
            H=set(rng.sample(range(m),rng.randrange(m+1)))
            s=[rng.randrange(m*m//2+2) for _ in range(rng.randrange(1,9))]
            u,v=s[:],s[:]
            ok,B=audit(first_fit_runs,m,lo,H,u)
            good,I=audit(itemwise,m,lo,H,v)
            need(ok==good and u==v)
            need([(r,i) for a,b,i in B for r in range(b,a-1,-1)]==I)
            need(len(B)<=2*len(s)*(max(s).bit_length()+1)+2*(len(H)+1)+len(s))
            cases+=1
    print(f"Itemwise first-fit matched for all {cases} traces (including failures).")

    for p in (1,2,3,5):
        for q in (0,1,11):
            for wide in (False,True):
                K=cutoff(p,q)
                m=3*K
                H=rng.sample(range(m),q)
                T=(wide_threshold if wide else threshold)(p,q)
                D=[T]*p
                c=partition_certificate(m,H,D,wide=wide,compressed=True)
                verify_allocation(c)
                E=partition_certificate(m,H,D,wide=wide)
                verify_r8(E)
                need(list(map(sorted,expand(m,p,c)))==list(map(sorted,E["groups"])))

    # Compact algorithm yields the same centers and a real cover on a small graph.
    val,plan=optimize_cover(CorridorGraph(1,[(0,0,3)]))
    need(val==2 and verify(plan))
    adj=subdivided([(0,0,3)])
    marks,paths=corridors(adj)
    K=Index(plan)
    points={}
    for r in range(val):
        x=K.center(r)
        if x is not None:
            points[r]=sorted(marks)[x[1]] if x[0]=="marker" else paths[x[1]][x[2]]
    need(len(ball_union(adj,points))==3)

    # Two nontrivial wide tail groups with binary-length exact capacity.
    m=10**30
    r=m-1
    total=m*m-weight(r)-weight(1)
    d=[3,total//2,total-total//2]
    G=CorridorGraph(1,[(0,0,2*r+1+w) for w in d])
    B=Branch((0,),((0,0),),((0,0),),(((0,0),(0,0)),)*3,((1,),None,None),(1,),(0,))
    f,R,X,D=compile_branch(G,m,B)
    f.require(op('=',R[0],r))
    sol=f.solve()
    need(sol is not None)
    C=construct(G,m,B,*([sol[v] for v in row] for row in (R,X,D)))
    need(verify(C))
    idx=Index(C)
    need(idx.center(r)==("marker",0) and idx.center(m-2)[0]=="corridor")
    print(f"Binary-length cover: {len(C['tail']['runs'])} tail batches, {len(C['blocks'])} placement records, m={m}.")
    for change in (
        lambda z: z["blocks"][0].__setitem__(3,z["blocks"][0][3]+1),
        lambda z: z["blocks"].append(z["blocks"][0]),
        lambda z: z["tail"]["runs"].__setitem__(0,[z["tail"]["runs"][0][0]+1,*z["tail"]["runs"][0][1:]]),
        lambda z: z["tail"]["atoms"][0].append(z["radii"][0]),
    ):
        bad=deepcopy(C)
        change(bad)
        try:
            verify(bad)
        except ValueError:
            pass
        else:
            raise RuntimeError("accepted malformed compact plan")
    print("Four deliberately damaged compressed certificates rejected.")
    if write_example:
        with open(write_example,"x",encoding="utf8") as stream:
            dump(C,stream,indent=2)


if __name__=="__main__":
    from sys import argv
    tests(argv[1] if len(argv)>1 else None)
