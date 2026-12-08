from random import Random
from functools import cache
from fixed_geometry import regime,allocate,local_minimal_masks,feasible
from odd_reservoir import weight
from pure_branch import CorridorGraph,Branch,compile_branch,verify_positive,decide_by_branches,op


def need(ok):
    if not ok:
        raise RuntimeError("round 11 check failed")


def brute(m,H,D):
    values=[weight(r) for r in range(m) if r not in H][::-1]
    @cache
    def rec(i,ds):
        if not any(ds):
            return True
        if i==len(values) or sum(ds)>sum(values[i:]):
            return False
        w=values[i]
        return any(rec(i+1,tuple(sorted(ds[:j]+(max(0,d-w),)+ds[j+1:])))
                   for j,d in enumerate(ds) if d)
    return rec(0,tuple(sorted(D)))


def valid(m,H,D,G):
    R=[r for bucket in G for r in bucket]
    return (len(G)==len(D) and len(R)==len(set(R)) and
            all(0<=r<m and r not in H for r in R) and
            all(sum(map(weight,g))>=d for d,g in zip(D,G)))


def main():
    rng=Random(110)
    cases=0
    for m in range(1,10):
        for _ in range(24):
            H=set(rng.sample(range(m),rng.randrange(m+1)))
            D=[rng.randrange(m*m//3+1) for _ in range(rng.randrange(1,5))]
            G=allocate(m,H,D)
            need((G is not None)==brute(m,H,D))
            if G is not None:
                need(valid(m,H,D,G))
            cases+=1

    for m in range(1,6):
        for d in range(0,m*m+2):
            E=set()
            for x in range(1<<m):
                W=[weight(j) for j in range(m) if x>>j&1]
                if sum(W)>=d and all(sum(W)-w<d for w in W):
                    E.add((x,sum(W)))
            need(E==set(local_minimal_masks(list(range(m)),d)))

    _,T,_,m=regime(10**9,3,1)
    H={0}
    D=[4,T,T]
    G=allocate(m,H,D)
    need(valid(m,H,D,G) and G[0]==[2])
    print(f"{cases} small allocations agreed with brute; wide fixed-geometry allocation used radius domain m={m}.")

    # Direct-mode affine certificate; tiny full enumeration as a QA step.
    tri=CorridorGraph(1,[(0,0,3)])
    need(decide_by_branches(tri,1) is None)
    need(decide_by_branches(tri,2) is not None)
    two=CorridorGraph(2,[(0,1,1),(0,1,6),(1,1,7)])
    need(two.dist[0][1]==1 and len(two.paths)==2)

    # Astronomically large explicit expansion: no construction of vertices or radii.
    # Fixed central radius r, one explicitly assigned small corridor and one wide tail.
    m=10**15
    need(feasible(m,{0},D))
    r=m-1
    tail=m*m-weight(r)-weight(1)
    B=Branch((0,),((0,0),),((0,0),),(((0,0),(0,0)),((0,0),(0,0))),
             ((1,),None),(1,),(0,))
    for extra in (0,1):
        G=CorridorGraph(1,[(0,0,2*r+1+3),(0,0,2*r+1+tail+extra)])
        f,rr,xx,dd=compile_branch(G,m,B)
        need(not any(token in line for line in f.lines for token in ('(or ','(ite ','distinct')))
        f.require(op('=',rr[0],r))
        model=f.solve()
        need((model is None)==bool(extra))
        if model is not None:
            vv=tuple(tuple(model[z] for z in ns) for ns in (rr,xx,dd))
            need(verify_positive(G,m,B,*vv))
            need(not verify_positive(G,m,B,vv[0],vv[1],(vv[2][0],vv[2][1]+1)))
            print(f"Compressed branch: {G.n} expanded vertices, {len(f.names)} integer variables; planted plus-one branch UNSAT.")


if __name__=="__main__":
    main()
