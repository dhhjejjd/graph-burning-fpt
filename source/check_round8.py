from copy import deepcopy
from math import isqrt
from random import Random
from check_geometry import graph, subdivided
from certificate import verify
from odd_reservoir import cutoff, partition_certificate, threshold, weight
from reference_solver import Formula, recursive_bins, witness


def require(ok):
    if not ok:
        raise RuntimeError("round 8 test failed")


def coverage(adj, seq, m):
    """Independent round-by-round verifier, starting from no burned vertex."""
    require(seq is not None and len(seq)<=m)
    burned=set()
    for c in seq:
        require(type(c) is int and 0<=c<len(adj) and c not in burned)
        nxt={c}
        for v in range(len(adj)):
            if v in burned or any(neighbor in burned for neighbor in adj[v]):
                nxt.add(v)
        burned=nxt
    require(len(burned)==len(adj))


def tests():
    rng=Random(710)
    runs=0
    errors=set()
    visited_negative_swap=False
    maximum_swaps=0
    for p in (1,2,3,5):
        for q in (0,1,4,15):
            for j in range(4):
                T=threshold(p,q)
                m=max(q+1,isqrt(T*p))
                while True:
                    if j==0:
                        H=set(range(q))
                    elif j==1:
                        H=set(range(m-q,m))
                    elif j==2:
                        H={(2*i+1)*m//(2*q) for i in range(q)}
                    else:
                        H=set(rng.sample(range(m),q))
                    extra=m*m-sum(map(weight,H))-T*p
                    if extra>=0:
                        break
                    m+=1
                cuts=sorted([0,extra]+[rng.randrange(extra+1) for _ in range(p-1)])
                D=[T+v-u for u,v in zip(cuts,cuts[1:])]
                if j%2:
                    D[-1]=T
                c=partition_certificate(m,H,D)
                verify(c)
                errors.update(c["errors"])
                for cut in c["cuts"]:
                    visited_negative_swap |= any(s==-1 for _,_,s in cut["swaps"])
                    maximum_swaps=max(maximum_swaps,len(cut["swaps"]))
                runs+=1
    require(0 in errors and min(errors)<0 and visited_negative_swap and maximum_swaps>=3)
    K,T=cutoff(2,0),threshold(2,0)
    B=K+12
    five=partition_certificate(B,[],[B*B-T-1,T+1])
    verify(five)
    require(five["errors"]==[0,-214,0] and len(five["cuts"][0]["swaps"])==5)
    half=partition_certificate(K,[],[T,T])
    verify(half)
    require(half["errors"]==[0,0,0])
    T=threshold(3,4)
    K=cutoff(3,4)
    m=isqrt(3*T)+10
    c=partition_certificate(m,[1,3,5,7],[T,T,T])
    verify(c)
    for mutate in (
        lambda c: c["groups"][0].append(c["groups"][1][0]),
        lambda c: c["groups"][0].remove(c["groups"][0][0]),
        lambda c: c["errors"].__setitem__(1,c["errors"][1]+1),
        lambda c: c["fillers"][0].append(-1),
        lambda c: c["demands"].__setitem__(0,c["demands"][0]+1),
        lambda c: c["holes"].append(1),
    ):
        bad=deepcopy(c)
        mutate(bad)
        try:
            verify(bad)
        except ValueError:
            pass
        else:
            raise RuntimeError("cert checker accepted a malformed witness")
    print(f"{runs} constructive partitions; 6 bad certificates rejected; five-swap and m=K boundaries verified. Example: K={K}, T={T}.")

    # First peeled bucket forced to consist of 1+3, exactly two slots.
    # One special radius and at most two slots give Q=3 for two large bins.
    for short in (0,1):
        f=Formula()
        T=threshold(2,3)
        m=isqrt(2*T)+5
        special=f.var(m-1,m-1)
        W=m*m-weight(m-1)-4
        D=[T,4,W-T+short]
        recover=recursive_bins(f,m,[special],D,1,D)
        require(len(recover.radii)==isqrt(4))
        slots=recover.radii
        f.require(f"(= {slots[0]} 0)")
        f.require(f"(= {slots[1]} 1)")
        sol=f.solve()
        require((sol is None)==bool(short))
        if sol is not None:
            groups=recover(sol,D)
            require(groups[1]==[0,1])
            require([sum(map(weight,g)) for g in groups]==D)
    # A zero-demand peeled bin and an ordinary 4-demand bin; verifies empty
    # arrays, holes, and symbolic sorting with nonmatching corridor order.
    f=Formula()
    special=f.var(2,2)
    D=[5,0,4]  # 8 suffices with 1+3 available and radius 2 excluded
    r=recursive_bins(f,4,[special],D,2,D)
    sol=f.solve()
    require(sol is not None and r(sol,D)[1]==[])
    print("True two-large-bin branch: exact SAT with recovery; one-short UNSAT. Zero-bound peel: SAT.")

    # Explicit graphs deliberately use small m; big thresholds are exercised
    # above at the genuine arithmetic interface, not approximated by tests.
    for adj,m in [(graph(1,[]),1),(subdivided([(0,0,9)]),4),
        (subdivided([(0,1,1),(0,1,4),(0,1,6)]),4),
        (subdivided([(0,1,5),(1,2,6),(1,3,7)]),5)]:
        for rec in (False,True):
            coverage(adj,witness(adj,m,rec),m)
    print("8 recovered graph sequences passed independent spreading simulation.")


if __name__ == "__main__":
    tests()
