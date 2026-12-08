"""Independent regression for the budget and the two compiler variants."""
from functools import cache
from math import isqrt
from random import Random
from budget import schedule
from odd_reservoir import threshold, weight
from reference_solver import Formula, recursive_bins, threshold_expr, op


def need(ok):
    if not ok:
        raise RuntimeError("round 9 regression failed")


def brute(m,H,demands):
    sequence=[weight(r) for r in range(m) if r not in H][::-1]

    @cache
    def decide(i,need):
        if not any(need):
            return True
        if i==len(sequence) or sum(need)>sum(sequence[i:]):
            return False
        w=sequence[i]
        for j,x in enumerate(need):
            if x:
                target=need[:j]+(max(0,x-w),)+need[j+1:]
                if decide(i+1,tuple(sorted(target))):
                    return True
        return False
    return decide(0,tuple(sorted(demands)))


def compiled(m,H,D,mode,upper=None):
    for t in range(len(D)+1):
        f=Formula()
        used=[f.var(h,h) for h in sorted(H)]
        recover=recursive_bins(f,m,used,D,t,upper,actual_counts=mode)
        sol=f.solve()
        if sol is not None:
            groups=recover(sol,D)
            flat=[r for group in groups for r in group]
            need(len(flat)==len(set(flat)))
            need(all(0<=r<m and r not in H for r in flat))
            need(all(sum(map(weight,g))>=d for g,d in zip(groups,D)))
            return True
    return False


def pinned_stop(count=True):
    # Bounded threshold would make this particular branch impossible:
    # the count budget reserves two slots, but only one real radius is used.
    f=Formula()
    m=150
    used=[f.var(m-1,m-1)]
    T=threshold(2,2)
    need(T<threshold(2,3))
    D=[4,T,T]
    recover=recursive_bins(f,m,used,D,1,D,actual_counts=count)
    r0,r1=recover.radii
    f.require(op('=',r0,2))
    f.require(op('=',r1,-1))
    sol=f.solve()
    need((sol is not None)==count)
    if count:
        groups=recover(sol,D)
        need(groups[0]==[2] and len(groups[1])>0 and len(groups[2])>0)


def main():
    rng=Random(91)
    for j in range(72):
        m=rng.randrange(1,8)
        q=rng.randrange(m+1)
        H=set(rng.sample(range(m),q))
        p=rng.randrange(1,5)
        D=[rng.randrange(1+m*m//2) for _ in range(p)]
        truth=brute(m,H,D)
        U=[x+rng.randrange(8) for x in D] if j%2 else None
        for mode in (False,True):
            need(compiled(m,H,D,mode,U)==truth)
    pinned_stop()
    pinned_stop(False)
    for s in (1,2,3,7,25):
        for q in (0,1,9,23):
            for change in (0,1):
                f=Formula()
                count=f.var(q,q)
                T=threshold_expr(f,s,count,q+13)
                f.require(op('=',T,threshold(s,q)+change))
                need((f.solve() is not None)==(change==0))

    p,q=40,1
    Q,caps,sigma=schedule(10**200,p,q,p-1)
    old=q
    for s in range(p,1,-1):
        old+=isqrt(threshold(s,old)-1)
    need(Q[-1]<old and Q[-1]<q+sum(caps))
    print("72 assignment instances matched independent brute force in both modes.")
    print("40 symbolic threshold checks tested equality and one-off rejection.")
    print("True-count gate admits pinned branch with one active radius; padded-threshold gate rejects it.")
    print(f"Analytic schedule spot check (P=40): shared bound {Q[-1].bit_length()} bits vs old bound {old.bit_length()} bits; not a solver run.")


if __name__=="__main__":
    main()
