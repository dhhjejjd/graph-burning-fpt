"""Group-count schedule, true-count threshold gates; no nonlinear terms."""
from math import isqrt
from odd_reservoir import threshold, wide_threshold, cutoff


def schedule(m, p, q, depth, upper=None, *, wide=False):
    if not 0 <= q <= m or p < 1 or not 0 <= depth <= p:
        raise ValueError("invalid schedule parameters")
    if upper is not None and (len(upper)!=p or min(upper)<0):
        raise ValueError("invalid demand bounds")
    U=sorted(upper) if upper is not None else None
    Q=[q]
    caps=[]
    sigma=[]
    cost=0
    for i in range(depth):
        dmax=max(0,(wide_threshold if wide else threshold)(p-i,Q[-1])-1)
        if U is not None:
            dmax=min(dmax,U[i])
        sigma.append(dmax)
        caps.append(min(m-q,isqrt(dmax)))
        cost+=dmax
        # Three separate valid bounds; taking their minimum is safe.
        Q.append(min(m,Q[-1]+caps[-1],q+i+1+isqrt(cost)))
    return Q,caps,sigma


def wide_ready(m,p,q,upper):
    Q,_,_=schedule(m,p,q,p-1,upper,wide=True)
    return all(s==1 or m>=2*cutoff(s,B) for s,B in zip(range(p,0,-1),Q))
