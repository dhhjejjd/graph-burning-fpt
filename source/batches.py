"""Batched first fit for odd weights indexed by intervals."""
from math import isqrt


def ceil_sqrt(x):
    return 0 if x<=0 else isqrt(x-1)+1


def interval_weight(a,b):
    return (b+1)**2-a*a


def available_runs(m,low,holes):
    """Inclusive low–high runs in decreasing order, no scan of [low,m)."""
    hi=m-1
    for r in sorted((r for r in holes if low<=r<m),reverse=True):
        if r<hi:
            yield r+1,hi
        hi=r-1
    if low<=hi:
        yield low,hi


def first_fit_runs(m,low,holes,slack):
    """Mutates slack in the same order as itemwise descending first fit."""
    for lower,upper in available_runs(m,low,holes):
        while upper>=lower:
            i=next((j for j,c in enumerate(slack) if c>=2*upper+1),None)
            if i is None:
                raise ValueError("first fit stuck")
            next_priority=1+max(((c-1)//2 for c in slack[:i]),default=-1)
            enough=ceil_sqrt((upper+1)**2-slack[i])
            a=max(lower,next_priority,enough)
            if a>upper:
                raise ArithmeticError("invalid batch")
            slack[i]-=interval_weight(a,upper)
            yield a,upper,i
            upper=a-1


def expand(m,p,record,*,limit=100000):
    """Only for bounded test instances."""
    if m>limit:
        raise ValueError("refusing to expand a large allocation")
    out=[[] for _ in range(p)]
    for a,b,i in record["runs"]:
        out[i].extend(range(b,a-1,-1))
    for i,items in enumerate(record["atoms"]):
        out[i].extend(items)
    return out
