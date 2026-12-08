"""Three-band reference compiler. --flat emits pure affine conjunctions to libz3.

libz3 is a diagnostic backend. The complexity theorem uses deterministic
fixed-dimension integer programming instead.
"""
from __future__ import annotations

import argparse
import itertools
import json

from band_reference import Z3, eq, exponent, instances, le, plus
from finite_band import minimum_prefix_cover


def thresholds(p, q):
    X = (64*(p+q+1))**2
    Q = q+p*(64*(p+q+1)+3)
    T = max(X, 1<<(2*exponent(p,Q)))
    return X,Q,T


def medium_radii(d, blocked, m):
    """Construct an exact two-/three-item medium bin without scanning d or m."""
    H = set(blocked)
    if not 16*(len(H)+1) <= d < m:
        raise ValueError("medium bin out of range")
    if d % 2:
        r = next(i for i in range(len(H)+1) if i not in H)
        H.add(r)
    else:
        r = None
    B = d//2-1-(r or 0)
    for a in range(2*len(H)+1):
        b = B-a
        if a not in H and b not in H:
            return (a,b) if r is None else (r,a,b)
    raise RuntimeError("internal two-item exchange failed")


def guard_choices(m, q, small, medium, large, D, X, T):
    """Yield guards for one set of class choices and fixed tiny demands.

    small is a tuple of (corridor index, demand). The other two tuples are
    corridor indices only; no outer loop enumerates the corresponding demands.
    """
    names = tuple(f"r{i}" for i in range(q))
    D = min(D,max((a for _,a in small),default=0))
    band = min(m,D//2 + len(small)+q)
    for sig in itertools.product((*range(band),None),repeat=q):
        low = frozenset(r for r in sig if r is not None)
        high = sig.count(None)
        if len(low)+high != q or high > m-band:
            continue
        answer = minimum_prefix_cover(band,low,tuple(a for _,a in small))
        if answer is None:
            continue
        fee, _ = answer
        guards = [eq(f"d{j}", a) for j,a in small]
        guards.extend(le(X,f"d{j}") for j in medium)
        guards.extend(le(f"d{j}",T-1) for j in medium)
        guards.extend(le(T,f"d{j}") for j in large)
        guards.extend(le(band,r) if k is None else eq(r,k) for r,k in zip(names,sig))
        all_charges = plus(fee,*(plus(r,r,1) for r in names),*(f"d{j}" for j in medium+large))
        guards.append(le(all_charges,m*m))
        yield guards


def fast_cases(m, upper, q):
    p = len(upper)
    X, Q, T = thresholds(p,q)
    if m < T:
        for small in itertools.product(*(range(min(u,m*m)+1) for u in upper)):
            yield from guard_choices(m,q,tuple(enumerate(small)),(),(),m*m,X,T)
        return
    for classes in itertools.product(range(3), repeat=p):
        tiny = tuple(j for j,c in enumerate(classes) if c == 0)
        middle = tuple(j for j,c in enumerate(classes) if c == 1)
        large = tuple(j for j,c in enumerate(classes) if c == 2)
        if any(X > upper[j] or X == T for j in middle) or any(T > upper[j] for j in large):
            continue
        for vals in itertools.product(*(range(min(upper[j],X-1)+1) for j in tiny)):
            yield from guard_choices(m,q,tuple(zip(tiny,vals)),middle,large,X,X,T)


def decide_fast(data, flat=False):
    backend = Z3()
    return any(backend(names,guards) for names,guards in instances(data,flat=flat,packing=fast_cases))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input")
    cli.add_argument("--flat",action="store_true")
    args = cli.parse_args()
    with open(args.input,encoding="utf-8") as f:
        print("sat" if decide_fast(json.load(f),flat=args.flat) else "unsat")
