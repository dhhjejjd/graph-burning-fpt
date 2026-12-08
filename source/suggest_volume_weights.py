#!/usr/bin/env python3
"""Optional untrusted LP proposer. Lean must independently verify the weights."""
import json
import math
import sys

from check_compact_optimal import load, require
from check_volume_certificate import profile


def propose(graph, k):
    import numpy as np
    from scipy.optimize import linprog

    names = graph["vertices"]
    n = len(names)
    require(0 <= k < n <= 256 and k <= 48, "optional LP proposer size guard")
    p = {name:i for i,name in enumerate(names)}
    require(len(p) == n, "duplicate name")
    next_sets = [set() for _ in names]
    for a,b in graph["edges"]:
        u,v = p[a],p[b]
        require(u != v, "loop in raw graph")
        next_sets[u].add(v)
        next_sets[v].add(u)
    if k == 0:
        return [[names[0],1]]

    # For each radius and center, require cap[r] >= weight of that ball.
    rows = [{v} for v in range(n)]
    constraints = np.zeros((k*n,n+k),dtype=np.float64)
    for r in range(k):
        for v,ball in enumerate(rows):
            constraints[r*n+v,list(ball)] = 1
            constraints[r*n+v,n+r] = -1
        if r+1 != k:
            rows = [s | {u for v in s for u in next_sets[v]} for s in rows]
    objective = np.array([0]*n+[1]*k)
    equality = np.array([[1]*n+[0]*k])
    fit = linprog(objective,A_ub=constraints,b_ub=np.zeros(k*n),
                  A_eq=equality,b_eq=[1],method="highs")
    require(fit.success and fit.fun < 1-1e-9,"no strict numeric LP witness proposed")
    for scale in (100,10000,1_000_000,1_000_000_000):
        values = [max(0,round(scale*y)) for y in fit.x[:n]]
        gcd = math.gcd(*values)
        if gcd <= 0:
            continue
        weights = {v:a//gcd for v,a in zip(names,values) if a}
        # Numerical output is a hint only. Recheck all arithmetic exactly,
        # then leave the final certification to the independent Lean checker.
        if sum(profile(graph,k,weights)) < sum(weights.values()):
            return list(weights.items())
    raise ValueError("numeric witness did not survive exact integer conversion")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: suggest_volume_weights.py RAW.json LOWER_BUDGET")
    try:
        print(json.dumps(propose(load(sys.argv[1]),int(sys.argv[2])),
                         ensure_ascii=False,separators=(",",":")))
    except (ImportError,ValueError,KeyError,TypeError,OSError) as e:
        sys.exit(str(e))
