#!/usr/bin/env python3
"""Independent raw graph check. General soundness is proved in Lean."""
import sys
from collections import deque
from check_compact_optimal import check_history, load, require


def check(graph, cert):
    require(cert["kind"] == "optimal-pair-names", "wrong certificate kind")
    names = graph["vertices"]
    n = len(names)
    require(len(set(names)) == n, "duplicate vertices")
    budget = cert["rounds"]
    require(type(budget) is int and 3 <= budget <= n, "invalid pair optimum")
    k = budget - 1
    T = cert["targets"]
    if T is None:
        target = set(names)
    else:
        require(type(T) is list and set(T) <= set(names) and len(set(T)) == len(T),
                "bad target list")
        target = set(T)
    adj = {v:set() for v in names}
    for v,w in graph["edges"]:
        require(v in adj and w in adj and v != w, "invalid raw edge")
        adj[v].add(w)
        adj[w].add(v)
    distances = []
    for v in names:
        q,d = deque([v]),{v:0}
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in d:
                    d[w] = d[u]+1
                    q.append(w)
        distances.append(d)
    rows = [[{v for v,s in d.items() if s <= r} for d in distances] for r in range(k)]
    least = n+1
    for left in rows[-1]:
        for right in rows[-2]:
            remaining = target-left-right
            cap = sum(max(len(remaining & s) for s in row) for row in rows[:-2])
            require(cap < len(remaining), "a candidate pair was not rejected")
            least = min(least,len(remaining)-cap)
    print(f"independent paired lower check: {n*n} pairs, minimum strict margin {least}")
    require(type(cert["names"]) is list and len(cert["names"]) == budget, "wrong history length")
    print(f"independent original adjacency replay: {check_history(graph,cert['names'],budget)} legal rounds")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: check_pair_certificate.py GRAPH CERT")
    try:
        check(load(sys.argv[1]),load(sys.argv[2]))
    except (OSError, TypeError, KeyError, ValueError) as exc:
        sys.exit(str(exc))
