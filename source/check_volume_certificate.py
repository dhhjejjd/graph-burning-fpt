#!/usr/bin/env python3
"""Independently recompute a volume lower certificate on original raw names."""
import sys
from check_compact_optimal import load, require, check_history


def profile(graph, budget, weights):
    labels = graph["vertices"]
    require(len(set(labels)) == len(labels), "duplicate raw vertex")
    require(type(budget) is int and 0 <= budget < len(labels), "invalid lower budget")
    adj = {x:set() for x in labels}
    for u,v in graph["edges"]:
        require(u in adj and v in adj and u != v, "bad raw edge")
        adj[u].add(v)
        adj[v].add(u)
    rows = [{x} for x in labels]
    caps = []
    for r in range(budget):
        caps.append(max((sum(weights.get(x, 0) for x in ball) for ball in rows),default=0))
        if r+1 < budget:
            rows = [b | {v for u in b for v in adj[u]} for b in rows]
    return caps


def weights_of(graph, cert):
    labels = set(graph["vertices"])
    if cert["kind"] == "optimal-volume":
        T = cert["targets"]
        if T is None:
            return dict.fromkeys(labels, 1)
        require(type(T) is list and all(type(x) is str for x in T), "bad target syntax")
        require(len(set(T)) == len(T) and set(T) <= labels, "duplicate or unknown target")
        return dict.fromkeys(T, 1)
    require(cert["kind"] == "optimal-weighted" and type(cert["weights"]) is list, "unknown kind")
    W = {}
    for p in cert["weights"]:
        require(type(p) is list and len(p) == 2, "bad weighted entry")
        v,w = p
        require(v in labels and v not in W and type(w) is int and w >= 0, "bad or duplicate weight")
        W[v] = w
    return W


if __name__ == "__main__":
    if len(sys.argv) not in (3,4):
        sys.exit("usage: check_volume_certificate.py GRAPH CERT [HISTORY]")
    try:
        g,c = (load(p) for p in sys.argv[1:3])
        k=c["rounds"]
        require(type(k) is int and 0<k<=len(g["vertices"]), "invalid claim")
        weights=weights_of(g,c)
        caps=profile(g,k-1,weights)
        total=sum(weights.values())
        require(sum(caps)<total,"the declared weights do not refute the smaller budget")
        print(f"independent certified lower check: {caps}; {sum(caps)} < {total}")
        if len(sys.argv)==4:
            print(f"independent original adjacency replay: {check_history(g,load(sys.argv[3]),k)} legal rounds")
    except (OSError, TypeError, KeyError, ValueError) as e:
        sys.exit(str(e))
