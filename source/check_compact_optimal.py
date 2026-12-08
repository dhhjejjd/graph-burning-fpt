#!/usr/bin/env python3
"""Independent raw-label firing validation. It does not replace the Lean lower-bound proof."""
import json
import sys


def require(ok, note):
    if not ok:
        raise ValueError(note)


def load(path):
    with open(path, encoding="utf-8") as src:
        return json.load(src)


def check_history(graph, history, rounds):
    labels = graph["vertices"]
    require(type(labels) is list and all(type(v) is str for v in labels), "invalid vertex table")
    require(len(set(labels)) == len(labels), "duplicate raw label")
    require(type(history) is list and len(history) == rounds, "history length disagrees with checked optimum")
    adj = {v:set() for v in labels}
    for x,y in graph["edges"]:
        require(x in adj and y in adj and x != y, "invalid edge")
        adj[x].add(y)
        adj[y].add(x)
    ash=set()
    for x in history:
        require(x in adj and x not in ash, "illegal ignition or unknown original label")
        ash = ash | {x} | {v for u in ash for v in adj[u]}
    require(len(ash)==len(labels), "original graph not covered")
    return rounds


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: check_compact_optimal.py RAW.json CERT.json NAMES.json")
    try:
        g,c,h = map(load,sys.argv[1:])
        k=c["rounds"]
        require(type(k) is int and k>=0,"invalid rounds")
        print(f"independent original adjacency replay: {check_history(g,h,k)} legal rounds")
    except (OSError, ValueError, TypeError, KeyError) as e:
        sys.exit(str(e))
