#!/usr/bin/env python3
"""Generate an untrusted corridor proposal; use NamedCli verify before solving."""
import json
import sys
from pathlib import Path


def propose(raw):
    names, edges, budget = raw["vertices"], raw["edges"], raw["m"]
    if type(names) is not list or any(type(v) is not str for v in names):
        raise ValueError("vertices must be an ordered list of distinct strings")
    index = {v: i for i, v in enumerate(names)}
    if len(index) != len(names):
        raise ValueError("duplicate vertex label")
    if not names:
        raise ValueError("empty graph: use NamedCli empty")
    if type(budget) is not int or budget < 0:
        raise ValueError("budget must be a nonnegative integer")
    if type(edges) is not list:
        raise ValueError("edges must be a list")
    adj = [set() for _ in names]
    for row in edges:
        if type(row) is not list or len(row) != 2:
            raise ValueError("edge must have exactly two names")
        u, v = (index[x] for x in row)
        if u == v:
            raise ValueError("self edge")
        adj[u].add(v)
        adj[v].add(u)
    adj = [sorted(xs) for xs in adj]
    marks = {i for i, xs in enumerate(adj) if len(xs) != 2}
    seen = set()
    for root in range(len(names)):
        if root in seen:
            continue
        queue = [root]
        seen.add(root)
        have_mark = False
        for u in queue:
            have_mark |= u in marks
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        if not have_mark:
            marks.add(root)
    marker_order = sorted(marks)
    mark_index = {v: i for i, v in enumerate(marker_order)}
    positions = [None] * len(names)
    for v, i in mark_index.items():
        positions[v] = [0, i]
    rows = []
    fuel = sum(map(len, adj))
    for start in marker_order:
        for first in adj[start]:
            path = [start, first]
            prev, curr = start, first
            # A positive first-mark return cannot visit the same directed
            # edge twice, and there are sum(degree) directed edges.
            while curr not in marks:
                if len(path) > 1 + fuel:
                    raise ValueError("first-mark return exceeded dart fuel")
                left, right = adj[curr]
                nxt = right if left == prev else left
                path.append(nxt)
                prev, curr = curr, nxt
            if (start, first) >= (curr, prev):
                continue
            e = len(rows)
            rows.append([mark_index[start], mark_index[curr], len(path) - 1])
            for i, v in enumerate(path[1:-1], 1):
                if positions[v] is not None:
                    raise ValueError("two retained interiors claim a vertex")
                positions[v] = [1, e, i]
    if any(p is None for p in positions):
        raise ValueError("unassigned original vertex")
    return {"graph": {"h": len(marker_order), "edges": rows, "m": budget}, "positions": positions}


def main():
    if len(sys.argv) != 3:
        raise SystemExit("usage: propose_corridors.py RAW.json PROPOSAL.json")
    try:
        result = propose(json.loads(Path(sys.argv[1]).read_text()))
        with Path(sys.argv[2]).open("x") as f:
            json.dump(result, f, separators=(",", ":"))
            f.write("\n")
    except (OSError, ValueError, TypeError, KeyError) as e:
        raise SystemExit(str(e))


if __name__ == "__main__":
    main()
