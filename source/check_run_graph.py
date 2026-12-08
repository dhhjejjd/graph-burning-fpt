#!/usr/bin/env python3
"""Independent arithmetic verification of compressed corridor covers and optional explicit histories."""
import heapq
import json
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def natural(x):
    return type(x) is int and 0 <= x


def read_graph(graph):
    h, m, edges = (graph[k] for k in ("h", "m", "edges"))
    require(natural(h) and h > 0 and natural(m), "graph header")
    require(type(edges) is list, "corridor list")
    for edge in edges:
        require(type(edge) is list and len(edge) == 3 and all(map(natural, edge)), "corridor record")
        a, b, k = edge
        require(a < h and b < h and k >= 1 and (a != b or k >= 2), "corridor endpoints or length")
    return h, m, edges


def wire(x, h, edges, home=False):
    require(type(x) is list and all(map(natural, x)), "vertex format")
    if len(x) == 2 and x[0] == 0 and x[1] < h:
        return tuple(x)
    if len(x) == 3 and x[0] == 1 and x[1] < len(edges) and (home or 0 < x[2]) and x[2] < edges[x[1]][2]:
        return tuple(x)
    raise ValueError("vertex not in graph")


def distances(edges, h, sources):
    adj = [[] for _ in range(h)]
    for a, b, k in edges:
        adj[a].append((b, k))
        adj[b].append((a, k))
    d = [None] * h
    heap = list(sources)
    heapq.heapify(heap)
    while heap:
        cost, idx = heapq.heappop(heap)
        if d[idx] is not None:
            continue
        d[idx] = cost
        for other, length in adj[idx]:
            if d[other] is None:
                heapq.heappush(heap, (cost + length, other))
    return d


def verify(graph, cert):
    h, m, edges = read_graph(graph)
    require(natural(cert["m"]) and cert["m"] == m, "budget mismatch")
    ss, rows = cert["specials"], cert["rows"]
    require(type(ss) is list and type(rows) is list and len(rows) == len(edges), "row count")
    ranges, covered = [], [False] * h
    fwd, bwd = [0] * len(edges), [0] * len(edges)
    for rec in ss:
        q = rec["radius"]
        require(natural(q) and q < m, "special radius outside budget")
        ranges.append((q, q + 1))
        v = wire(rec["center"], h, edges, home=True)
        if v[0] == 0:
            access = [(0, v[1])]
        else:
            _, e, x = v
            a, b, k = edges[e]
            require(min(x, k - x) <= q, "special source misses all markers")
            access = [(x, a), (k - x, b)]
            if x <= q:
                fwd[e] = max(fwd[e], min(k - 1, x + q))
            if k - x <= q:
                bwd[e] = max(bwd[e], min(k - 1, k - x + q))
        d = distances(edges, h, access)
        for a, dist in enumerate(d):
            covered[a] |= dist is not None and dist <= q
        for e, (a, b, k) in enumerate(edges):
            if d[a] is not None:
                fwd[e] = max(fwd[e], min(k - 1, q - d[a]))
            if d[b] is not None:
                bwd[e] = max(bwd[e], min(k - 1, q - d[b]))
    require(all(covered), "some marker is uncovered")
    for e, row in enumerate(rows):
        require(type(row) is list, "invalid interval row")
        mass = 0
        for pair in row:
            require(type(pair) is list and len(pair) == 2 and all(map(natural, pair)), "bad interval")
            lo, hi = pair
            require(lo < hi <= m, "empty or out-of-range interval")
            mass += hi * hi - lo * lo
            ranges.append((lo, hi))
        require(mass >= max(0, edges[e][2] - 1 - fwd[e] - bwd[e]), "insufficient gap capacity")
    end = 0
    for lo, hi in sorted(ranges):
        require(end <= lo, "overlap in source and ordinary radii")
        end = hi
    return sum(map(len, rows)), h + sum(k - 1 for _, _, k in edges)


def verify_history(graph, hist):
    h, m, edges = read_graph(graph)
    require(type(hist) is list and len(hist) <= m, "history longer than budget")
    n = h + sum(k - 1 for _, _, k in edges)
    require(n <= 100_000, "independent explicit-history checker size guard")
    adj = {(0, a): set() for a in range(h)}
    for e, (a, b, k) in enumerate(edges):
        path = [(0, a)] + [(1, e, x) for x in range(1, k)] + [(0, b)]
        for x, y in zip(path, path[1:]):
            adj.setdefault(x, set()).add(y)
            adj.setdefault(y, set()).add(x)
    ash = set()
    for raw in hist:
        v = wire(raw, h, edges)
        require(v not in ash, "attempted to ignite a previously burned vertex")
        ash = ash | {v} | {w for u in ash for w in adj[u]}
    require(len(ash) == n, "history did not burn every vertex")
    return len(hist)


def load(path):
    with open(path, encoding="utf-8") as fd:
        return json.load(fd)


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4):
        sys.exit("usage: check_run_graph.py GRAPH.json PLAN.json [HISTORY.json]")
    try:
        graph = load(sys.argv[1])
        counts = verify(graph, load(sys.argv[2]))
        print(f"independent graph-plan check: {counts[0]} intervals, {counts[1]} vertices")
        if len(sys.argv) == 4:
            print(f"independent explicit history: {verify_history(graph, load(sys.argv[3]))} legal rounds")
    except (ValueError, TypeError, OSError, KeyError, IndexError) as e:
        sys.exit(str(e))
