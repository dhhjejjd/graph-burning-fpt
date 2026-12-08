"""Real mixed branch on a large explicit three-loop graph with pinned geometry."""
from collections import deque
from math import isqrt
from check_geometry import corridors, subdivided
from odd_reservoir import wide_threshold, weight
from reference_solver import Formula, geometry_certified, recursive_bins, recover_graph_model, op


def need(b):
    if not b:
        raise RuntimeError("large-graph verification failed")


def check(adj, sequence, m):
    # Time-labelled shortest-arrival propagation, independent of construction.
    n=len(adj)
    arrival=[m+1]*n
    queue=deque()
    time=0
    active=deque()
    for i,c in enumerate(sequence):
        while queue and queue[0][0]<=i:
            t,v=queue.popleft()
            if arrival[v]!=t:
                continue
            for u in adj[v]:
                if arrival[u]>t+1:
                    arrival[u]=t+1
                    queue.append((t+1,u))
        need(arrival[c]>=i)
        arrival[c]=i
        # Source enters the chronological queue in front of pending time i+1:
        queue.appendleft((i,c))
    while queue:
        t,v=queue.popleft()
        if arrival[v]!=t or t>=m-1:
            continue
        for u in adj[v]:
            if arrival[u]>t+1:
                arrival[u]=t+1
                queue.append((t+1,u))
    need(len(sequence)<=m and max(arrival)<m)


def run(extra):
    T=wide_threshold(2,3)
    m=400
    r=m-1
    D=[T+extra,4,m*m-weight(r)-4-T]
    lengths=[d+2*r+1 for d in D]
    adj=subdivided([(0,0,L) for L in lengths])
    marks,paths=corridors(adj)
    f=Formula()
    homes,balls,demands=geometry_certified(f,adj,m,1,sorted(marks),paths)
    radius,home,x=balls[0]
    for name,value in zip((radius,home,x),(r,0,0)):
        f.require(op('=',name,value))
    needs=[len(path)-2-2*r for path in paths]
    # With the pinned central ball, these are valid corridor-specific bounds.
    rec=recursive_bins(f,m,[radius],demands,1,needs,wide=True)
    slots=rec.radii
    for s,value in zip(slots,(0,1)):
        f.require(op('=',s,value))
    sol=f.solve()
    if extra:
        need(sol is None)
        print("Adding one uncovered vertex: same pinned branch UNSAT.")
        return
    need(sol is not None)
    need([sol[d] for d in demands]==needs)
    seq=recover_graph_model(adj,m,paths,homes,balls,demands,rec,sol,certified=True)
    check(adj,seq,m)
    print(f"Wide branch and certified geometry: {len(adj)} vertices, marker plus 3 loops, actual mixed-model burn in {len(seq)} rounds.")


if __name__ == "__main__":
    run(0)
    run(1)
