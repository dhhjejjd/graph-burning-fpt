"""Compare ordinary ball covering with the junction / path characterization."""
from collections import deque
from functools import cache
from itertools import combinations, product


def distances(adj, v):
    ds = [-1]*len(adj)
    ds[v] = 0
    queue = deque([v])
    while queue:
        a = queue.popleft()
        for b in adj[a]:
            if ds[b] < 0:
                ds[b] = ds[a]+1
                queue.append(b)
    return ds


def corridors(adj):
    markers = {v for v,neighbors in enumerate(adj) if len(neighbors)!=2}
    if not markers:
        markers.add(0)
    paths = []
    used = set()
    for a in sorted(markers):
        for b in adj[a]:
            if tuple(sorted((a,b))) in used:
                continue
            path = [a,b]
            used.add(tuple(sorted((a,b))))
            while path[-1] not in markers:
                u,v = path[-2:]
                z = next(w for w in adj[v] if w!=u)
                used.add(tuple(sorted((v,z))))
                path.append(z)
            paths.append(path)
    return markers,paths


def compare(adj, m):
    n = len(adj)
    dist = [distances(adj,v) for v in range(n)]
    full = (1<<n)-1
    markers,paths = corridors(adj)
    mask = sum(1<<v for v in markers)
    balls = [{sum(1<<v for v,d in enumerate(ds) if 0<=d<=r)
              for ds in dist} for r in range(m)]

    @cache
    def exact(r, covered):
        if r == -1 or covered == full:
            return covered == full
        return any(exact(r-1,covered|ball) for ball in balls[r])

    @cache
    def pack(capacities, demands):
        if not any(demands):
            return True
        if not capacities or sum(capacities)<sum(demands):
            return False
        for i,need in enumerate(demands):
            if need:
                ds = list(demands)
                ds[i] = max(0,need-capacities[0])
                if pack(capacities[1:], tuple(sorted(ds))):
                    return True
        return False

    def normalized():
        # Zero means this radius is available for an ordinary path ball.
        for choices in product(*[[0]+[b for b in options if b&mask] for options in balls]):
            if sum(bool(b) for b in choices)>len(markers):
                continue
            covered = 0
            for b in choices:
                covered |= b
            if covered&mask != mask:
                continue
            demands = []
            for path in paths:
                xs = [i for i in range(1,len(path)-1) if not covered&(1<<path[i])]
                assert not xs or len(xs)==1+xs[-1]-xs[0]
                demands.append(len(xs))
            caps = tuple(2*i+1 for i in reversed(range(m)) if not choices[i])
            if pack(caps,tuple(sorted(demands))):
                return True
        return False

    x,y = exact(m-1,0),normalized()
    assert x==y, (adj,m,x,y)
    return x


def graph(n, edges):
    adj = [[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    return adj


def subdivided(edges):
    fresh = 1+max(max(a,b) for a,b,length in edges)
    links = []
    for a,b,length in edges:
        route = [a,*range(fresh,fresh+length-1),b]
        fresh += length-1
        links.extend(zip(route,route[1:]))
    return graph(fresh,links)


def main():
    yes = no = 0
    for n in range(1,6):
        edges = list(combinations(range(n),2))
        for bits in range(1<<len(edges)):
            adj = graph(n,[e for i,e in enumerate(edges) if bits&(1<<i)])
            if -1 in distances(adj,0):
                continue
            for m in range(1,4):
                if compare(adj,m): yes+=1
                else: no+=1
    for edges in ([(0,1,6),(0,1,7),(0,1,8)],
                  [(0,0,8),(0,1,5),(1,1,7)],
                  [(0,0,9),(0,1,6)],[(0,0,15)],
                  [(0,1,3),(0,2,5),(0,3,7),(0,4,9)]):
        for m in range(1,6):
            if compare(subdivided(edges),m): yes+=1
            else: no+=1
    print('Cover vs. normal form:',yes,'yes,',no,'no')


if __name__ == '__main__':
    main()
