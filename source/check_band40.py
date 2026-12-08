"""Independent tiny-graph regressions and non-expanding large-instance smoke."""
from collections import deque
from itertools import product

from band_reference import decide, instances, Z3
from finite_band import minimum_prefix_cover


def require(x, message):
    if not x:
        raise RuntimeError(message)


def explicit_truth(data):
    m, h = data["budget"], data["marks"]
    adj = [set() for _ in range(h)]
    for a, b, length in data["edges"]:
        u = a
        for _ in range(length-1):
            v = len(adj)
            adj.append({u})
            adj[u].add(v)
            u = v
        adj[u].add(b)
        adj[b].add(u)
    n = len(adj)
    if not n:
        return True
    if m > n:
        return True
    weights = []
    for v in range(n):
        d = [None]*n
        d[v] = 0
        Q = deque([v])
        while Q:
            u = Q.popleft()
            for w in adj[u]:
                if d[w] is None:
                    d[w] = d[u]+1
                    Q.append(w)
        weights.append([sum(1<<i for i,x in enumerate(d) if x is not None and x<=r) for r in range(m)])
    cov = {0}
    for r in range(m):
        cov = {state|weights[v][r] for state in cov for v in range(n)}
    return (1<<n)-1 in cov


def brute_fee(band,H,D):
    values = [r for r in range(band) if r not in H]
    best = None
    for act in product(range(-1,len(D)),repeat=len(values)):
        actual = [0]*len(D)
        for r, i in zip(values,act):
            if i >= 0:
                actual[i] += 2*r+1
        if all(t >= d for t,d in zip(actual,D)):
            c=sum(actual)
            if best is None or c<best:
                best=c
    return best


def main():
    expected = [(0,(),()),(1,(0,),(1,)),(5,(0,2),(1,4)),
                (6,(),(4,4,1)),(3,(0,),(2,7)),(3,(),(2,0,1,0))]
    num=0
    for a,H,d in expected:
        for delta in range(4):
            H=frozenset(H)
            D=tuple(x+delta for x in d)
            sol=minimum_prefix_cover(a,H,D)
            e=brute_fee(a,H,D)
            require((None if sol is None else sol[0]) == e,(a,H,D,sol,e))
            if sol is not None:
                fee,owners=sol
                rs=[r for row in owners for r in row]
                require(len(rs)==len(set(rs)) and all(r not in H and 0<=r<a for r in rs),"ownership")
                require(sum(2*r+1 for r in rs)==fee,"charge")
                require(all(sum(2*r+1 for r in row)>=t for row,t in zip(owners,D)),"coverage")
            num+=1
    print(f"{num} DP minimum/ownership regressions")
    topologies = [(0,[]),(1,[]),(2,[]),(2,[(0,1,1)]),(1,[(0,0,3)]),
         (1,[(0,0,4),(0,0,3)]),(2,[(0,1,4),(0,1,1)]),
         (2,[(0,1,3),(0,1,3)]),(2,[(0,1,3),(1,1,3)]),
         (2,[(0,0,3),(1,1,3)])]
    count=0
    for h,E in topologies:
        for m in range(4):
            data={"marks":h,"budget":m,"edges":E}
            expected=explicit_truth(data)
            actual=decide(data)
            require(actual==expected, (data,expected,actual))
            count+=1
    for m in (1,2,3):
        data={"marks":1,"budget":m,"edges":[(0,0,5)]}
        require(decide(data,flat=True)==explicit_truth(data),("flat",data))
        count+=1
    print(f"{count} ILP graph regressions, including literal conjunctions")
    giant={"marks":1,"budget":10**40,"edges":[(0,0,10**60),(0,0,10**60+5)]}
    names,guards=next(instances(giant,flat=False))
    require(len(names)==8 and Z3()(names,guards),"giant first branch")
    print(f"giant first branch sat with {len(names)} integer variables and {len(guards)} symbolic constraints")


if __name__=="__main__":
    main()
