#!/usr/bin/env python3
"""Optional exact-rational infeasibility proposer for diagnostic fixtures.

The checker does not import this script or trust any output until it has
regenerated the original matrices. Integer-only infeasibility is intentionally
not decided by this proposer; the Lean branch generator handles that case.
"""
import json
import sys

def row_certificate(matrix):
    width = matrix['width']
    store = {}
    for i,r in enumerate(matrix['rows']):
        coeff = [0]*width
        for j,a in r['terms']:
            coeff[j] += a
        v=tuple(coeff)
        if v not in store or r['rhs'] < store[v][0]:
            store[v] = (r['rhs'], {i:1})
    zero=(0,)*width
    todo=set(range(width))
    while True:
        if zero in store and store[zero][0] < 0:
            return [0,sorted(store[zero][1].items())]
        if not todo:
            raise ValueError('no real contradiction; use the exact integer generator')
        j=min(sorted(todo),key=lambda i:
              sum(v[i]>0 for v in store)*sum(v[i]<0 for v in store))
        todo.remove(j)
        ps=[v for v in store if v[j]>0]
        ns=[v for v in store if v[j]<0]
        keep={v:r for v,r in store.items() if v[j]==0}
        for p in ps:
            for n in ns:
                a,b=-n[j],p[j]
                v=tuple(a*x+b*y for x,y in zip(p,n))
                d=a*store[p][0]+b*store[n][0]
                if v not in keep or d < keep[v][0]:
                    used={i:a*c for i,c in store[p][1].items()}
                    for i,c in store[n][1].items():
                        used[i]=used.get(i,0)+b*c
                    keep[v]=d,used
        store=keep

if __name__=='__main__':
    with open(sys.argv[1]) as f:
        proofs=[row_certificate(m) for m in json.load(f)]
    json.dump({'proofs':proofs,'depth':1},sys.stdout,separators=(',',':'))
    print()
