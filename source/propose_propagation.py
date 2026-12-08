#!/usr/bin/env python3
"""Exact bound proposals and optional LP-guided branching; Lean checks the result.
Usage: propose_propagation.py BOXED_MATRICES.json BUNDLE.json [MAX_NODES]
On exhausted limits, no bundle is written. No external solver is trusted.
"""
import json, math, sys
from collections import deque
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from propose_refutations import arrays, dual, NoProof, normalized_row, integer

class Builder:
    def __init__(self, matrix, node_budget):
        self.w = integer(matrix["width"])
        if self.w < 0: raise NoProof("negative declared width")
        self.base = [normalized_row(self.w, r) for r in matrix["rows"]]
        self.rows = list(self.base)  # stable ids, even across sibling trails
        self.watch = [[] for _ in range(self.w)]
        for i,(ts,_) in enumerate(self.base):
            for j in ts: self.watch[j].append(i)
        self.node_budget = node_budget
        self.nodes = self.cuts = 0
    def add(self, row):
        self.rows.append(row)
        return len(self.rows)-1
    def search(self, lower, upper, dirty, depth=0):
        if self.node_budget[0] <= 0 or depth > 90:
            raise NoProof("branch search limit reached")
        self.node_budget[0] -= 1
        self.nodes += 1
        trail = []
        todo, pending = deque(dirty), set(dirty)
        def finish(node):
            keep = set(node[-1])
            keep_trail = []
            for rid,d,uses in reversed(trail):
                if rid in keep:
                    keep.remove(rid)
                    keep.update(i for i,_ in uses)
                    keep_trail.append((rid,d,uses))
            return ("trail", list(reversed(keep_trail)), node, keep)
        while todo:
            i = todo.popleft(); pending.remove(i)
            ts,rhs = self.base[i]
            rest, used = 0, {}
            for j,a in ts.items():
                x,idx = lower[j] if a>0 else upper[j]
                rest += a*x
                used[j] = (idx,abs(a))
            if rest > rhs:
                deps = [(i,1)] + list(used.values())
                return finish(("close",deps,{x for x,_ in deps}))
            slack = rhs-rest
            for j,a in ts.items():
                # Based on the row's snapshot, so all used bounds have
                # the same meaning even if an earlier update tightened one.
                idx,_ = used[j]
                t = self.rows[idx][1]
                old = -t if a>0 else t
                v = (slack+a*old)//abs(a)
                chosen = upper if a>0 else lower
                z = v if a>0 else -v
                if (a>0 and z>=chosen[j][0]) or (a<0 and z<=chosen[j][0]):
                    continue
                deps = [(i,1)]+[u for k,u in used.items() if k!=j]
                rid = self.add(({j:1 if a>0 else -1},v))
                self.cuts += 1
                if self.cuts>200000:
                    raise NoProof("derived-row limit reached")
                chosen[j]=(z,rid)
                trail.append((rid,abs(a),deps))
                if lower[j][0]>upper[j][0]:
                    uses = [(lower[j][1],1),(upper[j][1],1)]
                    return finish(("close",uses,{k for k,_ in uses}))
                for c in self.watch[j]:
                    if c not in pending:
                        todo.append(c); pending.add(c)
        if all(l[0]==u[0] for l,u in zip(lower,upper)):
            raise NoProof("propagation admits an exact integral model")
        kept = list(range(len(self.base))) + list(dict.fromkeys(i for _,i in lower+upper if i>=len(self.base)))
        lp_rows = [self.rows[i] for i in kept]
        a,b = arrays(self.w,lp_rows)
        proposal = linprog(np.zeros(self.w), A_ub=a, b_ub=b, bounds=(None,None), method="highs")
        if not proposal.success:
            witness = dual(self.w, lp_rows,a,b)
            if witness is not None:
                deps = [(kept[i],k) for i,k in witness]
                return finish(("close",deps,{x for x,_ in deps}))
        # Prefer fractional Boolean columns, then narrower integral domains.
        feasible = []
        for j,((l,_),(u,_)) in enumerate(zip(lower,upper)):
            if l == u: continue
            xx = float(proposal.x[j]) if proposal.success else (l+u)/2
            frac = abs(xx-round(xx))>1e-7
            feasible.append(((not frac, u-l,-len(self.watch[j]),j),j,
                             min(max(math.floor(xx),l),u-1) if frac else (l+u)//2))
        if not feasible: raise NoProof("no branch suggested")
        _,j,k = min(feasible)
        lr=self.add(({j:1},k)); rr=self.add(({j:-1},-(k+1)))
        up=upper.copy(); up[j]=(k,lr)
        lo=lower.copy(); lo[j]=(k+1,rr)
        left=self.search(lower.copy(),up,self.watch[j],depth+1)
        right=self.search(lo,upper.copy(),self.watch[j],depth+1)
        used=(left[-1]-{lr}) | (right[-1]-{rr})
        return finish(("split",j,k,lr,rr,left,right,used))
    def initialize(self):
        lo,hi=[None]*self.w,[None]*self.w
        for i,(ts,b) in enumerate(self.base):
            if len(ts)!=1: continue
            j,a=next(iter(ts.items()))
            if a==1 and (hi[j] is None or b<hi[j][0]): hi[j]=(b,i)
            if a==-1 and (lo[j] is None or -b>lo[j][0]): lo[j]=(-b,i)
        if any(x is None for x in lo+hi):
            raise NoProof("finite explicit unit bounds required")
        for j,(l,u) in enumerate(zip(lo,hi)):
            if l[0]>u[0]:
                return ("close",[(l[1],1),(u[1],1)],{l[1],u[1]})
        return self.search(lo,hi,range(len(self.base)))
    def encode(self,node,active):
        kind,*parts=node
        if kind=="trail":
            trail,body,_=parts
            pos={r:i for i,r in enumerate(active)}
            cuts=[]
            for serial,(rid,d,uses) in enumerate(trail):
                # Store shifted positions by keeping statistics relative to
                # the start of this trail; no sibling row is visible.
                cuts.append((d,[[pos[i]+serial,k] for i,k in uses]))
                pos[rid]=-serial-1
            child=self.encode(body,[rid for rid,_,_ in reversed(trail)]+active)
            for d,uses in reversed(cuts): child=[1,d,uses,child]
            return child
        if kind=="close":
            uses,_=parts
            pos={r:i for i,r in enumerate(active)}
            return [0,[[pos[i],k] for i,k in uses]]
        j,k,lr,rr,left,right,_=parts
        return [2,[[j,1]],k,self.encode(left,[lr]+active),self.encode(right,[rr]+active)]
    def prove(self):
        out=self.initialize()
        return self.encode(out,list(range(len(self.base))))

def main():
    if not 3<=len(sys.argv)<=4:
        raise SystemExit(__doc__)
    src,dst=map(Path,sys.argv[1:3])
    budget=[int(sys.argv[3]) if len(sys.argv)==4 else 3000]
    sys.setrecursionlimit(20000)
    try:
        proofs=[]
        for k,m in enumerate(json.loads(src.read_text())):
            b=Builder(m,budget)
            proofs.append(b.prove())
            print(f"case {k}: {b.nodes} search node(s); {b.cuts} candidate cut(s)",file=sys.stderr)
        with dst.open("x") as f:
            json.dump({"proofs":proofs},f,separators=(",",":"))
            f.write("\n")
    except (NoProof,ValueError,TypeError,KeyError,OverflowError,OSError) as e:
        raise SystemExit(f"UNKNOWN (no certificate): {e}")

if __name__=="__main__": main()
