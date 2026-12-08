"""Connected simple graphs. Reference QF_LIA compiler and witness recovery.
Uses libz3 via its C API; the theoretical ILP time bound concerns Lenstra.
"""
import ctypes as C
from ctypes.util import find_library
from functools import cache
from itertools import combinations
from heapq import heapify, heappush, heappop
from math import isqrt
import re
from check_geometry import corridors, distances, graph, subdivided
from odd_reservoir import cutoff, threshold, partition, weight


def op(f, *xs):
    return '('+f+' '+' '.join(map(str,xs))+')'


def total(xs):
    return op('+',0,*xs) if xs else '0'


def extremum(a,b,rel):
    return op('ite',op(rel,a,b),a,b)


def select(index, values):
    result = values[-1]
    for i in reversed(range(len(values)-1)):
        result = op('ite',op('=',index,i),values[i],result)
    return result


class Formula:
    def __init__(self):
        self.lines = ['(set-logic QF_LIA)']
        self.names = []

    def var(self,lo,hi):
        name = 'v'+str(len(self.names))
        self.names.append(name)
        self.lines.append('(declare-const '+name+' Int)')
        self.require(op('<=',lo,name,hi))
        return name

    def named_var(self,expr,lo,hi):
        name = self.var(lo,hi)
        self.require(op('=',name,expr))
        return name

    def term(self,expr):
        name = 'e'+str(len(self.lines))
        self.lines.append('(define-fun '+name+' () Int '+str(expr)+')')
        return name

    def require(self,expr):
        self.lines.append('(assert '+expr+')')

    def distinct(self,names):
        if len(names)>1:
            self.require(op('distinct',*names))

    def solve(self):
        api = library()
        cfg = api.Z3_mk_config()
        ctx = api.Z3_mk_context(cfg)
        api.Z3_del_config(cfg)
        def query(text):
            return api.Z3_eval_smtlib2_string(ctx,text.encode()).decode().strip()
        try:
            verdict = query('\n'.join(self.lines+['(check-sat)']))
            if verdict=='unsat':
                return None
            if verdict!='sat':
                raise RuntimeError(verdict)
            if not self.names:
                return {}
            values = query('(get-value ('+' '.join(self.names)+'))')
            pairs = re.findall(r'\((v\d+)\s+(\d+|\(-\s+\d+\))\)',values)
            result = {k: int(v) if v.isdigit() else -int(v[3:-1]) for k,v in pairs}
            assert len(result)==len(self.names),values
            return result
        finally:
            api.Z3_del_context(ctx)


@cache
def library():
    path = find_library('z3')
    if not path:
        raise RuntimeError('libz3 is required')
    api=C.CDLL(path)
    for name,args,out in [
        ('Z3_mk_config',[],C.c_void_p),('Z3_del_config',[C.c_void_p],None),
        ('Z3_mk_context',[C.c_void_p],C.c_void_p),('Z3_del_context',[C.c_void_p],None),
        ('Z3_eval_smtlib2_string',[C.c_void_p,C.c_char_p],C.c_char_p)]:
        fn=getattr(api,name)
        fn.argtypes=args
        fn.restype=out
    return api


def geometry(f,adj,m,q,markers,paths):
    ds={v:distances(adj,v) for v in markers}
    homes=[(v,) for v in markers]+[p for p in paths if len(p)>2]
    balls=[]
    reaches={v:[] for v in markers}
    left=[0]*len(paths)
    right=[0]*len(paths)
    for _ in range(q):
        r=f.var(0,m-1)
        h=f.var(0,len(homes)-1)
        x=f.var(0,len(adj))
        f.require(op('<=',x,select(h,[0 if len(p)==1 else len(p)-2 for p in homes])))
        f.require(op('>=',x,select(h,[0 if len(p)==1 else 1 for p in homes])))
        margin={}
        for v in markers:
            terms=[ds[v][p[0]] if len(p)==1 else extremum(
                op('+',x,ds[v][p[0]]),op('-',len(p)-1+ds[v][p[-1]],x),'<=') for p in homes]
            margin[v]=f.term(op('-',r,select(h,terms)))
            reaches[v].append(op('>=',margin[v],0))
        f.require(op('or',*[reaches[v][-1] for v in markers]))
        for i,p in enumerate(paths):
            L=len(p)-1
            a=margin[p[0]]
            b=margin[p[-1]]
            if L>=2:
                here=op('=',h,homes.index(p))
                a=f.term(op('ite',op('and',here,op('<=',x,r)),
                           extremum(a,op('+',x,r),'>='),a))
                b=f.term(op('ite',op('and',here,op('>=',op('+',x,r),L)),
                           extremum(b,op('+',op('-',L,x),r),'>='),b))
            left[i]=f.term(extremum(left[i],a,'>='))
            right[i]=f.term(extremum(right[i],b,'>='))
        balls.append((r,h,x))
    for v in markers:
        f.require(op('or',*reaches[v]) if reaches[v] else 'false')
    f.distinct([r for r,h,x in balls])
    d=[f.named_var(extremum(0,op('-',len(p)-2,a,b),'>='),0,len(p)-2)
       for p,a,b in zip(paths,left,right)]
    return homes,balls,d


def explicit_bins(f,m,used,demands):
    if not demands:
        return lambda sol,ds: []
    # Called only when m is itself bounded by a parameter-only cutoff.
    owners=[f.var(0,len(demands)) for _ in range(m)]
    for r in used:
        f.require(op('=',select(r,owners),0))
    for i,d in enumerate(demands,1):
        f.require(op('>=',total([op('ite',op('=',o,i),weight(r),0)
                                for r,o in enumerate(owners)]),d))
    return lambda sol,ds: [[r for r,o in enumerate(owners) if sol[o]==i+1]
                           for i in range(len(ds))]


def recursive_bins(f,m,used,demands,t,upper=None):
    # t small bins; Q is a deterministic upper bound on the current hole count.
    p=len(demands)
    if p < 1 or not 0 <= t <= p or (upper is not None and
       (len(upper) != p or min(upper) < 0)):
        raise ValueError("invalid mixed branch parameters")
    if upper is not None:
        for d,u in zip(demands,upper):
            f.require(op('<=',d,u))
    for d in demands:
        f.require(op('>=',d,0))
    sorted_upper = sorted(upper) if upper is not None else None
    order=[f.var(0,p-1) for _ in range(p)]
    f.distinct(order)
    ds=[f.term(select(i,demands)) for i in order]
    for a,b in zip(ds,ds[1:]):
        f.require(op('<=',a,b))
    Q=len(used)
    slots=[]
    occupied=list(used)
    all_weights=[op('+',1,op('*',2,r)) for r in used]
    for i in range(t):
        T=threshold(p-i,Q)
        f.require(op('<',ds[i],T))
        group=[]
        local_weights=[]
        U = max(0,T-1)
        if sorted_upper is not None:
            U = min(U,sorted_upper[i])
        c = min(m,isqrt(U))
        for _ in range(c):
            r=f.var(-1,m-1)
            occupied.append(f.term(op('ite',op('=',r,-1),-len(occupied)-1,r)))
            local_weights.append(f.term(op('ite',op('=',r,-1),0,op('+',1,op('*',2,r)))))
            group.append(r)
        f.require(op('>=',total(local_weights),ds[i]))
        slots.append(group)
        all_weights.extend(local_weights)
        Q+=c
    f.distinct(occupied)
    if t<p:
        T=threshold(p-t,Q)
        f.require(op('>=',ds[t],T))
        f.require(op('<=',total(ds[t:]),op('-',m*m,total(all_weights))))

    def recover(sol,needs):
        ids=[sol[i] for i in order]
        out=[[] for _ in ids]
        if sorted(ids) != list(range(p)):
            raise ValueError("bad bin permutation")
        hole_list=[sol[r] for r in used]
        if any(not 0 <= r < m for r in hole_list):
            raise ValueError("bad special radius")
        for i,group in zip(ids,slots):
            values=[sol[r] for r in group]
            if any(not -1 <= r < m for r in values):
                raise ValueError("bad small-slot radius")
            out[i]=[r for r in values if r>=0]
            hole_list.extend(out[i])
        holes=set(hole_list)
        if len(holes) != len(hole_list):
            raise ValueError("repeated real radius")
        if t<p:
            targets=[needs[i] for i in ids[t:]]
            targets[-1]+=m*m-sum(map(weight,holes))-sum(targets)
            for i,items in zip(ids[t:],partition(m,holes,targets)):
                out[i]=items
        if any(sum(map(weight,group))<d for group,d in zip(out,needs)):
            raise ValueError("model recovery left an unmet demand")
        return out
    return recover


def ball_union(adj,centers):
    """Max-residual propagation. Each finalized vertex sends at most once."""
    heap=[(-r,c) for r,c in centers.items()]
    heapify(heap)
    covered=set()
    while heap:
        neg,v=heappop(heap)
        if v in covered:
            continue
        covered.add(v)
        if neg<0:
            for u in adj[v]:
                if u not in covered:
                    heappush(heap,(neg+1,u))
    return covered


def legalize(adj,m,centers):
    burned=set()
    frontier=set()
    cursor=0
    seq=[]
    for r in reversed(range(m)):
        if len(burned)==len(adj):
            break
        spread={v for u in frontier for v in adj[u] if v not in burned}
        if len(spread)+len(burned)==len(adj):
            c=next(v for v in spread)
        else:
            c=centers.get(r,0)
            if c in burned or c in spread:
                while cursor in burned or cursor in spread:
                    # Do not discard newly spread vertices permanently except
                    # as members of this round's spread, which will now burn.
                    cursor+=1
                c=cursor
        if c in burned:
            raise ValueError("illegal repeat ignition")
        seq.append(c)
        frontier=spread|{c}
        burned.update(frontier)
    if len(burned)!=len(adj):
        raise ValueError("burning sequence did not finish in time")
    return seq


def recover_graph_model(adj,m,paths,homes,balls,ds,recover,sol):
    centers={sol[r]:homes[sol[h]][sol[x]] for r,h,x in balls}
    burned=ball_union(adj,centers)
    intervals=[[v for v in p[1:-1] if v not in burned] for p in paths]
    needs=list(map(len,intervals))
    if [sol[d] for d in ds] != needs:
        raise ValueError("symbolic residual lengths disagree with graph distances")
    groups=recover(sol,needs)
    for interval,group in zip(intervals,groups):
        pos=0
        for r in group:
            take=min(weight(r),len(interval)-pos)
            if take:
                if r in centers:
                    raise ValueError("repeated center radius")
                centers[r]=interval[pos+take//2]
                pos+=take
        if pos!=len(interval):
            raise ValueError("uncovered interval")
    if len(ball_union(adj,centers)) != len(adj):
        raise ValueError("recovered balls do not cover the original graph")
    return legalize(adj,m,centers)


def witness(adj,m,force_recursive=False):
    if not adj or m<0:
        raise ValueError('expected nonempty graph and nonnegative round budget')
    if -1 in distances(adj,0):
        raise ValueError('connected graphs required')
    if m==0:
        return None
    m=min(len(adj),m)
    marks,paths=corridors(adj)
    paths=[p for p in paths if len(p)>2]  # direct edges stay in adj for distances
    marks=sorted(marks)
    for q in range(1,min(m,len(marks))+1):
        base=Formula()
        homes,balls,ds=geometry(base,adj,m,q,marks,paths)
        used=[r for r,h,x in balls]
        direct=(not paths or (not force_recursive and m<=cutoff(len(paths),q)))
        for t in ([0] if direct else range(len(paths)+1)):
            f=Formula()
            f.lines,f.names=base.lines.copy(),base.names.copy()
            recover=(explicit_bins(f,m,used,ds) if direct else recursive_bins(f,m,used,ds,t,[len(path)-2 for path in paths]))
            sol=f.solve()
            if sol is None:
                continue
            return recover_graph_model(adj,m,paths,homes,balls,ds,recover,sol)
    return None


def brute(adj,m):
    n=len(adj)
    cover=[{sum(1<<i for i,d in enumerate(distances(adj,v)) if d<=r)
            for v in range(n)} for r in range(m)]
    masks={0}
    for balls in cover:
        masks={s|b for s in masks for b in balls}
    return (1<<n)-1 in masks


def check():
    cases=0
    for n in range(1,5):
        edges=list(combinations(range(n),2))
        for bits in range(1<<len(edges)):
            adj=graph(n,[e for i,e in enumerate(edges) if bits>>i&1])
            if -1 in distances(adj,0): continue
            for m in range(1,min(n,3)+1):
                assert (witness(adj,m) is not None)==brute(adj,m)
                cases+=1
    for data in ([(0,0,7)],[(0,1,1),(0,1,3),(0,1,4)],[(0,0,3),(0,1,2),(1,1,4)]):
        adj=subdivided(data)
        for m in range(1,5):
            for forced in (False,True):
                assert (witness(adj,m,forced) is not None)==brute(adj,m)
                cases+=1
    print('End-to-end connected graph decisions / BFS comparisons:',cases)


if __name__=='__main__':
    check()
