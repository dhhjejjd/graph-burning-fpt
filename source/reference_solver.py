"""Connected simple graphs. Reference QF_LIA compiler and witness recovery.
Uses libz3 via its C API; the theoretical ILP time bound concerns Lenstra.
"""
import ctypes as C
from ctypes.util import find_library
from functools import cache
from itertools import combinations
from heapq import heapify, heappush, heappop
from budget import schedule, wide_ready
import re
from check_geometry import corridors, distances, graph, subdivided
from odd_reservoir import cutoff, threshold, wide_threshold, partition, weight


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


def geometry_certified(f,adj,m,q,markers,paths):
    """One-sided endpoint witnesses; no global min/max equalities needed."""
    D={v:distances(adj,v) for v in markers}
    homes=[(v,) for v in markers]+paths
    balls=[]
    for j in range(q):
        r=f.var(0,m-1)
        h=f.var(0,len(homes)-1)
        x=f.var(0,len(adj))
        f.require(op('<=',x,select(h,[0 if len(H)==1 else len(H)-2 for H in homes])))
        f.require(op('>=',x,select(h,[0 if len(H)==1 else 1 for H in homes])))
        balls.append((r,h,x))

    def margin(v,length,b,jamb=None,side=0):
        r,h,x=b
        opts=[]
        for j,H in enumerate(homes):
            here=op('=',h,j)
            if len(H)==1:
                dist=[D[v][H[0]]]
            else:
                dist=[op('+',x,D[v][H[0]]),
                      op('-',len(H)-1+D[v][H[-1]],x)]
            opts.extend(op('and',here,op('<=',op('+',length,d),r)) for d in dist)
        if jamb is not None:
            idx=len(markers)+jamb
            L=len(paths[jamb])-1
            pos=x if side==0 else op('-',L,x)
            opts.append(op('and',op('=',h,idx),op('<=',pos,r),
                           op('<=',length,op('+',pos,r))))
        return opts

    for v in markers:
        f.require(op('or',*[entry for b in balls for entry in margin(v,0,b)]))
    for b in balls:
        f.require(op('or',*[entry for v in markers for entry in margin(v,0,b)]))
    f.distinct([r for r,_,_ in balls])
    demands=[]
    for j,path in enumerate(paths):
        U=len(path)-2
        sides=[]
        for side,v in enumerate((path[0],path[-1])):
            a=f.var(0,U)
            f.require(op('or',op('=',a,0),
                         *[entry for b in balls for entry in margin(v,a,b,j,side)]))
            sides.append(a)
        d=f.var(0,U)
        f.require(op('>=',op('+',d,*sides),U))
        demands.append(d)
    return homes,balls,demands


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


def threshold_expr(f,s,q,Q,wide=False):
    """Round-8 T(s,q) with a true count term q; Q is only its known bound."""
    if s==1:
        return 0
    if type(q) is int:
        return (wide_threshold if wide else threshold)(s,q)
    K=f.term(extremum(op('*',16,op('+',s+1,q)),
                      op('*',8,op('+',11*(s-1)+1,q)), '>='))
    if wide:
        return f.term(op('*',22,K))
    G=(cutoff(s,Q)+2*s-1)//(2*s)
    g=f.var(1,G)
    f.require(op('<=',K,op('*',2*s,g)))
    f.require(op('<',op('*',2*s,op('-',g,1)),K))
    bits=[f.var(0,1) for _ in range(G.bit_length())]
    f.require(op('=',g,total([op('*',2**j,b) for j,b in enumerate(bits)])))
    return f.term(total([op('*',2**(j+1),op('ite',op('=',b,1),K,0))
                         for j,b in enumerate(bits)]))


def recursive_bins(f,m,used,demands,t,upper=None,*,actual_counts=True,wide=False):
    p=len(demands)
    q=len(used)
    Q,caps,_=schedule(m,p,q,t,upper,wide=wide)
    Tnum=wide_threshold if wide else threshold
    if upper is not None:
        for d,u in zip(demands,upper):
            f.require(op('<=',d,u))
    for d in demands:
        f.require(op('>=',d,0))
    for r in used:
        f.require(op('<=',0,r,m-1))
    f.distinct(used)
    order=[f.var(0,p-1) for _ in range(p)]
    f.distinct(order)
    ds=[f.term(select(i,demands)) for i in order]
    for a,b in zip(ds,ds[1:]):
        f.require(op('<=',a,b))

    # A shared pool, sorted by radius. Owners are demand ranks, not radii.
    # Only the suffix may be inactive, and -1 contributes zero weight.
    R=Q[-1]-q
    radii=[f.var(-1,m-1) for _ in range(R)]
    owners=[f.var(0,t) for _ in radii]
    for r,o in zip(radii,owners):
        f.require(op('=',op('=',r,-1),op('=',o,0)))
        for u in used:
            f.require(op('distinct',u,r))
    for a,b in zip(radii,radii[1:]):
        f.require(op('or',op('=',b,-1),op('and',op('>=',a,0),op('<',a,b))))

    local=[]
    used_count=[q]
    weights=[op('+',1,op('*',2,r)) for r in used]
    for i in range(t):
        tests=[op('=',o,i+1) for o in owners]
        n=f.term(total([op('ite',s,1,0) for s in tests]))
        w=f.term(total([op('ite',s,op('+',1,op('*',2,r)),0)
                        for s,r in zip(tests,radii)]))
        local.append(n)
        weights.append(w)
        used_count.append(f.term(total([q,*local])))
        f.require(op('<=',n,caps[i]))
        f.require(op('<=',used_count[-1],Q[i+1]))
        f.require(op('>=',w,ds[i]))
        T=threshold_expr(f,p-i,used_count[i] if actual_counts else Q[i],Q[i],wide=wide)
        f.require(op('<',ds[i],T))
    if t<p:
        T=threshold_expr(f,p-t,used_count[t] if actual_counts else Q[t],Q[t],wide=wide)
        f.require(op('>=',ds[t],T))
        if wide and p-t>=2:
            # m >= 2 K(p-t,true_count)
            s=p-t
            z=used_count[t] if actual_counts else Q[t]
            f.require(op('<=',op('*',32,op('+',s+1,z)),m))
            f.require(op('<=',op('*',16,op('+',11*(s-1)+1,z)),m))
        f.require(op('<=',total(ds[t:]),op('-',m*m,total(weights))))

    def recover(sol,needs):
        ids=[sol[i] for i in order]
        if sorted(ids)!=list(range(p)):
            raise ValueError("invalid permutation")
        out=[[] for _ in ids]
        excluded=[sol[r] for r in used]
        if any(not 0<=r<m for r in excluded):
            raise ValueError("invalid special radius")
        prev=-1
        inactive=False
        for r,o in zip(radii,owners):
            r,o=sol[r],sol[o]
            if o==0 and r==-1:
                inactive=True
                continue
            if not (1<=o<=t and prev<r<m and not inactive):
                raise ValueError("invalid shared slot")
            prev=r
            excluded.append(r)
            out[ids[o-1]].append(r)
        holes=set(excluded)
        if len(holes)!=len(excluded):
            raise ValueError("duplicate radius recovered")
        count=q
        for j in range(t):
            i=ids[j]
            T=Tnum(p-j,count if actual_counts else Q[j])
            if needs[i]>=T or len(out[i])>caps[j]:
                raise ValueError("invalid peeled group")
            count+=len(out[i])
            if count>Q[j+1]:
                raise ValueError("invalid prefix cardinality")
        if t<p:
            targets=[needs[i] for i in ids[t:]]
            if min(targets)<Tnum(p-t,count if actual_counts else Q[t]):
                raise ValueError("tail is below threshold")
            for i,items in zip(ids[t:],partition(m,holes,targets,wide=wide)):
                out[i]=items
        if any(sum(map(weight,g))<d for g,d in zip(out,needs)):
            raise ValueError("recovery left unmet demand")
        return out

    recover.radii=radii
    recover.owners=owners
    recover.prefix_budgets=Q
    recover.caps=caps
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


def recover_graph_model(adj,m,paths,homes,balls,ds,recover,sol,certified=False):
    centers={sol[r]:homes[sol[h]][sol[x]] for r,h,x in balls}
    burned=ball_union(adj,centers)
    intervals=[[v for v in p[1:-1] if v not in burned] for p in paths]
    needs=list(map(len,intervals))
    declared=[sol[d] for d in ds]
    if (any(a<b for a,b in zip(declared,needs)) if certified else declared!=needs):
        raise ValueError("insufficient certified residual demand")
    groups=recover(sol,declared)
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
        homes,balls,ds=geometry_certified(base,adj,m,q,marks,paths)
        used=[r for r,h,x in balls]
        upper=[len(path)-2 for path in paths]
        wide=bool(paths) and wide_ready(m,len(paths),q,upper)
        direct=(not paths or (not force_recursive and not wide))
        for t in ([0] if direct else range(len(paths))):
            f=Formula()
            f.lines,f.names=base.lines.copy(),base.names.copy()
            recover=(explicit_bins(f,m,used,ds) if direct else recursive_bins(f,m,used,ds,t,upper,wide=wide))
            sol=f.solve()
            if sol is None:
                continue
            return recover_graph_model(adj,m,paths,homes,balls,ds,recover,sol,certified=True)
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
