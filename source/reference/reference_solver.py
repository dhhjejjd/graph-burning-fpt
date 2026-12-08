"""Connected simple graphs. Reference QF_LIA compiler and witness recovery.
Uses libz3 via its C API; the theoretical ILP time bound concerns Lenstra.
"""
import ctypes as C
from ctypes.util import find_library
from functools import cache
from itertools import combinations
import re
from check_geometry import corridors, distances, graph, subdivided
from odd_reservoir import cutoff, partition, weight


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
    d=[f.term(extremum(0,op('-',len(p)-2,a,b),'>='))
       for p,a,b in zip(paths,left,right)]
    return homes,balls,d


def explicit_bins(f,m,used,demands):
    # Called only when m is itself bounded by a parameter-only cutoff.
    owners=[f.var(0,len(demands)) for _ in range(m)]
    for r in used:
        f.require(op('=',select(r,owners),0))
    for i,d in enumerate(demands,1):
        f.require(op('>=',total([op('ite',op('=',o,i),weight(r),0)
                                for r,o in enumerate(owners)]),d))
    return lambda sol,ds: [[r for r,o in enumerate(owners) if sol[o]==i+1]
                           for i in range(len(ds))]


def recursive_bins(f,m,used,demands,t):
    # t small bins; Q is a deterministic upper bound on the current hole count.
    p=len(demands)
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
        threshold=4*cutoff(p,Q)**2
        f.require(op('<',ds[i],threshold))
        group=[]
        local_weights=[]
        for _ in range(min(m,threshold-1)):
            r=f.var(-1,m-1)
            occupied.append(f.term(op('ite',op('=',r,-1),-len(occupied)-1,r)))
            local_weights.append(f.term(op('ite',op('=',r,-1),0,op('+',1,op('*',2,r)))))
            group.append(r)
        f.require(op('>=',total(local_weights),ds[i]))
        slots.append(group)
        all_weights.extend(local_weights)
        Q+=threshold
    f.distinct(occupied)
    if t<p:
        threshold=4*cutoff(p,Q)**2
        f.require(op('>=',ds[t],threshold))
        f.require(op('<=',total(ds[t:]),op('-',m*m,total(all_weights))))

    def recover(sol,needs):
        ids=[sol[i] for i in order]
        out=[[] for _ in ids]
        holes={sol[r] for r in used}
        for i,group in zip(ids,slots):
            out[i]=[sol[r] for r in group if sol[r]>=0]
            holes.update(out[i])
        if t<p:
            targets=[needs[i] for i in ids[t:]]
            targets[-1]+=m*m-sum(map(weight,holes))-sum(targets)
            for i,items in zip(ids[t:],partition(m,holes,targets)):
                out[i]=items
        return out
    return recover


def legalize(adj,m,centers):
    burned=set()
    seq=[]
    for r in reversed(range(m)):
        if len(burned)==len(adj):
            break
        spread=burned.union(v for u in burned for v in adj[u])
        if len(spread)==len(adj):
            # Choose a source still unburned at the start of the round.
            c=next(v for v in range(len(adj)) if v not in burned)
        else:
            c=centers.get(r,0)
            if c in spread:
                c=next(v for v in range(len(adj)) if v not in spread)
        seq.append(c)
        burned=spread|{c}
    assert len(burned)==len(adj)
    distance_rows=[distances(adj,c) for c in seq]
    assert all(distance_rows[i][seq[j]]>=j-i
               for j in range(len(seq)) for i in range(j))
    assert all(any(row[v]<=len(seq)-1-i for i,row in enumerate(distance_rows))
               for v in range(len(adj)))
    return seq


def witness(adj,m,force_recursive=False):
    if not adj or m<0:
        raise ValueError('expected nonempty graph and nonnegative round budget')
    if -1 in distances(adj,0):
        raise ValueError('connected graphs required')
    if m==0:
        return None
    m=min(len(adj),m)
    marks,paths=corridors(adj)
    marks=sorted(marks)
    for q in range(1,min(m,len(marks))+1):
        base=Formula()
        homes,balls,ds=geometry(base,adj,m,q,marks,paths)
        used=[r for r,h,x in balls]
        direct=(not paths or (not force_recursive and m<=4*cutoff(len(paths),q)**2))
        for t in ([0] if direct else range(len(paths)+1)):
            f=Formula()
            f.lines,f.names=base.lines.copy(),base.names.copy()
            recover=(explicit_bins(f,m,used,ds) if direct else recursive_bins(f,m,used,ds,t))
            sol=f.solve()
            if sol is None:
                continue
            centers={sol[r]:homes[sol[h]][sol[x]] for r,h,x in balls}
            burned=set()
            for r,c in centers.items():
                burned.update(v for v,dist in enumerate(distances(adj,c)) if dist<=r)
            intervals=[[v for v in p[1:-1] if v not in burned] for p in paths]
            groups=recover(sol,list(map(len,intervals)))
            for interval,group in zip(intervals,groups):
                pos=0
                for r in group:
                    take=min(weight(r),len(interval)-pos)
                    if take:
                        centers[r]=interval[pos+take//2]
                        pos+=take
                assert pos==len(interval)
            assert all(any(distances(adj,c)[v]<=r for r,c in centers.items())
                       for v in range(len(adj)))
            return legalize(adj,m,centers)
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
