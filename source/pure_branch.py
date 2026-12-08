"""An explicitly selected graph-burning branch: only affine integer constraints.

Works directly on a binary-length corridor multigraph. No expansion is needed
to check a positive branch certificate.
"""
from dataclasses import dataclass
from reference_solver import Formula,op,total
from fixed_geometry import regime
from odd_reservoir import cutoff,weight


@dataclass(frozen=True)
class Branch:
    homes: tuple
    marks: tuple
    contacts: tuple
    sides: tuple
    groups: tuple
    gaps: tuple
    order: tuple


class CorridorGraph:
    def __init__(self,h,edge_list):
        if h<1:
            raise ValueError("need at least one marker")
        self.h=h
        self.edges=tuple(tuple(e) for e in edge_list)
        self.paths=tuple((a,b,L) for a,b,L in self.edges if L>1)
        d=[[None]*h for _ in range(h)]
        for j in range(h):
            d[j][j]=0
        direct=set()
        for a,b,L in self.edges:
            if not (0<=a<h and 0<=b<h and L>=1) or (a==b and L<3):
                raise ValueError("not a simple-graph corridor expansion")
            if L==1:
                k=(min(a,b),max(a,b))
                if k in direct:
                    raise ValueError("duplicate direct edge")
                direct.add(k)
            if d[a][b] is None or L<d[a][b]:
                d[a][b]=d[b][a]=L
        for k in range(h):
            for i in range(h):
                if d[i][k] is None:
                    continue
                for j in range(h):
                    if d[k][j] is None:
                        continue
                    v=d[i][k]+d[k][j]
                    if d[i][j] is None or v<d[i][j]:
                        d[i][j]=v
        if any(x is None for row in d for x in row):
            raise ValueError("disconnected graph")
        self.dist=d
        self.n=h+sum(L-1 for a,b,L in self.edges)


def compile_branch(graph,m,B):
    h,p=graph.h,len(graph.paths)
    m=min(m,graph.n)
    q=len(B.homes)
    if not (1<=q<=min(m,h) and len(B.marks)==h and len(B.contacts)==q and
            len(B.sides)==len(B.groups)==p and len(B.gaps)==q and
            sorted(B.order)==list(range(q))):
        raise ValueError("invalid branch shape")
    wide,T,_,C=regime(m,p,q) if p else (False,0,0,0)
    if any(G is None for G in B.groups) and not wide:
        raise ValueError("cannot aggregate a tail outside the wide regime")
    fixed=[r for G in B.groups if G is not None for r in G]
    if len(set(fixed))!=len(fixed) or any(not 0<=r<min(m,C) for r in fixed):
        raise ValueError("ordinary radii must be distinct and inside the block")
    fixed.sort()
    f=Formula()
    rr,xx=[],[]
    for hm,gap in zip(B.homes,B.gaps):
        if not 0<=hm<h+p or not 0<=gap<=len(fixed):
            raise ValueError("invalid center type or gap")
        lo=0 if gap==0 else fixed[gap-1]+1
        hi=m-1 if gap==len(fixed) else fixed[gap]-1
        rr.append(f.var(lo,hi))
        xx.append(f.var(0,0) if hm<h else f.var(1,graph.paths[hm-h][2]-1))
    for a,b in zip(B.order,B.order[1:]):
        f.require(op('<',rr[a],rr[b]))

    def route(j,v,end):
        if not 0<=j<q or not 0<=v<h:
            raise ValueError("invalid route witness")
        house=B.homes[j]
        if house<h:
            if end!=0:
                raise ValueError("marker must use route 0")
            return graph.dist[house][v]
        a,b,L=graph.paths[house-h]
        if end==0:
            return op('+',xx[j],graph.dist[a][v])
        if end==1:
            return op('-',L+graph.dist[b][v],xx[j])
        raise ValueError("route is not a corridor endpoint")

    for v,(j,e) in enumerate(B.marks):
        d=route(j,v,e)
        f.require(op('<=',d,rr[j]))
    for j,(v,e) in enumerate(B.contacts):
        f.require(op('<=',route(j,v,e),rr[j]))

    decl=[]
    for i,(a,b,L) in enumerate(graph.paths):
        U=L-1
        side_vars=[]
        if len(B.sides[i])!=2:
            raise ValueError("two sides required")
        for side,v in enumerate((a,b)):
            S=B.sides[i][side]
            if S is None:
                side_vars.append(0)
                continue
            j,e=S
            z=f.var(0,U)
            if e==2:
                if not 0<=j<q or B.homes[j]!=h+i:
                    raise ValueError("direct witness must be in target corridor")
                x=xx[j] if side==0 else op('-',L,xx[j])
                f.require(op('<=',x,rr[j]))
                f.require(op('<=',z,op('+',x,rr[j])))
            else:
                d=route(j,v,e)
                f.require(op('<=',op('+',z,d),rr[j]))
            side_vars.append(z)
        d=f.var(0,U)
        f.require(op('>=',op('+',d,*side_vars),U))
        decl.append(d)

    tail=[]
    for d,G in zip(decl,B.groups):
        if G is None:
            f.require(op('>=',d,T))
            tail.append(d)
        else:
            f.require(op('<=',d,sum(map(weight,G))))
            if wide:
                f.require(op('<',d,T))
    if tail:
        if q+len(fixed)>400*(p+q+1):
            raise ValueError("too many used ranks for the wide theorem")
        f.require(op('<=',total(tail),
                     op('-',m*m-sum(map(weight,fixed)),
                        total([op('+',1,op('*',2,r)) for r in rr]))))
    return f,rr,xx,decl


def verify_positive(graph,m,B,radii,positions,declared):
    """Arithmetic replay on the compressed graph; no SMT solver or expansion."""
    h,p=graph.h,len(graph.paths)
    m=min(m,graph.n)
    q=len(B.homes)
    compile_branch(graph,m,B)  # checks shape and constant bounds, does not solve
    if not (len(radii)==len(positions)==q and len(declared)==p and
            all(type(v) is int for v in [*radii,*positions,*declared])):
        return False
    fixed=sorted(r for G in B.groups if G is not None for r in G)
    if sorted(B.order,key=lambda j:radii[j])!=list(B.order):
        return False
    if len(set(radii))!=q:
        return False
    for r,x,hm,gap in zip(radii,positions,B.homes,B.gaps):
        lo=0 if gap==0 else fixed[gap-1]+1
        hi=m-1 if gap==len(fixed) else fixed[gap]-1
        if not lo<=r<=hi:
            return False
        if (hm<h and x!=0) or (hm>=h and not 1<=x<graph.paths[hm-h][2]):
            return False

    def route(j,v,e):
        hm=B.homes[j]
        if hm<h:
            return graph.dist[hm][v]
        a,b,L=graph.paths[hm-h]
        x=positions[j]
        return x+graph.dist[a][v] if e==0 else L-x+graph.dist[b][v]

    if not all(route(j,v,e)<=radii[j] for v,(j,e) in enumerate(B.marks)):
        return False
    if not all(route(j,v,e)<=radii[j] for j,(v,e) in enumerate(B.contacts)):
        return False
    wide,T,_,_=regime(m,p,q) if p else (False,0,0,0)
    tail=0
    for i,((a,b,L),d,G,side) in enumerate(zip(graph.paths,declared,B.groups,B.sides)):
        U=L-1
        covered=0
        for k,(v,entry) in enumerate(zip((a,b),side)):
            if entry is None:
                continue
            j,e=entry
            if e==2:
                pos=positions[j] if k==0 else L-positions[j]
                if pos>radii[j]:
                    return False
                reach=pos+radii[j]
            else:
                reach=radii[j]-route(j,v,e)
                if reach<0:
                    return False
            covered+=min(U,reach)
        if not (0<=d<=U and d+covered>=U):
            return False
        if G is None:
            if d<T:
                return False
            tail+=d
        elif d>sum(map(weight,G)) or (wide and d>=T):
            return False
    return tail<=m*m-sum(map(weight,[*fixed,*radii]))


def enumerate_branches(graph,m):
    """Lazy complete finite enumeration. Intended only for tiny parameters."""
    from itertools import product,permutations
    h,p=graph.h,len(graph.paths)
    m=min(m,graph.n)
    for q in range(1,min(m,h)+1):
        wide,_,_,limit=regime(m,p,q) if p else (False,0,0,0)
        domain=min(m,limit)
        families=(range(1<<p) if wide else [(1<<p)-1])
        for mask in families:
            small=[j for j in range(p) if mask>>j&1]
            valid_owners=(-1,*small)
            for owners in product(valid_owners,repeat=domain if small else 0):
                G=tuple(tuple(r for r,j in enumerate(owners) if j==i)
                        if i in small else None for i in range(p))
                used=sum(len(x) for x in G if x is not None)
                if p!=len(small) and q+used>400*(p+q+1):
                    continue
                for gaps in product(range(used+1),repeat=q):
                    for order in permutations(range(q)):
                        if any(gaps[a]>gaps[b] for a,b in zip(order,order[1:])):
                            continue
                        for homes in product(range(h+p),repeat=q):
                            opts=tuple((j,e) for j in range(q)
                                       for e in range(1 if homes[j]<h else 2))
                            for marks in product(opts,repeat=h):
                                contacts=tuple(tuple((v,e) for v in range(h)
                                                     for e in range(1 if hm<h else 2))
                                               for hm in homes)
                                for chosen in product(*contacts):
                                    sideopts=tuple((None,*opts,*((j,2) for j in range(q)
                                                                 if homes[j]==h+i))
                                                    for i in range(p))
                                    for pairs in product(*(v for v in sideopts for _ in range(2))):
                                        sides=tuple(zip(pairs[::2],pairs[1::2]))
                                        yield Branch(homes,marks,chosen,sides,G,gaps,order)


def decide_by_branches(graph,m):
    for B in enumerate_branches(graph,m):
        f,r,x,d=compile_branch(graph,m,B)
        sol=f.solve()
        if sol is not None:
            model=tuple(tuple(sol[v] for v in variables) for variables in (r,x,d))
            if not verify_positive(graph,m,B,*model):
                raise ValueError("invalid certificate from pure affine branch")
            return B,model
    return None
