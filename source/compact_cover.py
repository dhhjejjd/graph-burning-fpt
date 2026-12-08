"""Construct and verify an indexed ball-cover on a binary-length graph."""
from bisect import bisect_right
from dataclasses import asdict
from batches import ceil_sqrt
from odd_reservoir import partition_certificate
from compressed_certificate import verify as verify_allocation
from pure_branch import Branch,CorridorGraph,verify_positive

def _positive(graph,m,shape,r,x,d):
    if not verify_positive(graph,m,shape,r,x,d):
        raise ValueError("invalid positive branch")


def intervals(graph,B,r,x):
    """Certified intervals; may include some points actually already covered."""
    h=graph.h

    def endpoint_route(j,v,mode):
        home=B.homes[j]
        if home<h:
            return graph.dist[home][v]
        a,b,L=graph.paths[home-h]
        return x[j]+graph.dist[a][v] if mode==0 else L-x[j]+graph.dist[b][v]

    out=[]
    for (a,b,L),sides in zip(graph.paths,B.sides):
        caps=[]
        for k,(v,entry) in enumerate(zip((a,b),sides)):
            if entry is None:
                caps.append(0)
            else:
                j,mode=entry
                w=(r[j]+(x[j] if k==0 else L-x[j]) if mode==2
                   else r[j]-endpoint_route(j,v,mode))
                caps.append(min(L-1,w))
        lo=1+caps[0]
        out.append((lo,max(0,L-caps[1]-lo)))
    return out


def exact_intervals(graph,B,r,x):
    """All special-ball prefixes/suffixes, using the compact weighted metric."""
    def dist(j,v):
        home=B.homes[j]
        if home<graph.h:
            return graph.dist[home][v]
        a,b,L=graph.paths[home-graph.h]
        return min(x[j]+graph.dist[a][v],L-x[j]+graph.dist[b][v])
    answer=[]
    for i,(a,b,L) in enumerate(graph.paths):
        caps=[0,0]
        for j,h in enumerate(B.homes):
            caps[0]=max(caps[0],r[j]-dist(j,a))
            caps[1]=max(caps[1],r[j]-dist(j,b))
            if h==graph.h+i:
                for k,t in enumerate((x[j],L-x[j])):
                    if t<=r[j]:
                        caps[k]=max(caps[k],t+r[j])
        left,right=(min(L-1,w) for w in caps)
        answer.append((left+1,max(0,L-1-left-right)))
    return answer


def assigned(shape,tail):
    I=[j for j,g in enumerate(shape.groups) if g is None]
    allowed=[[(r,r) for r in (g or [])] for g in shape.groups]
    if tail:
        for a,b,j in tail["runs"]:
            allowed[I[j]].append((a,b))
        for j,g in zip(I,tail["atoms"]):
            allowed[j].extend((r,r) for r in g)
    return [sorted(g,reverse=True) for g in allowed]


def construct(graph,m,B,radii,positions,declared):
    m=min(m,graph.n)
    _positive(graph,m,B,radii,positions,declared)
    used=sorted({*radii,*(r for g in B.groups if g is not None for r in g)})
    tail_demands=[d for d,g in zip(declared,B.groups) if g is None]
    tail=(partition_certificate(m,used,tail_demands,wide=True,compressed=True)
          if tail_demands else None)
    blocks=[]
    for i,((pos,need),group) in enumerate(zip(exact_intervals(graph,B,radii,positions),
                                            assigned(B,tail))):
        for a,b in group:
            if need==0:
                break
            w=(b+1)**2-a*a
            if w<=need:
                blocks.append([a,b,i,pos,None])
                pos+=w
                need-=w
            else:
                z=ceil_sqrt((b+1)**2-need)
                if z<=b:
                    blocks.append([z,b,i,pos,None])
                done=(b+1)**2-z*z
                if done<need:
                    blocks.append([z-1,z-1,i,pos+done,need-done])
                need=0
        if need:
            raise ArithmeticError("assignment leaves a gap")
    return dict(h=graph.h,edges=graph.edges,m=m,branch=asdict(B),radii=list(radii),
                positions=list(positions),demands=list(declared),tail=tail,blocks=blocks,gap_mode="exact")


def verify(C):
    """Verifier uses interval arithmetic rather than instantiating the balls."""
    graph=CorridorGraph(C["h"],C["edges"])
    m=C["m"]
    B=Branch(**C["branch"])
    r,x,d=C["radii"],C["positions"],C["demands"]
    _positive(graph,m,B,r,x,d)
    tail=C["tail"]
    needs=[z for z,g in zip(d,B.groups) if g is None]
    used={*r,*(k for g in B.groups if g is not None for k in g)}
    if bool(tail)!=bool(needs):
        raise ValueError("wrong tail presence")
    if tail:
        if tail["m"]!=m or set(tail["holes"])!=used or tail["demands"]!=needs:
            raise ValueError("tail instance mismatch")
        verify_allocation(tail)
    assigned_groups=assigned(B,tail)
    mode=C.get("gap_mode","certified")
    if mode not in ("exact","certified"):
        raise ValueError("invalid gap mode")
    spans=(exact_intervals if mode=="exact" else intervals)(graph,B,r,x)
    pos=[a for a,w in spans]
    stop=[a+w for a,w in spans]
    consumed=[]
    for a,b,j,start,short in C["blocks"]:
        if (not all(type(v) is int for v in (a,b,j,start)) or
            not (0<=j<len(pos) and a<=b and start==pos[j]) or
            not any(u<=a<=b<=v for u,v in assigned_groups[j])):
            raise ValueError("invalid or discontinuous full/short block")
        if short is None:
            length=(b+1)**2-a*a
        elif type(short) is int and a==b and 0<short<=2*a+1:
            length=short
        else:
            raise ValueError("invalid shortened block")
        pos[j]+=length
        if pos[j]>stop[j]:
            raise ValueError("block goes beyond its certified corridor gap")
        consumed.append((a,b))
    consumed.sort()
    if any(b>=u for (a,b),(u,v) in zip(consumed,consumed[1:])):
        raise ValueError("duplicated radius in placements")
    if pos!=stop:
        raise ValueError("uncovered corridor gap")
    return True


class Index:
    def __init__(self,C):
        self.blocks=sorted(C["blocks"],key=lambda x:x[0])
        self.low=[b[0] for b in self.blocks]
        h=C["h"]
        self.special={}
        for r,hm,x in zip(C["radii"],C["branch"]["homes"],C["positions"]):
            self.special[r]=("marker",hm) if hm<h else ("corridor",hm-h,x)

    def center(self,r):
        if r in self.special:
            return self.special[r]
        j=bisect_right(self.low,r)-1
        if j<0:
            return None
        a,b,i,start,short=self.blocks[j]
        if r>b:
            return None
        if short is not None:
            return ("corridor",i,start+short//2)
        return ("corridor",i,start+(b+1)**2-(r+1)**2+r)


def solve_cover(graph,m):
    from pure_branch import decide_by_branches
    answer=decide_by_branches(graph,m)
    if answer is None:
        return None
    B,(r,x,d)=answer
    return construct(graph,m,B,r,x,d)


def optimize_cover(graph):
    """Binary search in the integer budget, never over expanded vertices."""
    a,b=0,graph.n
    found=None
    while b-a>1:
        mid=(a+b)//2
        plan=solve_cover(graph,mid)
        if plan is None:
            a=mid
        else:
            b,found=mid,plan
    if found is None:
        found=solve_cover(graph,b)
    if found is None:
        raise ArithmeticError("n-round coverage should always be possible")
    return b,found
