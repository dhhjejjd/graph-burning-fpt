"""Exact odd-item partition via adaptively chosen constant-weight mirror pairs."""
from bisect import bisect_right
from itertools import accumulate
from batches import first_fit_runs,available_runs,expand


def cutoff(p,q):
    if p<1 or q<0:
        raise ValueError("invalid group / hole count")
    return max(16*(p+q+1),8*(q+11*(p-1)+1))


def threshold(p,q):
    K=cutoff(p,q)
    if p==1:
        return 0
    return 2*K*((K//2+p-1)//p)


def wide_threshold(p,q):
    return 0 if p==1 else 22*cutoff(p,q)


def weight(r):
    return 2*r+1


def partition_certificate(m,holes,demands,wide=False,compressed=False):
    holes, demands=list(holes),list(demands)
    p=len(demands)
    H=set(holes)
    if (m<0 or p<1 or len(holes)!=len(H) or any(not 0<=r<m for r in H)
        or min(demands)<(wide_threshold if wide else threshold)(p,len(H))):
        raise ValueError("outside theorem hypotheses")
    D=demands[:]
    W=m*m-sum(map(weight,H))
    if W<sum(D):
        raise ValueError("insufficient total capacity")
    D[-1]+=W-sum(D)
    result=dict(m=m,holes=sorted(H),demands=demands,wide=wide)
    if p==1:
        if compressed:
            return result | dict(runs=[[a,b,0] for a,b in available_runs(m,0,H)],
                                 atoms=[[]],cuts=[],errors=[0,0],fillers=[[]])
        return result | dict(groups=[[r for r in range(m) if r not in H]],
                             cuts=[],errors=[0,0],fillers=[[]])
    K=cutoff(p,len(H))
    if wide and m<2*K:
        raise ValueError("wide mode requires m >= 2K")
    B=K+4*(p+len(H)+1)
    reflect=lambda r: K-1-r
    labels={r for r in range(K//2) if r not in H and reflect(r) not in H}
    reserved=labels | {reflect(r) for r in labels}
    quotient,remainder=divmod(len(labels),p)
    count=[quotient+(i<remainder) for i in range(p)]
    if wide:
        count=[11]*p
        pending=len(labels)-11*p
        for i,d in enumerate(D):
            add=min(pending,d//(2*K)-11)
            count[i]+=add
            pending-=add
        if pending:
            raise ArithmeticError("total reserve capacity not exhausted")
    base_counts=count[:]
    slack=[d-2*K*c for d,c in zip(D,count)]
    groups=[[] for _ in D]
    runs=list(first_fit_runs(m,B,H,slack))
    if not compressed:
        for lo,hi,i in runs:
            groups[i].extend(range(hi,lo-1,-1))
    small=[r for r in range(min(B,m)) if r not in H and r not in reserved]
    prefix=[0,*accumulate(map(weight,small))]
    errors=[0]
    prev=0
    for i,s in enumerate(accumulate(slack)):
        j=bisect_right(prefix,s)-1
        errors.append(prefix[j]-s)
        groups[i].extend(small[prev:j])
        prev=j

    free=set(labels)
    cuts=[]
    half=K//2
    for i,error in enumerate(errors[1:-1]):
        flow=-error
        parity=None
        if flow%2:
            parity=next(a for a in range(half) if a in free)
            free.remove(parity)
            groups[i].append(parity)
            groups[i+1].append(reflect(parity))
            count[i+1]-=1
            flow-=weight(parity)
        swaps=[]
        sign=1 if flow>=0 else -1
        delta=abs(flow)//2
        while delta:
            t=min(delta,K//4)
            a=next(a for a in range(half-t) if a in free and a+t in free)
            b=a+t
            free.remove(a)
            free.remove(b)
            L=[b,reflect(a)]
            R=[a,reflect(b)]
            if sign<0:
                L,R=R,L
            groups[i].extend(L)
            groups[i+1].extend(R)
            count[i]-=1
            count[i+1]-=1
            swaps.append([a,b,sign])
            delta-=t
        cuts.append(dict(parity=parity,swaps=swaps))
    fillers=[]
    rest=iter(sorted(free))
    for i,n in enumerate(count):
        if n<0:
            raise ArithmeticError("correction exceeds reserved pair budget")
        group=[next(rest) for _ in range(n)]
        fillers.append(group)
        for a in group:
            groups[i].extend((a,reflect(a)))
    if next(rest,None) is not None:
        raise ArithmeticError("unused mirror pair")
    result |= dict(cuts=cuts,errors=errors,fillers=fillers,base_counts=base_counts)
    if compressed:
        return result | dict(runs=runs,atoms=groups)
    return result | dict(groups=groups)


def partition(m,holes,demands,wide=False):
    return partition_certificate(m,holes,demands,wide=wide)["groups"]


if __name__=="__main__":
    import json
    from sys import argv
    with open(argv[1],encoding="utf-8") as f:
        data=json.load(f)
    with open(argv[2],"x",encoding="utf-8") as f:
        json.dump(partition_certificate(**data),f)
