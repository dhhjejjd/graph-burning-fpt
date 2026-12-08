"""Single-exponential exact residual allocator for fixed geometry."""
from odd_reservoir import cutoff, partition, weight


def regime(m,p,q):
    """(wide?, shared threshold, first high index, largest permitted block end)."""
    if not (m>=0 and p>=1 and 0<=q<=m):
        raise ValueError("invalid radius domain")
    Q=400*(p+q+1)
    K=cutoff(p,Q)
    T=22*K
    B=T//2
    C=B+p+q
    return m>=C,T,B,C


def local_minimal_masks(items,demand):
    """List all subset-minimal low-block covers, with their weight."""
    if demand==0:
        yield 0,0
        return
    light=[]
    for j,r in enumerate(items):
        w=weight(r)
        if w>=demand:
            yield 1<<j,w
        else:
            light.append((1<<j,w))
    # No recursion-depth dependence on the size of the low block.
    stack=[(0,0,0,None)]
    while stack:
        i,mask,total,least=stack.pop()
        for j in range(i,len(light)):
            bit,w=light[j]
            mn=w if least is None else least
            z=total+w
            if z>=demand:
                if z-mn<demand:
                    yield mask|bit,z
            else:
                stack.append((j+1,mask|bit,z,mn))


def compatible_submasks(complement,choices):
    sub=complement
    while True:
        if sub in choices:
            yield sub,choices[sub]
        if not sub:
            break
        sub=(sub-1)&complement


def allocate(m,H,D,*,decision=False):
    """Return disjoint radius groups covering D, or None. Geometry is fixed."""
    H,D=set(H),list(D)
    p,q=len(D),len(H)
    if m<0 or not all(0<=r<m for r in H) or any(x<0 for x in D):
        raise ValueError("invalid allocation instance")
    W=m*m-sum(map(weight,H))
    if sum(D)>W:
        return False if decision else None
    if p==0:
        return True if decision else []
    if p==1:
        return True if decision else [[r for r in range(m) if r not in H]]
    wide,T,_,_=regime(m,p,q)
    small=[i for i,d in enumerate(D) if not wide or d<T]
    large=[i for i in range(p) if i not in small]
    B=min(m,max((D[i] for i in small),default=0)//2)
    C=min(m,B+p+q)
    low=[r for r in range(B) if r not in H]
    highs=[r for r in range(B,C) if r not in H][:len(small)]
    hp=[0]
    for r in highs:
        hp.append(hp[-1]+weight(r))
    lcost=sum(D[i] for i in large)
    cap=W-lcost

    # States are (low mask, number of interchangeable high tokens).
    # The low cost is determined by the mask, and the high cost by the prefix.
    states={(0,0):(0,None)}
    layers=[]
    for i in small:
        need=D[i]
        choices=dict(local_minimal_masks(low,need))
        whole=(1<<len(low))-1
        nxt={}
        for (taken,h),(w,_) in states.items():
            complement=whole^taken
            if complement.bit_count()>=len(choices).bit_length():
                candidates=choices.items()
            else:
                candidates=compatible_submasks(complement,choices)
            for mask,cost in candidates:
                if taken & mask or w+cost+hp[h]>cap:
                    continue
                nxt.setdefault((taken|mask,h),(w+cost,((taken,h),mask)))
            if need>0 and h<len(highs) and w+hp[h+1]<=cap:
                nxt.setdefault((taken,h+1),(w,((taken,h),None)))
        if not nxt:
            return False if decision else None
        layers.append(nxt)
        states=nxt
    if decision:
        return True
    state=min(states,key=lambda k: states[k][0]+hp[k[1]])
    result=[[] for _ in D]
    for i,layer in reversed(list(zip(small,layers))):
        previous,mask=layer[state][1]
        if mask is None:
            result[i]=[highs[state[1]-1]]
        else:
            result[i]=[r for j,r in enumerate(low) if (mask>>j)&1]
        state=previous
    if large:
        holes=H|{r for i in small for r in result[i]}
        for i,items in zip(large,partition(m,holes,[D[j] for j in large],wide=True)):
            result[i]=items
    return result


def feasible(m,H,D):
    return allocate(m,H,D,decision=True)
