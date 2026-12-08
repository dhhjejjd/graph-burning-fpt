"""Independent Round 7 checker. Uses no asserts, even under Python -O."""
import json


def require(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def integer(x):
    return type(x) is int


def weight(r):
    return 2*r+1


def verify(cert):
    m = cert["m"]
    holes, targets, groups = (cert[key] for key in ("holes","demands","groups"))
    p = len(targets)
    require(integer(m) and m >= 0 and p and len(groups)==p,"header")
    require(all(integer(d) and d>=0 for d in targets),"demand")
    require(all(integer(r) and 0<=r<m for r in holes),"hole")
    H=set(holes)
    require(len(H)==len(holes),"duplicate hole")
    q=len(H)
    expected=targets[:]
    W=m*m-sum(map(weight,H))
    require(sum(targets)<=W,"total demand")
    expected[-1]+=W-sum(targets)
    owner={}
    for i, group in enumerate(groups):
        for r in group:
            require(integer(r) and 0<=r<m and r not in H,"invalid allocation")
            require(r not in owner,"duplicate item")
            owner[r]=i
        require(sum(map(weight,group))==expected[i],"wrong group weight")
    require(len(owner)==m-q,"omitted available item")
    err, pools=cert["errors"], cert["pools"]
    require(len(err)==p+1 and all(integer(e) for e in err) and err[0]==err[-1]==0,"cut errors")
    require(len(pools)==p-1,"pool count")
    if p==1:
        return
    b=4
    while 2**b<8*(p+q+1) or 2**(b-2)<=2*(q+(p-1)*(4*b+1))+2:
        b+=1
    K=2**b
    require(min(targets)>=(4*b+9)*K and p*min(targets)>=(3*K//4)**2,"threshold")
    used=set(H)
    base=[0]*p
    for i, (pairs,z) in enumerate(pools):
        require(len(pairs)==2*b,"binary layers")
        A=0
        reserve_weight=0
        left_weight=0
        for j,(u,v) in enumerate(pairs):
            delta=2**(j % b)
            require(integer(u) and integer(v) and 0<=u<K//4 and v==u+delta and v<m,
                    "bad pair")
            require(u not in used and v not in used,"reserved twice")
            require(u in owner and v in owner and {owner[u],owner[v]}=={i,i+1},
                    "pair was not split across adjacent groups")
            used.update((u,v))
            A+=weight(u)
            reserve_weight+=weight(u)+weight(v)
            left_weight+=weight(u if owner[u]==i else v)
        require(integer(z) and 0<=z<min(K//4,m) and z not in used,"bad parity item")
        require(z in owner and owner[z] in (i,i+1),"bad parity-item ownership")
        used.add(z)
        reserve_weight+=weight(z)
        if owner[z]==i:
            left_weight+=weight(z)
        require(left_weight==A+K-err[i+1],"incorrect cut flow")
        base[i]+=A+K
        base[i+1]+=reserve_weight-A-K

    slack=[d-v for d,v in zip(expected,base)]
    require(min(slack)>=0,"negative initial capacity")
    for r in range(m-1,K-1,-1):
        if r not in H:
            i=owner[r]
            require(r not in used and slack[i]>=weight(r)
                    and all(s<weight(r) for s in slack[:i]),"not first fit")
            slack[i]-=weight(r)

    low=[r for r in range(min(m,K)) if r not in used]
    require(sum(map(weight,low))==sum(slack),"small items do not exhaust capacities")
    k=prefix=target=0
    for i,s in enumerate(slack):
        target+=s
        while k<len(low) and prefix+weight(low[k])<=target:
            require(owner[low[k]]==i,"not the cumulative prefix segment")
            prefix+=weight(low[k])
            k+=1
        require(prefix-target==err[i+1],"signed cumulative discrepancy")
    require(k==len(low),"prefix did not reach the end")


if __name__ == "__main__":
    from sys import argv
    with open(argv[1],encoding="utf-8") as stream:
        verify(json.load(stream))
    print("Round 7 certificate accepted")
