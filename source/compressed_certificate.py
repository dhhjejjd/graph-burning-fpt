"""Independent allocation verifier; loops over certificate entries, not m."""


def check(ok,what):
    if not ok:
        raise ValueError(what)


def verify(c):
    m,H,D,runs,atoms=(c[k] for k in ("m","holes","demands","runs","atoms"))
    check(type(m) is int and m>=0 and len(D)>0 and len(atoms)==len(D),"header")
    check(all(type(x) is int and 0<=x<m for x in H) and len(set(H))==len(H),"holes")
    check(all(type(x) is int and x>=0 for x in D),"demand")
    H=set(H)
    p,q=len(D),len(H)
    W=m*m-sum(2*r+1 for r in H)
    check(sum(D)<=W,"capacity")
    target=D[:-1]+[W-sum(D[:-1])]
    cut=0
    weighted=[0]*p
    if p>1:
        K=max(16*(p+q+1),8*(q+11*(p-1)+1))
        cut=K+4*(p+q+1)
        counts=c["base_counts"]
        complete=sum(a not in H and K-1-a not in H for a in range(K//2))
        check(len(counts)==p and sum(counts)==complete and
              all(type(b) is int and 11<=b<=d//(2*K) for b,d in zip(counts,target)),
              "bad whole-pair baseline")
        check(m>=K,"low block unavailable")
        if c.get("wide",False):
            check(m>=2*K and min(D)>=22*K,"bad wide case")
        else:
            check(min(D)>=2*K*((K//2+p-1)//p),"bad original threshold")
        slack=[d-2*K*b for d,b in zip(target,counts)]
    else:
        slack=target[:]

    # Do not use the generator's complement or square-root batch logic.
    excluded=sorted((r for r in H if r>=cut),reverse=True)
    j=0
    hi=m-1
    for a,b,i in runs:
        while j<len(excluded) and hi==excluded[j]:
            hi-=1
            j+=1
        check(all(type(x) is int for x in (a,b,i)) and 0<=i<p and cut<=a<=b==hi<m,
              "malformed batch")
        check(j==len(excluded) or excluded[j]<a,"batch includes a hole")
        cost=(b+1)*(b+1)-a*a
        check(slack[i]>=cost and all(s<2*a+1 for s in slack[:i]),"not first fit")
        slack[i]-=cost
        weighted[i]+=cost
        hi=a-1
    while j<len(excluded) and hi==excluded[j]:
        hi-=1
        j+=1
    check(hi<cut and j==len(excluded),"missing large ranks")

    seen={}
    for i,g in enumerate(atoms):
        for a in g:
            check(type(a) is int and 0<=a<min(m,cut) and a not in H and a not in seen,
                  "invalid atom")
            seen[a]=i
            weighted[i]+=2*a+1
    check(len(seen)==min(m,cut)-sum(r<cut for r in H),"missing low ranks")
    check(weighted==target,"wrong exact bin weights")
    if p>1:
        small=[r for r in range(min(m,cut)) if r not in H and
               (r>=K or K-1-r in H)]
        err=[0]
        pref=req=k=0
        for i,capa in enumerate(slack):
            req+=capa
            while k<len(small) and pref+2*small[k]+1<=req:
                check(seen[small[k]]==i,"bad cumulative ordinary cut")
                pref+=2*small[k]+1
                k+=1
            err.append(pref-req)
        check(k==len(small) and err==c["errors"],"bad prefix accounting")
    return weighted


if __name__=="__main__":
    import json
    from sys import argv
    with open(argv[1],encoding="utf-8") as stream:
        verify(json.load(stream))
    print("Compressed allocation certified")
