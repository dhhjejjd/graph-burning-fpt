"""Round 8 independent certificate checker; valid when Python runs with -O."""
import json


def need(x, reason):
    if not x:
        raise ValueError(reason)


def weight(r):
    return 2*r+1


def verify(c):
    m, H, D, groups, cuts, e, fillers = (c[k] for k in
      ("m","holes","demands","groups","cuts","errors","fillers"))
    p=len(D)
    need(type(m) is int and m>=0 and p>=1 and p==len(groups)==len(fillers),"bad header")
    need(all(type(d) is int and d>=0 for d in D),"bad demand")
    need(all(type(r) is int and 0<=r<m for r in H) and len(set(H))==len(H),"bad holes")
    holes=set(H)
    q=len(H)
    total=m*m-sum(map(weight,H))
    need(total>=sum(D),"not enough total")
    targets=D[:-1]+[D[-1]+total-sum(D)]
    owner={}
    for i,G in enumerate(groups):
        for r in G:
            need(type(r) is int and 0<=r<m and r not in holes and r not in owner,
                 "not a partition")
            owner[r]=i
        need(sum(map(weight,G))==targets[i],"wrong target weight")
    need(len(owner)==m-q,"missing radius")
    need(len(e)==p+1 and all(type(x) is int for x in e) and e[0]==e[-1]==0,"bad errors")
    need(len(cuts)==p-1,"wrong number of cuts")
    if p==1:
        need(fillers==[[]],"unexpected filler in one-bin case")
        return
    K=max(16*(p+q+1),8*(q+11*(p-1)+1))
    cut=K+4*(p+q+1)
    half=K//2
    wide=c.get("wide",False)
    need(type(wide) is bool,"bad wide flag")
    if wide:
        need(m>=2*K and min(D)>=22*K,"below wide threshold")
    else:
        need(m>=K and min(D)>=2*K*((half+p-1)//p),"below sufficient threshold")
    def mirror(r): return K-1-r
    all_pairs={a for a in range(half) if a not in holes and mirror(a) not in holes}
    taken=set()
    def take(a):
        need(type(a) is int and a in all_pairs and a not in taken,"bad mirror label")
        taken.add(a)
    floor=len(all_pairs)//p
    extra=len(all_pairs)%p
    base=[floor+(i<extra) for i in range(p)]
    if wide:
        base=c["base_counts"]
        need(len(base)==p and sum(base)==len(all_pairs),"wrong total mirror budget")
        need(all(type(n) is int and 11<=n<=d//(2*K) for n,d in zip(base,targets)),
             "invalid per-group baseline")
    charged=[0]*p
    def owns(r,i):
        need(owner.get(r)==i,"pair endpoint assigned to wrong group")
    for i,record in enumerate(cuts):
        z,swaps=record["parity"],record["swaps"]
        need(len(swaps)<=5 and -2*cut<e[i+1]<=0,"invalid cut budget")
        flow=0
        if z is not None:
            take(z)
            owns(z,i)
            owns(mirror(z),i+1)
            charged[i+1]+=1
            flow+=weight(z)
        for a,b,s in swaps:
            take(a);take(b)
            need(0<b-a<=K//4 and s in (-1,1),"invalid swap")
            j,k=(i,i+1) if s==1 else (i+1,i)
            owns(b,j);owns(mirror(a),j)
            owns(a,k);owns(mirror(b),k)
            charged[i]+=1
            charged[i+1]+=1
            flow+=s*2*(b-a)
        need(flow==-e[i+1],"wrong prefix flow")
    for i,g in enumerate(fillers):
        for a in g:
            take(a)
            owns(a,i)
            owns(mirror(a),i)
            charged[i]+=1
    need(taken==all_pairs and charged==base,"mirror budgets not exhausted exactly")
    slack=[d-2*K*b for d,b in zip(targets,base)]
    need(min(slack)>=0,"negative initial slack")
    for r in range(m-1,cut-1,-1):
        if r not in holes:
            i=owner[r]
            w=weight(r)
            need(slack[i]>=w and all(x<w for x in slack[:i]),"not first fit")
            slack[i]-=w
    small=[r for r in range(min(cut,m))
           if r not in holes and min(r,mirror(r)) not in all_pairs]
    i0=prefix=req=0
    for i,s in enumerate(slack):
        req+=s
        while i0<len(small) and prefix+weight(small[i0])<=req:
            owns(small[i0],i)
            prefix+=weight(small[i0])
            i0+=1
        need(prefix-req==e[i+1],"wrong cumulative cut")
    need(i0==len(small),"omitted small ordinal")


if __name__=="__main__":
    from sys import argv
    with open(argv[1],encoding="utf-8") as f:
        verify(json.load(f))
    print("Round 8 certificate accepted")
