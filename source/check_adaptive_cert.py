#!/usr/bin/env python3
"""Independent checking for the raw upper and small/volume lower examples."""
from check_compact_optimal import check_history, require, load
from check_pair_certificate import check as check_pair
from check_volume_certificate import profile, weights_of

def check_dense(raw, cert):
    k=cert["rounds"]
    check_history(raw,cert["names"],k)
    lower=cert["lower"]
    if k==0:
        return
    b=k-1
    if lower=="tiny":
        n=len(raw["vertices"]);adj={v:{v} for v in raw["vertices"]}
        for u,v in raw["edges"]:
            adj[u].add(v);adj[v].add(u)
        if b==0:
            blocked=n>0
        elif b==1:
            blocked=n>1
        elif b==2:
            blocked=max((len(a) for a in adj.values()),default=0)+1<n
        else:
            blocked=False
        require(blocked,"tiny obstruction refused by independent maximum-degree check")
    elif lower=="pair":
        check_pair(raw,dict(kind="optimal-pair-names",targets=None,names=cert["names"],rounds=k))
    elif lower=="four":
        require(b==4,"four-round witness used outside its exact budget")
        vertices=set(raw["vertices"])
        adj={v:set() for v in vertices}
        for u,v in raw["edges"]:
            adj[u].add(v);adj[v].add(u)
        wave=[{v} for v in vertices]
        rows=[]
        for _ in range(3):
            wave=[S|{u for v in S for u in adj[v]} for S in wave]
            rows.append(wave)
        for left in rows[2]:
            for middle in rows[1]:
                for right in rows[0]:
                    require(len(vertices-left-middle-right)>1,"four-round obstruction failed")
    else:
        w=weights_of(raw,lower)
        require(sum(profile(raw,b,w))<sum(w.values()), "bad lower profile")

if __name__ == "__main__":
    import sys
    check_dense(load(sys.argv[1]),load(sys.argv[2]))
    print("Independent adaptive raw certificate replay passed")
