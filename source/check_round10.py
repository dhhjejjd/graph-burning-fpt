from math import isqrt
from random import Random
from odd_reservoir import cutoff, wide_threshold, threshold, partition_certificate, weight
from certificate import verify
from budget import schedule,wide_ready
from reference_solver import Formula,op,threshold_expr,recursive_bins,geometry_certified,explicit_bins,recover_graph_model
from check_geometry import corridors,subdivided
from check_large_graph import check


def need(ok):
    if not ok:
        raise RuntimeError("round 10 check failed")


def main():
    rng=Random(101)
    trials=0
    for p in (2,3,6,9):
        for q in (0,1,4,25):
            K=cutoff(p,q)
            T=wide_threshold(p,q)
            m=2*K
            for mode in (0,1,2):
                H=[list(range(q)),list(range(m-q,m)),rng.sample(range(m),q)][mode]
                W=m*m-sum(map(weight,H))
                D=[T]*p
                D[-1]+=rng.randrange(W-sum(D)+1)
                wit=partition_certificate(m,H,D,wide=True)
                verify(wit)
                need(T < threshold(p,q))
                trials+=1
    print(f"{trials} wide partitions checked at m=2K, including low/high holes and last-bin slack.")
    for p in (1,2,5,25,100):
        q=3
        for m in (p+q,1000*(p+q),20000*(p+q)):
            Q,caps,sigma=schedule(m,p,q,p-1,wide=True)
            for i,b in enumerate(Q):
                need(sum(sigma[:i])<=129600*(p+q+1)*i)
                need(b<=361*(p+q+1))
            if not wide_ready(m,p,q,None):
                need(m<11696*(p+q+1))
    for s in (1,2,7):
        for q in (0,1,9):
            for off in (0,1):
                f=Formula()
                x=f.var(q,q)
                T=threshold_expr(f,s,x,q+12,wide=True)
                f.require(op('=',T,wide_threshold(s,q)+off))
                need((f.solve() is not None)==(off==0))

    # Deliberately overdeclare d: certified geometry is one-sided, and
    # the graph recovery must use declared d for coding, real residual for placement.
    adj=subdivided([(0,0,9)])
    marks,paths=corridors(adj)
    f=Formula()
    homes,balls,D=geometry_certified(f,adj,4,1,sorted(marks),paths)
    r,h,x=balls[0]
    for v,w in ((r,3),(h,0),(x,0),(D[0],4)):
        f.require(op('=',v,w))
    recover=explicit_bins(f,4,[r],D)
    sol=f.solve()
    need(sol is not None)
    seq=recover_graph_model(adj,4,paths,homes,balls,D,recover,sol,certified=True)
    check(adj,seq,4)
    print("Loose geometry demand recovered correctly; 18 true-count wide-threshold queries passed.")


if __name__=="__main__":
    main()
