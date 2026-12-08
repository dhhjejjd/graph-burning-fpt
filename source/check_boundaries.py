"""Check the least feasible m for a hole pattern and exercise the large ILP branch."""
from math import isqrt
from odd_reservoir import threshold, partition, weight
from reference_solver import Formula, recursive_bins


def missing(m,q,mode):
    if mode=='low':
        return set(range(q))
    if mode=='high':
        return set(range(m-q,m))
    return {j*m//(q+1) for j in range(1,q+1)}


def available(m,holes):
    return m*m-sum(map(weight,holes))


def check_bins(m,holes,targets,bins):
    flat=[r for bucket in bins for r in bucket]
    assert len(flat)==len(set(flat))==m-len(holes)
    assert all(0<=r<m and r not in holes for r in flat)
    assert [sum(map(weight,b)) for b in bins]==targets


def main():
    cases=0
    for p in (1,2,3,4):
        for q in (0,1,7):
            T=threshold(p,q)
            for mode in ('low','high','spread'):
                m=max(q+1,isqrt(p*T))
                while available(m,missing(m,q,mode))<p*T:
                    m+=1
                holes=missing(m,q,mode)
                assert m <= q+1 or available(m-1,missing(m-1,q,mode))<p*T
                targets=[T]*p
                targets[-1]+=available(m,holes)-p*T
                check_bins(m,holes,targets,partition(m,holes,targets))
                cases+=1
    # Symbolic unknown radius pinned by a linear constraint. The first query
    # forces exact exhaustion; the second is short of total capacity by one.
    p,q=2,1
    T=threshold(p,q)
    m=isqrt(2*T)+4
    holes={m-1}
    total=available(m,holes)
    for extra in (0,1):
        needs=[T,total-T+extra]
        f=Formula()
        radius=f.var(m-1,m-1)
        recover=recursive_bins(f,m,[radius],needs,0)
        sol=f.solve()
        if extra:
            assert sol is None
        else:
            assert sol is not None
            check_bins(m,holes,needs,recover(sol,needs))
    print('Minimal-capacity round budgets checked:',cases)
    print('All-large symbolic branch: exact SAT with witness; one-short UNSAT')


if __name__=='__main__':
    main()
