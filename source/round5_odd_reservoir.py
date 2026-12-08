"""Construct exact partitions of a punctured odd prefix with large demands."""
from bisect import bisect_right
from itertools import accumulate
from random import Random


def cutoff(parts, holes):
    k = 16
    while (k < 8*(parts+holes+1) or
           k//4 <= 2*(holes+(parts-1)*(24*(k.bit_length()-1)+1))+2):
        k *= 2
    return k


def weight(index):
    return 2*index+1


def build_reserve(parts, holes, k):
    used = set(holes)
    groups = []
    for _ in range(parts-1):
        pairs = []
        for _ in range(12):
            gap = 1
            while gap <= k//4:
                first = next(i for i in range(k//4)
                             if i not in used and i+gap not in used)
                used.update((first, first+gap))
                pairs.append((first, first+gap))
                gap *= 2
        single = next(i for i in range(k//2) if i not in used)
        used.add(single)
        groups.append((pairs, single))
    return groups, used-set(holes)


def partition(m, holes, targets):
    holes = set(holes)
    p = len(targets)
    k = cutoff(p, len(holes))
    assert p and min(targets) >= 4*k*k and all(0 <= i < m for i in holes)
    assert sum(targets) == m*m-sum(map(weight, holes))
    groups, reserved = build_reserve(p, holes, k)
    baseline = [sum(weight(a) for a,b in pairs)+5*k for pairs,single in groups]
    baseline.append(sum(map(weight,reserved))-sum(baseline))
    slack = [d-b for d,b in zip(targets,baseline)]
    bins = [[] for _ in targets]
    for r in range(m-1, k-1, -1):
        if r not in holes:
            i = next(i for i,space in enumerate(slack) if space >= weight(r))
            bins[i].append(r)
            slack[i] -= weight(r)
    low = [r for r in range(k) if r not in holes and r not in reserved]
    prefix = [0, *accumulate(map(weight,low))]
    assert prefix[-1] == sum(slack)
    cuts = [0] + [bisect_right(prefix,s)-1 for s in accumulate(slack)]
    for i in range(p):
        bins[i].extend(low[cuts[i]:cuts[i+1]])
    for i,(pairs,single) in enumerate(groups):
        needed = targets[i]-sum(map(weight,bins[i]))-sum(weight(a) for a,b in pairs)
        assert 3*k <= needed <= 7*k
        if needed % 2:
            bins[i].append(single)
            needed -= weight(single)
        else:
            bins[-1].append(single)
        # Divide the even correction between 12 complete binary sets.
        block = k.bit_length()-2
        for j in range(12):
            portion = min(needed,k-2)
            needed -= portion
            for a,b in pairs[j*block:(j+1)*block]:
                if portion & (2*(b-a)):
                    bins[i].append(b)
                    bins[-1].append(a)
                else:
                    bins[i].append(a)
                    bins[-1].append(b)
        assert needed == 0
    return bins


def verify():
    rng = Random(20261206)
    cases = 0
    for p in range(1, 7):
        for q in (0,1,5,17):
            k = cutoff(p,q)
            threshold = 4*k*k
            m = 4*k*p
            for mode in range(3):
                if mode == 0:
                    holes = set(range(q))
                elif mode == 1:
                    holes = set(range(m-q,m))
                else:
                    holes = set(rng.sample(range(m),q))
                total = m*m-sum(map(weight,holes))
                extra = total-p*threshold
                splits = sorted([0,extra]+[rng.randrange(extra+1) for _ in range(p-1)])
                targets = [threshold+b-a for a,b in zip(splits,splits[1:])]
                bins = partition(m,holes,targets)
                flat = [x for values in bins for x in values]
                assert len(flat) == len(set(flat)) == m-q
                assert set(flat).isdisjoint(holes) and min(flat)>=0 and max(flat)<m
                assert [sum(map(weight,b)) for b in bins] == targets
                cases += 1
    print('Constructed and checked exact partitions:',cases)


if __name__ == '__main__':
    verify()
