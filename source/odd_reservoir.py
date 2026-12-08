"""Round 7: local reservoirs on adjacent cuts of an odd-item partition."""
from bisect import bisect_right
from functools import cache
from itertools import accumulate


@cache
def cutoff(parts, holes):
    if parts < 1 or holes < 0:
        raise ValueError("invalid partition parameters")
    k = 16
    while (k < 8*(parts+holes+1) or
           k//4 <= 2*(holes+(parts-1)*(4*(k.bit_length()-1)+1))+2):
        k *= 2
    return k


def threshold(p, q):
    if p < 1 or q < 0:
        raise ValueError("invalid partition parameters")
    if p == 1:
        return 0
    k = cutoff(p, q)
    b = k.bit_length()-1
    return max((4*b+9)*k, ((3*k//4)**2+p-1)//p)


def weight(index):
    return 2*index+1


def reserve(p, holes, k):
    used = set(holes)
    chain = []
    b = k.bit_length()-1
    for _ in range(p-1):
        pairs = []
        for j in range(2*b):
            delta = 1 << (j % b)
            a = next(x for x in range(k//4) if x not in used and x+delta not in used)
            used.update((a, a+delta))
            pairs.append((a, a+delta))
        z = next(x for x in range(k//4) if x not in used)
        used.add(z)
        chain.append((pairs, z))
    return chain, used-set(holes)


def partition_certificate(m, holes, demands):
    holes, demands = list(holes), list(demands)
    p = len(demands)
    H = set(holes)
    if (m < 0 or not p or len(H) != len(holes)
        or any(not 0 <= r < m for r in H)
        or any(d < threshold(p, len(H)) for d in demands)):
        raise ValueError("outside theorem hypotheses")
    targets = demands[:]
    extra = m*m - sum(map(weight, H)) - sum(targets)
    if extra < 0:
        raise ValueError("insufficient total available weight")
    targets[-1] += extra
    result = dict(m=m, holes=sorted(H), demands=demands)
    if p == 1:
        return result | dict(groups=[[r for r in range(m) if r not in H]], pools=[], errors=[0,0])

    k = cutoff(p,len(H))
    b = k.bit_length()-1
    chain, reserved = reserve(p,H,k)
    baseline = [0]*p
    for i, (pairs, z) in enumerate(chain):
        a = sum(weight(u) for u,v in pairs)
        v = sum(weight(u)+weight(v) for u,v in pairs) + weight(z)
        baseline[i] += a+k
        baseline[i+1] += v-a-k
    slack = [d-a for d,a in zip(targets,baseline)]
    bins = [[] for _ in demands]
    for r in range(m-1,k-1,-1):
        if r not in H:
            i = next(i for i,s in enumerate(slack) if s >= weight(r))
            bins[i].append(r)
            slack[i] -= weight(r)
    low = [r for r in range(min(k,m)) if r not in H and r not in reserved]
    prefix = [0, *accumulate(map(weight,low))]
    cuts, errors = [0],[0]
    for s in accumulate(slack):
        c = bisect_right(prefix,s)-1
        cuts.append(c)
        errors.append(prefix[c]-s)
    for i in range(p):
        bins[i].extend(low[cuts[i]:cuts[i+1]])

    for i,(pairs,z) in enumerate(chain):
        inc = k - errors[i+1]
        if inc % 2:
            bins[i].append(z)
            inc -= weight(z)
        else:
            bins[i+1].append(z)
        for j in range(2):
            portion = min(inc,2*k-2)
            inc -= portion
            for lo,hi in pairs[j*b:(j+1)*b]:
                if portion & (2*(hi-lo)):
                    lo,hi = hi,lo
                bins[i].append(lo)
                bins[i+1].append(hi)
        if inc != 0:
            raise ArithmeticError("binary correction budget exhausted")
    return result | dict(groups=bins,pools=chain,errors=errors)


def partition(m, holes, targets):
    return partition_certificate(m,holes,targets)["groups"]


if __name__ == '__main__':
    import json
    from sys import argv
    with open(argv[1],encoding="utf-8") as stream:
        data = json.load(stream)
    with open(argv[2],"x",encoding="utf-8") as stream:
        json.dump(partition_certificate(**data),stream)
