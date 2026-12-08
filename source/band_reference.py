"""Reference compiler for the finite-band graph-burning decision branch.

The flat compiler produces conjunctions of integer affine guards. The optional
libz3 runner is a diagnostic backend, not the backend used in the bit-time proof.
Input: {"marks": h, "budget": m, "edges": [[mark_a, mark_b, positive_length], ...]}.
"""
from __future__ import annotations

import argparse
import ctypes
import ctypes.util
import itertools
import json
from functools import lru_cache
from math import isqrt

from finite_band import minimum_prefix_cover


def smt(op, *terms):
    return "(" + " ".join((op, *map(str, terms))) + ")"


def le(a, b):
    return smt("<=", a, b)


def eq(a, b):
    return smt("=", a, b)


def plus(*xs):
    return smt("+", *xs) if len(xs) > 1 else (str(xs[0]) if xs else "0")


def minus(a, b):
    return smt("-", a, b)


def conjunction(xs):
    xs = list(xs)
    return smt("and", *xs) if len(xs) > 1 else (xs[0] if xs else "true")


def disjunction(xs):
    xs = list(xs)
    return smt("or", *xs) if len(xs) > 1 else (xs[0] if xs else "false")


def validate(data):
    h, m, ed = data["marks"], data["budget"], data["edges"]
    if type(h) is not int or h < 0 or type(m) is not int or m < 0:
        raise ValueError("marks and budget must be nonnegative integers")
    E = []
    for a, b, n in ed:
        if any(type(i) is not int for i in (a, b, n)) or not (0 <= a < h and 0 <= b < h and n > 0):
            raise ValueError("invalid corridor")
        E.append((a, b, n))
    return h, m, tuple(E)


def mark_distances(h, E):
    D = [[None] * h for _ in range(h)]
    for i in range(h):
        D[i][i] = 0
    for a, b, n in E:
        if D[a][b] is None or n < D[a][b]:
            D[a][b] = D[b][a] = n
    for k in range(h):
        for a in range(h):
            for b in range(h):
                if D[a][k] is None or D[k][b] is None:
                    continue
                n = D[a][k] + D[k][b]
                if D[a][b] is None or n < D[a][b]:
                    D[a][b] = n
    return D


@lru_cache(maxsize=None)
def exponent(p, holes):
    n = 0
    while True:
        K = 2 << n
        if K >= 16 and K >= 8 * (p + holes + 2) and K // 4 > 2 * (holes + p * (24 * (n + 1) + 1)) + 2:
            return n
        n += 1


def prefix_cases(order, upper, q):
    p = max(0, len(order) - 1)

    def rec(small, holes):
        n = exponent(p, holes)
        cut = 1 << (2*n)
        t = len(small)
        lower = max(small[-1] if small else 0, cut if len(order)-t >= 2 else 0)
        if all(upper[edge] >= lower for edge in order[t:]):
            yield small, lower
        if len(order)-t >= 2:
            cap = min(upper[order[t]], cut-1)
            for d in range(small[-1] if small else 0, cap+1):
                yield from rec((*small, d), holes + isqrt(d))

    yield from rec((), q)


def packing_cases(m, upper, q):
    p = len(upper)
    for order in itertools.permutations(range(p)):
        for small, min_tail in prefix_cases(order, upper, q):
            band = min(m, max(small, default=0)//2 + len(small) + q)
            for sig in itertools.product((*range(band), None), repeat=q):
                low = frozenset(r for r in sig if r is not None)
                high = sig.count(None)
                if len(low) + high != q or high > m-band:
                    continue
                answer = minimum_prefix_cover(band, low, small)
                if answer is None:
                    continue
                fee, _ = answer
                d = [f"d{j}" for j in order]
                rr = [f"r{i}" for i in range(q)]
                guards = [le(a, b) for a, b in zip(d, d[1:])]
                guards.extend(eq(d[j], k) for j, k in enumerate(small))
                guards.extend(le(min_tail, v) for v in d[len(small):])
                guards.extend(le(band, r) if k is None else eq(r, k) for r, k in zip(rr, sig))
                total = plus(fee, *(plus(v, v, 1) for v in rr), *d[len(small):])
                guards.append(le(total, m*m))
                yield guards


def geometry(h, m, E, long, D, hosts):
    q = len(hosts)
    names, common = [], []
    for i, (kind, k) in enumerate(hosts):
        x, r = f"x{i}", f"r{i}"
        names.extend((x, r))
        common.extend((le(0, r), le(r, m-1)))
        if kind == "mark":
            common.append(eq(x, 0))
        else:
            common.extend((le(1, x), le(x, E[k][2]-1)))

    def routes(i, a):
        kind, k = hosts[i]
        if kind == "mark":
            if D[k][a] is not None:
                yield D[k][a]
        else:
            v, w, n = E[k]
            if D[v][a] is not None:
                yield plus(f"x{i}", D[v][a])
            if D[w][a] is not None:
                yield plus(minus(n, f"x{i}"), D[w][a])

    marks = [[(le(cost, f"r{i}"),) for i in range(q) for cost in routes(i, a)] for a in range(h)]
    contact = [[(le(cost, f"r{i}"),) for a in range(h) for cost in routes(i, a)] for i in range(q)]
    menus = marks + contact
    for j, e in enumerate(long):
        a, b, n = E[e]
        d, l, s = f"d{j}", f"l{j}", f"s{j}"
        names.extend((d, l, s))
        common.extend((le(0, d), le(d, n-1), le(n-1, plus(d,l,s))))
        for right, side, w in ((False,a,l),(True,b,s)):
            common.extend((le(0,w),le(w,n-1)))
            offers = [(eq(w, 0),)]
            for i, host in enumerate(hosts):
                r = f"r{i}"
                offers.extend((le(plus(cost,w),r),) for cost in routes(i, side))
                if host == ("inside",e):
                    f = minus(n, f"x{i}") if right else f"x{i}"
                    offers.append((le(f,r),le(w,plus(f,r))))
            menus.append(offers)
    return names, common, menus


def instances(data, flat=True, packing=packing_cases):
    h, m, E = validate(data)
    if h == 0:
        yield (), ()
        return
    if m == 0:
        return
    long = tuple(e for e, (_, _, n) in enumerate(E) if n > 1)
    D = mark_distances(h,E)
    catalog = [("mark",k) for k in range(h)] + [("inside",e) for e in long]
    upper = [E[e][2]-1 for e in long]
    for q in range(1,min(h,m)+1):
        for hosts in itertools.product(catalog, repeat=q):
            names, common, menus = geometry(h,m,E,long,D,hosts)
            if any(not menu for menu in menus):
                continue
            for pack in packing(m,upper,q):
                if flat:
                    for rs in itertools.permutations(range(q)):
                        distinct = [le(plus(f"r{a}",1),f"r{b}") for a,b in zip(rs,rs[1:])]
                        for chosen in itertools.product(*menus):
                            yield names, common + pack + distinct + [g for row in chosen for g in row]
                else:
                    different = [smt("distinct", *(f"r{i}" for i in range(q)))] if q > 1 else []
                    menu_rows = [disjunction(conjunction(alts) for alts in menu) for menu in menus]
                    yield names, common + pack + different + menu_rows


class Z3:
    def __init__(self):
        lib = ctypes.util.find_library("z3")
        if not lib:
            raise RuntimeError("libz3 unavailable")
        self.z = z = ctypes.CDLL(lib)
        ptr = ctypes.c_void_p
        for name, out, ins in [
            ("Z3_mk_config",ptr,[]), ("Z3_del_config",None,[ptr]),
            ("Z3_mk_context",ptr,[ptr]), ("Z3_del_context",None,[ptr]),
            ("Z3_eval_smtlib2_string",ctypes.c_char_p,[ptr,ctypes.c_char_p]),
        ]:
            f = getattr(z,name)
            f.restype, f.argtypes = out, ins

    def __call__(self, names, guards):
        text = ["(set-logic QF_LIA)", *(f"(declare-const {v} Int)" for v in names),
                *(f"(assert {g})" for g in guards), "(check-sat)"]
        config = self.z.Z3_mk_config()
        ctx = self.z.Z3_mk_context(config)
        self.z.Z3_del_config(config)
        try:
            ans = self.z.Z3_eval_smtlib2_string(ctx, "\n".join(text).encode("ascii")).decode().strip()
        finally:
            self.z.Z3_del_context(ctx)
        if ans not in ("sat","unsat"):
            raise RuntimeError("ILP backend returned " + ans)
        return ans == "sat"


def decide(data, flat=False):
    backend = Z3()
    return any(backend(names, guards) for names,guards in instances(data, flat=flat))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input")
    cli.add_argument("--flat",action="store_true",help="enumerate literal conjunction-only matrices")
    args = cli.parse_args()
    with open(args.input,encoding="utf-8") as f:
        print("sat" if decide(json.load(f),flat=args.flat) else "unsat")
