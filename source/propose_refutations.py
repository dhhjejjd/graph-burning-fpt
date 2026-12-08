#!/usr/bin/env python3
"""Propose Lean refutations using an untrusted SciPy/HiGHS oracle.

Usage: propose_refutations.py MATRICES.json BUNDLE.json [MAX_DEPTH] [MAX_NODES]
No result is a certificate until RefuteCli accepts it for the original input.
The producer may give up even on infeasible input.
"""
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack


class NoProof(Exception):
    pass


def integer(x):
    if type(x) is not int:
        raise NoProof("expected an integer literal")
    return x


def normalized_row(width, row):
    terms = {}
    for i, a in row["terms"]:
        i, a = integer(i), integer(a)
        if not 0 <= i < width:
            raise NoProof("column outside the input matrix")
        terms[i] = terms.get(i, 0) + a
    return {i: a for i, a in terms.items() if a != 0}, integer(row["rhs"])


def arrays(width, rows):
    ri, cj, vv = [], [], []
    for i, (terms, _) in enumerate(rows):
        for j, a in terms.items():
            ri.append(i)
            cj.append(j)
            vv.append(float(a))
    return csc_matrix((vv, (ri, cj)), shape=(len(rows), width)), np.asarray([r for _, r in rows], dtype=float)


def exact_combo(rows, coeffs):
    total, rhs = {}, 0
    for i, a in coeffs:
        if a < 0:
            return False
        terms, r = rows[i]
        rhs += a * r
        for j, t in terms.items():
            total[j] = total.get(j, 0) + a * t
    return rhs < 0 and not any(total.values())


def dual(width, rows, a, b):
    for i, (terms, rhs) in enumerate(rows):
        if not terms and rhs < 0:
            return [[i, 1]]
    if not rows:
        return None
    # A^T lambda=0, b^T lambda=-1, lambda>=0. The oracle is floating point.
    e = vstack([a.transpose(), csc_matrix(b.reshape(1, -1))], format="csc")
    d = linprog(np.zeros(len(rows)), A_eq=e,
                b_eq=np.concatenate([np.zeros(width), [-1]]),
                bounds=(0, None), method="highs")
    if not d.success:
        return None
    # Rational reconstruction is speculative; both here and in Lean the
    # final cancellation and strict negative RHS are checked exactly.
    for cap in (16, 128, 1024, 16384, 1_000_000, 10_000_000):
        fs = [Fraction(float(q)).limit_denominator(cap) for q in d.x]
        scale = math.lcm(*(f.denominator for f in fs))
        coeffs = [[i, int(f * scale)] for i, f in enumerate(fs) if f]
        if exact_combo(rows, coeffs):
            return coeffs
    return None


def propose_one(matrix, depth, counter):
    width = integer(matrix["width"])
    if width < 0:
        raise NoProof("negative column count")

    def visit(rows, fuel, allow_cut):
        if counter[0] <= 0 or fuel <= 0:
            raise NoProof("search limit reached")
        counter[0] -= 1
        a, b = arrays(width, rows)
        cert = dual(width, rows, a, b)
        if cert is not None:
            return [0, cert]
        if not width:
            raise NoProof("constant system is feasible or needs no refutation")
        # Try exact divisibility rounding once per initial row per path.
        if allow_cut:
            candidates = []
            for i, (terms, rhs) in enumerate(rows):
                g = math.gcd(*terms.values())
                if g > 1 and rhs % g:
                    candidates.append((i, g, ({j: v//g for j, v in terms.items()}, rhs//g)))
            if candidates and len(candidates) < fuel:
                extra = [row for _, _, row in reversed(candidates)]
                p = visit(extra + rows, fuel - len(extra), False)
                for off in reversed(range(len(candidates))):
                    old, g, _ = candidates[off]
                    p = [1, g, [[off + old, 1]], p]
                return p
        # A fractional coordinate is a suggestion, not an unsat inference.
        x = linprog(np.zeros(width), A_ub=a, b_ub=b,
                    bounds=(None, None), method="highs")
        if not x.success:
            raise NoProof("no exact conflict recovered")
        frac = [(abs(q-round(float(q))), i, float(q)) for i, q in enumerate(x.x)]
        err, j, y = max(frac)
        if err <= 1e-7:
            raise NoProof("oracle found no fractional coordinate")
        k = math.floor(y)
        left = visit([({j: 1}, k)] + rows, fuel-1, False)
        right = visit([({j: -1}, -(k+1))] + rows, fuel-1, False)
        return [2, [[j, 1]], k, left, right]

    return visit([normalized_row(width, row) for row in matrix["rows"]], depth, True)


def main():
    if not 3 <= len(sys.argv) <= 5:
        raise SystemExit(__doc__)
    path, out = map(Path, sys.argv[1:3])
    depth = int(sys.argv[3]) if len(sys.argv) >= 4 else 16
    counter = [int(sys.argv[4]) if len(sys.argv) >= 5 else 5000]
    try:
        matrices = json.loads(path.read_text())
        proofs = []
        for i, m in enumerate(matrices):
            try:
                proofs.append(propose_one(m, depth, counter))
            except NoProof as e:
                raise NoProof(f"matrix {i}: {e}") from e
        with out.open("x") as f:
            json.dump({"proofs": proofs}, f, separators=(",", ":"))
            f.write("\n")
    except (NoProof, ValueError, TypeError, KeyError, OverflowError, OSError) as e:
        raise SystemExit(f"UNKNOWN (no verified refutation): {e}")


if __name__ == "__main__":
    main()
