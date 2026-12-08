#!/usr/bin/env python3
"""Exact finite-box reference producer. No SciPy or Z3 needed.

Usage: propose_bounded.py BOXED_MATRICES.json OUTPUT.json [MAX_NODES]
If the producer finds a model, OUTPUT is a candidate model (not a bundle).
Its 'kind' field distinguishes 'model' from 'refutation'.
If it reaches its limits, it writes no output. Check every answer in Lean.
"""
import json
import sys
from pathlib import Path


class Unknown(Exception):
    pass


def intlit(x):
    if type(x) is not int:
        raise Unknown("expected an integer literal")
    return x


def read_system(a):
    width = intlit(a["width"])
    if width < 0:
        raise Unknown("negative width")
    rows = []
    for row in a["rows"]:
        ts = []
        for j, c in row["terms"]:
            j, c = intlit(j), intlit(c)
            if not 0 <= j < width:
                raise Unknown("column out of range")
            ts.append((j, c))
        rows.append((ts, intlit(row["rhs"])))
    return width, rows


def bounded(width, rows, nodes):
    # Each chosen bound is literally present, not inferred from float data.
    lo, hi = [None]*width, [None]*width
    li, ui = [None]*width, [None]*width
    for i, (ts, rhs) in enumerate(rows):
        if len(ts) != 1:
            continue
        j, coef = ts[0]
        if coef == 1 and (hi[j] is None or rhs < hi[j]):
            hi[j], ui[j] = rhs, i
        if coef == -1 and (lo[j] is None or -rhs > lo[j]):
            lo[j], li[j] = -rhs, i
    for j in range(width):
        if lo[j] is None or hi[j] is None:
            raise Unknown("not a syntactically boxed matrix")
        if lo[j] > hi[j]:
            return False, [0, [[li[j], 1], [ui[j], 1]]]

    def go(rs, lows, highs):
        if nodes[0] <= 0:
            raise Unknown("node budget exhausted")
        nodes[0] -= 1
        j = max(range(width), default=None, key=lambda k: highs[k]-lows[k])
        if j is None or lows[j] == highs[j]:
            for k, (ts, rhs) in enumerate(rs):
                if sum(a*lows[i] for i, a in ts) > rhs:
                    pins = []
                    for c, v in enumerate(lows):
                        l = rs.index(([(c, -1)], -v))
                        u = rs.index(([(c, 1)], v))
                        pins.append([v, l, u])
                    return False, [3, k, pins]
            return True, lows
        b = (lows[j]+highs[j])//2
        new_hi = highs.copy()
        new_hi[j] = b
        yes, p = go([([(j, 1)], b)] + rs, lows, new_hi)
        if yes:
            return True, p
        new_lo = lows.copy()
        new_lo[j] = b+1
        yes, q = go([([(j, -1)], -(b+1))] + rs, new_lo, highs)
        if yes:
            return True, q
        return False, [2, [[j, 1]], b, p, q]

    return go(rows, lo, hi)


def main():
    if not 3 <= len(sys.argv) <= 4:
        raise SystemExit(__doc__)
    path, output = map(Path, sys.argv[1:3])
    nodes = [int(sys.argv[3]) if len(sys.argv) == 4 else 5000]
    try:
        data = json.loads(path.read_text())
        proofs = []
        for k, matrix in enumerate(data):
            has_model, obj = bounded(*read_system(matrix), nodes)
            if has_model:
                result = {"kind": "model", "branch": k, "values": obj}
                break
            proofs.append(obj)
        else:
            result = {"kind": "refutation", "proofs": proofs}
        with output.open("x") as dest:
            json.dump(result, dest, separators=(",", ":"))
            dest.write("\n")
    except (Unknown, ValueError, KeyError, TypeError, RecursionError, OSError) as ex:
        raise SystemExit(f"UNKNOWN (no output): {ex}")


if __name__ == "__main__":
    main()
