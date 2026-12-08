#!/usr/bin/env python3
"""Validate actual ownership with a disjoint interval sweep; never expand m."""
import json
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def nat(x):
    return type(x) is int and x >= 0


def check(inp, out):
    m, holes, demands = (inp[k] for k in ("m", "holes", "demands"))
    require(nat(m) and type(holes) is list and type(demands) is list and demands, "input shape")
    require(all(nat(h) and h < m for h in holes) and len(set(holes)) == len(holes), "invalid holes")
    require(all(nat(d) for d in demands), "invalid demands")
    groups, masses = (out[k] for k in ("groups", "masses"))
    require(type(groups) is list and len(groups) == len(demands), "wrong number of bins")
    require(type(masses) is list and len(masses) == len(groups) and all(map(nat, masses)), "invalid masses")
    ranges = [(h, h + 1) for h in holes]
    actual = []
    for row in groups:
        require(type(row) is list, "bad row")
        total = 0
        for pair in row:
            require(type(pair) is list and len(pair) == 2 and all(map(nat, pair)), "malformed interval")
            lo, hi = pair
            require(lo < hi <= m, "empty, reversed, or out-of-range interval")
            ranges.append((lo, hi))
            total += hi * hi - lo * lo
        actual.append(total)
    last = 0
    for lo, hi in sorted(ranges):
        require(lo == last, "duplicate or missing radius")
        last = hi
    require(last == m, "missing terminal interval")
    available = m * m - sum(2 * h + 1 for h in holes)
    require(sum(demands) <= available, "insufficient total capacity")
    expected = demands[:-1] + [demands[-1] + available - sum(demands)]
    require(actual == masses == expected, "wrong per-bin mass")
    return sum(map(len, groups))


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: check_compact_odd.py input.json certificate.json")
    try:
        with open(sys.argv[1], encoding="utf-8") as f:
            inp = json.load(f)
        with open(sys.argv[2], encoding="utf-8") as f:
            out = json.load(f)
        count = check(inp, out)
    except (ValueError, KeyError, TypeError, OSError) as exc:
        sys.exit(str(exc))
    print(f"valid: {count} nonempty ownership intervals")


if __name__ == "__main__":
    main()
