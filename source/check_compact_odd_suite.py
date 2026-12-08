#!/usr/bin/env python3
"""Adversarial JSON boundary tests; correctness is proved in CompactOddCheck."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: check_compact_odd_suite.py path/to/CompactOddVerifyCli.lean")
    checker = Path(sys.argv[1]).resolve()
    valid = {"groups": [[[3, 4], [0, 1]], [[1, 3]]], "masses": [8, 8]}
    t = {"m": 4, "holes": [], "demands": [8, 8]}
    cases = [
        ("unsorted valid", t, valid, True),
        ("same masses but reused radii", t,
         {"groups": [valid["groups"][0], valid["groups"][0]], "masses": [8, 8]}, False),
        ("missing endpoint with consistent mass", {**t, "demands": [8, 4]},
         {"groups": [valid["groups"][0], [[1, 2]]], "masses": [8, 3]}, False),
        ("spurious empty interval", t,
         {"groups": [valid["groups"][0] + [[4, 4]], [[1, 3]]], "masses": [8, 8]}, False),
        ("negative endpoint", t,
         {"groups": [[[-1, 1], [3, 4]], [[1, 3]]], "masses": [8, 8]}, False),
        ("hole reuse", {**t, "holes": [0], "demands": [7, 7]}, valid, False),
        ("false stored mass", t, {**valid, "masses": [9, 7]}, False),
        ("duplicated input holes", {**t, "holes": [0, 0]}, valid, False),
        ("real slack", {"m": 4, "holes": [1], "demands": [5, 0]},
         {"groups": [[[2, 3]], [[0, 1], [3, 4]]], "masses": [5, 8]}, True),
        ("empty universe", {"m": 0, "holes": [], "demands": [0]},
         {"groups": [[]], "masses": [0]}, True),
        ("below sufficient cutoff", {"m": 4, "holes": [], "demands": [0, 0]},
         {"groups": [[], [[0, 4]]], "masses": [0, 16]}, True),
    ]
    with tempfile.TemporaryDirectory() as d:
        p, q = Path(d)/"input.json", Path(d)/"certificate.json"
        for name, inp, cert, expect in cases:
            p.write_text(json.dumps(inp))
            q.write_text(json.dumps(cert))
            r = subprocess.run(["lake", "env", "lean", "-j", "1", "--run", str(checker), str(p), str(q)],
                               text=True, capture_output=True, timeout=90)
            if (r.returncode == 0) != expect:
                sys.exit(f"{name}: {r.stdout} {r.stderr}")
            if not expect and "error:" in r.stdout:
                sys.exit(f"{name}: unexpected Lean diagnostic: {r.stdout}")
            print(f"{name}: {'accepted' if expect else 'rejected'}", flush=True)


if __name__ == "__main__":
    main()
