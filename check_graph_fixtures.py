"""Check four supplied optimum values by direct breadth-first enumeration."""
from pathlib import Path
import json
source = Path(__file__).resolve().parent / "source"
for name in ("empty", "graph_edge", "path4", "isolates3"):
    graph = json.loads((source / (name + "_raw.json")).read_bytes())
    expected = json.loads((source / (name + "_raw_stream57.json")).read_bytes())["rounds"]
    vertices = frozenset(graph["vertices"])
    edges = graph["edges"]
    states = {frozenset()}
    rounds = 0
    while vertices not in states:
        following = set()
        for burned in states:
            spread = burned | {v for a,b in edges for u,v in ((a,b),(b,a)) if u in burned}
            for seed in vertices - burned:
                following.add(spread | {seed})
        states = following
        rounds += 1
    assert rounds == expected, (name, rounds, expected)
    print(name, rounds)
