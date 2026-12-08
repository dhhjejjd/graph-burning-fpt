"""Exact reference implementation of minimum cost below the finite band.

Returns (cost, per-demand used radii) or None. This is a bounded arithmetic
subroutine; it is not an independent certificate for whole graph burning.
"""


def minimum_band_cover(m, forbidden, demands):
    demands = tuple(demands)
    blocked = frozenset(forbidden)
    if any(type(i) is not int or i < 0 for i in (m, *blocked, *demands)):
        raise ValueError("radii, horizon and demands must be nonnegative integers")
    if not demands:
        return 0, ()
    n = len(demands)
    band = min(m, max(demands) // 2 + n + len(blocked))
    return minimum_prefix_cover(band, blocked, demands)


def minimum_prefix_cover(band, blocked, demands):
    """Same DP with the exact supplied (non-expanded) finite horizon."""
    n = len(demands)
    if not n:
        return 0, ()
    initial = (0,) * n
    # Endpoint state -> (least full charge, linked predecessor).
    states = {initial: (0, None)}
    for r in range(band):
        if r in blocked:
            continue
        v = 2*r+1
        new = states.copy()
        for state, (fee, pred) in states.items():
            for i, (a, d) in enumerate(zip(state, demands)):
                if a == d:
                    continue
                b = state[:i] + (min(a+v, d),) + state[i+1:]
                old = new.get(b)
                if old is None or fee+v < old[0]:
                    new[b] = (fee+v, (pred, i, r))
        states = new
    end = states.get(demands)
    if end is None:
        return None
    fee, pred = end
    groups = [[] for _ in demands]
    while pred is not None:
        pred, i, r = pred
        groups[i].append(r)
    return fee, tuple(tuple(reversed(g)) for g in groups)
