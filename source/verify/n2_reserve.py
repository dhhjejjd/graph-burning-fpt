"""引理 3.3（预留贪心不失败）的独立核验

证明稿 §3.1 的构造是贪心：每组 12 套数对（每套对 delta = 1,2,...,K/4 取一个
(a, a+delta)）+ 1 个单件，全部落在 [0, K/2)。纸面证明的关键只有一行计数：

  坏起点数 <= 2|U| <= 2 U_max < K/4                            (3.1)

本脚本：
  1. 独立实现该贪心（不复用作者代码），在 (p,q) 网格 × 4 种缺项模式上跑；
  2. 统计失败次数（应为 0）、占用峰值（应 <= U_max）、坏起点的精确最大值
     （应 <= 2|U| 且严格 < K/4）；
  3. 核验全部保留下标落在 [0, K/2)。
"""
import random
import sys

def weight(r):
    return 2 * r + 1


def cutoff(p, q):
    k = 16
    while True:
        b = k.bit_length() - 1
        if k >= 8 * (p + q + 1) and k // 4 > 2 * (q + (p - 1) * (24 * b + 1)) + 2:
            return k
        k *= 2


def build_reserve(p, q, k, holes, exact_bad=False):
    """返回 (groups, peak, max_bad)。失败时 groups 为 None。"""
    b = k.bit_length() - 1
    quarter = k // 4
    half = k // 2
    used = set(holes)
    peak = len(used)
    max_bad = 0
    groups = []

    def bad_exact(delta):
        bad = 0
        for a in range(quarter):
            if a in used or (a + delta) in used:
                bad += 1
        return bad

    def bad_upper(delta):
        """坏起点数的上界 |U∩[0,K/4)| + |U∩[delta,delta+K/4)|。

        真实坏集是两个集合的并，故真实值 <= 该上界；上界 < K/4 即证存在好起点。"""
        a = 0
        for u in used:
            if u < quarter:
                a += 1
            if delta <= u < delta + quarter:
                a += 1
        return a

    for _ in range(p - 1):
        pairs = []
        for _ in range(12):
            delta = 1
            while delta <= quarter:
                bc = bad_upper(delta)
                if bc > max_bad:
                    max_bad = bc
                if exact_bad:
                    be = bad_exact(delta)
                    if be > max_bad:
                        max_bad = be
                a = None
                for cand in range(quarter):
                    if cand not in used and (cand + delta) not in used:
                        a = cand
                        break
                if a is None:
                    return None, peak, max_bad
                used.add(a)
                used.add(a + delta)
                if len(used) > peak:
                    peak = len(used)
                pairs.append((a, a + delta))
                delta *= 2
        s = None
        for cand in range(half):
            if cand not in used:
                s = cand
                break
        if s is None:
            return None, peak, max_bad
        used.add(s)
        if len(used) > peak:
            peak = len(used)
        groups.append((pairs, s))
    return groups, peak, max_bad


def make_holes(mode, q, k, rng):
    if q == 0:
        return set()
    lo = k // 2
    if mode == "front":
        return set(range(q))
    if mode == "inside":
        # 全部落在预留区 [0, K/2) 内，这是最坏情形
        return set(rng.sample(range(lo), min(q, lo)))
    if mode == "spread":
        step = max(1, lo // max(q, 1))
        return set(list(range(0, lo, step))[:q])
    return set(rng.sample(range(k), min(q, k)))


def main():
    rng = random.Random(20261208)
    fails = 0
    cases = 0
    worst_peak_ratio = 0.0
    worst_bad_ratio = 0.0
    bad_over_2u = 0
    outside = 0
    header = f"{'p':>3} {'q':>3} {'K':>7} {'U_max':>7} {'峰值':>5} {'坏起点':>6} {'2U':>5} {'K/4':>6}"
    print(header)
    print("-" * len(header))

    for p in list(range(1, 9)) + [10, 12]:
        for q in [0, 1, 2, 3, 5, 8, 12]:
            k = cutoff(p, q)
            b = k.bit_length() - 1
            umax = q + (p - 1) * (24 * b + 1)
            for mode in ("front", "inside", "spread", "random"):
                holes = make_holes(mode, q, k, rng)
                exact = k <= 2048
                groups, peak, max_bad = build_reserve(p, q, k, holes, exact_bad=exact)
                cases += 1
                if groups is None:
                    fails += 1
                    print(f"  失败 p={p} q={q} K={k} mode={mode}")
                    continue
                # 保留下标必须全部落在 [0, K/2)
                for pairs, s in groups:
                    for (x, y) in pairs:
                        if not (0 <= x < y < k // 2):
                            outside += 1
                    if not (0 <= s < k // 2):
                        outside += 1
                if peak > umax:
                    print(f"  峰值超界 p={p} q={q} K={k} peak={peak} U_max={umax}")
                worst_peak_ratio = max(worst_peak_ratio, peak / max(1, umax))
                if True:
                    if max_bad > 2 * peak:
                        bad_over_2u += 1
                    worst_bad_ratio = max(worst_bad_ratio, max_bad / max(1, k // 4))
                    if max_bad >= k // 4:
                        print(f"  坏起点占满 p={p} q={q} K={k} bad={max_bad} K/4={k//4}")
                if mode == "front":
                    print(f"{p:>3} {q:>3} {k:>7} {umax:>7} {peak:>5} {max_bad:>6} "
                          f"{2*peak:>5} {k//4:>6}")

    print()
    print(f"实例数 {cases}，贪心失败 {fails}，越界下标 {outside}")
    print(f"峰值 / U_max 最大值 = {worst_peak_ratio:.3f}（<=1 即不超界）")
    print(f"坏起点 / (K/4) 最大值 = {worst_bad_ratio:.4f}（<1 即总有可选起点）")
    print(f"坏起点 > 2|U| 的次数 = {bad_over_2u}")
    ok = fails == 0 and outside == 0 and worst_peak_ratio <= 1.0 and worst_bad_ratio < 1.0 and bad_over_2u == 0
    print("判定：", "通过" if ok else "失败")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
