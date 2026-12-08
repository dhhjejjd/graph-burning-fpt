"""引理 3 端到端核验：独立实现 + 与作者实现对照

本脚本按论文 §3 的证明步骤**重新实现**一遍构造（预留 -> 大件降序 -> 小件切分
-> 修正），不复用作者代码，然后：

  1. 检查后置条件：每个可用下标恰好出现一次、避开缺口、每组和精确等于目标；
  2. 记录修正量 x_i = 5K - e_i 的落点，核验 3K < x_i < 7K 且 x_i < 12(K-2)
     （对应报告 §4 的引理 4.10，是本次审查新修的一处）；
  3. 与 /root/work/v2/odd_reservoir.partition 对照（若可用），两者应同时成功。

用法：
    python3 n3_lemma3_e2e.py            # 默认网格
    python3 n3_lemma3_e2e.py --quick    # 缩小网格
"""
import random
import sys
from bisect import bisect_right

def weight(r):
    return 2 * r + 1


def cutoff(p, q):
    k = 16
    while True:
        b = k.bit_length() - 1
        if k >= 8 * (p + q + 1) and k // 4 > 2 * (q + (p - 1) * (24 * b + 1)) + 2:
            return k
        k *= 2


def reserve(p, q, K, holes):
    """§3.1 的贪心预留。返回 (groups, reserved, 峰值占用)。"""
    quarter = K // 4
    half = K // 2
    used = set(holes)
    peak = len(used)
    ptr = {}
    groups = []

    def pick(delta):
        c = ptr.get(delta, 0)
        while c < quarter and (c in used or (c + delta) in used):
            c += 1
        ptr[delta] = c
        return c if c < quarter else None

    for _ in range(p - 1):
        pairs = []
        for _ in range(12):
            delta = 1
            while delta <= quarter:
                a = pick(delta)
                if a is None:
                    raise RuntimeError(f"预留失败 delta={delta}")
                used.add(a)
                used.add(a + delta)
                peak = max(peak, len(used))
                pairs.append((a, a + delta))
                delta *= 2
        s = None
        for c in range(half):
            if c not in used:
                s = c
                break
        if s is None:
            raise RuntimeError("单件预留失败")
        used.add(s)
        peak = max(peak, len(used))
        groups.append((pairs, s))
    return groups, used - set(holes), peak


def lemma3(p, q, m, holes, targets, stats=None):
    """§3 的完整构造。返回 p 个列表；失败返回 None。"""
    K = cutoff(p, q)
    b = K.bit_length() - 1
    holes = set(holes)
    groups, reserved, peak = reserve(p, q, K, holes)

    A = [sum(weight(a) for a, _ in prs) for prs, _ in groups]
    hs = [weight(s) for _, s in groups]
    Wi = [2 * A[i] + 12 * (K - 2) + hs[i] for i in range(p - 1)]
    beta = [A[i] + 5 * K for i in range(p - 1)]
    beta.append(sum(Wi) - sum(beta))
    if beta[-1] < 0:
        raise RuntimeError("末组预算为负")

    slack = [targets[i] - beta[i] for i in range(p)]
    if min(slack) < 0:
        return None
    bins = [[] for _ in range(p)]

    # §3.2 大件降序
    for r in range(m - 1, K - 1, -1):
        if r in holes:
            continue
        placed = False
        for i in range(p):
            if slack[i] >= weight(r):
                bins[i].append(r)
                slack[i] -= weight(r)
                placed = True
                break
        if not placed:
            return None

    # §3.2 小件切分
    low = [r for r in range(K) if r not in holes and r not in reserved]
    pref = [0]
    for r in low:
        pref.append(pref[-1] + weight(r))
    if pref[-1] != sum(slack):
        raise RuntimeError(f"前缀和与剩余空间不符 {pref[-1]} != {sum(slack)}")
    cuts = [0]
    cum = 0
    for i in range(p):
        cum += slack[i]
        cuts.append(bisect_right(pref, cum) - 1)
    for i in range(p):
        bins[i].extend(low[cuts[i]:cuts[i + 1]])

    # §3.2 修正
    xs = []
    block = b - 1
    for i in range(p - 1):
        prs, s = groups[i]
        need = targets[i] - sum(weight(r) for r in bins[i]) - A[i]
        if stats is not None:
            stats.append(need)
        if not (3 * K < need < 7 * K):
            raise RuntimeError(f"修正量越界 {need} (3K={3*K}, 7K={7*K})")
        if not (need < 12 * (K - 2)):
            # 报告 §4 引理 4.10 的新结论：修正量必须落在 12 套的覆盖上界内
            raise RuntimeError(f"修正量超过 12(K-2)={12*(K-2)}：{need}")
        if need % 2:
            bins[i].append(s)
            need -= weight(s)
        else:
            bins[-1].append(s)
        for j in range(12):
            portion = min(need, K - 2)
            need -= portion
            for (a, bb) in prs[j * block:(j + 1) * block]:
                if portion & (2 * (bb - a)):
                    bins[i].append(bb)
                    bins[-1].append(a)
                else:
                    bins[i].append(a)
                    bins[-1].append(bb)
        if need != 0:
            raise RuntimeError(f"修正未用完 {need}")
        xs.append(need)
    return bins


def check(bins, m, holes, targets):
    p = len(targets)
    flat = [r for g in bins for r in g]
    if len(flat) != len(set(flat)):
        return "重复下标"
    if set(flat) & set(holes):
        return "使用了禁用下标"
    if any(not (0 <= r < m) for r in flat):
        return "下标越界"
    if len(flat) != m - len(holes):
        return f"未覆盖全部可用下标 {len(flat)} != {m - len(holes)}"
    for i, g in enumerate(bins):
        if sum(weight(r) for r in g) != targets[i]:
            return f"第 {i} 组和 {sum(weight(r) for r in g)} != {targets[i]}"
    return None


def make_targets(p, W, thr, rng):
    extra = W - p * thr
    if extra < 0:
        return None
    cuts = sorted(rng.randrange(extra + 1) for _ in range(p - 1))
    bounds = [0] + cuts + [extra]
    return [thr + bounds[i + 1] - bounds[i] for i in range(p)]


def main():
    quick = "--quick" in sys.argv
    rng = random.Random(20261209)
    ref_mod = None
    try:
        sys.path.insert(0, "/root/work/v2")
        import odd_reservoir as ref_mod
    except Exception as e:  # noqa
        print(f"（作者实现不可用：{e}）")

    cases = 0
    fails = 0
    bad = 0
    mismatch = 0
    need_min = None
    need_max = None
    ps = [1, 2, 3, 4] if quick else [1, 2, 3, 4, 5]
    for p in ps:
        for q in [0, 1, 2, 3]:
            K = cutoff(p, q)
            thr = 4 * K * K
            # 最小可行 m：m^2 >= p*thr
            m = int((p * thr) ** 0.5)
            while m * m < p * thr:
                m += 1
            for holes_mode in ("none", "front", "inside", "random"):
                for dm in (0, 1):
                    mm = m + dm
                    if q and mm <= q:
                        continue
                    if holes_mode == "none":
                        holes = set()
                    elif holes_mode == "front":
                        holes = set(range(min(q, mm)))
                    elif holes_mode == "inside":
                        holes = set(rng.sample(range(mm // 2), min(q, mm // 2))) if q else set()
                    else:
                        holes = set(rng.sample(range(mm), min(q, mm)))
                    W = mm * mm - sum(weight(h) for h in holes)
                    tg = make_targets(p, W, thr, rng)
                    if tg is None:
                        continue
                    cases += 1
                    stats = []
                    try:
                        bins = lemma3(p, q, mm, holes, tg, stats)
                    except Exception as e:  # noqa
                        fails += 1
                        if fails <= 5:
                            print(f"  异常 p={p} q={q} m={mm} H={sorted(holes)}: {e}")
                        continue
                    if bins is None:
                        fails += 1
                        if fails <= 5:
                            print(f"  返回 None p={p} q={q} m={mm} H={sorted(holes)}")
                        continue
                    msg = check(bins, mm, holes, tg)
                    if msg:
                        bad += 1
                        if bad <= 5:
                            print(f"  后置条件失败 p={p} q={q} m={mm}: {msg}")
                    for x in stats:
                        need_min = x if need_min is None else min(need_min, x)
                        need_max = x if need_max is None else max(need_max, x)
                    # 与作者实现对照
                    if ref_mod is not None:
                        try:
                            rb = ref_mod.partition(mm, holes, tg)
                            if check(rb, mm, holes, tg) is not None:
                                mismatch += 1
                        except Exception:
                            mismatch += 1
    print(f"实例 {cases}，构造异常 {fails}，后置条件失败 {bad}，与作者实现不一致 {mismatch}")
    if need_min is not None:
        print(f"修正量范围：[{need_min}, {need_max}]（理论区间为 (3K, 7K)，K 随 p,q 变）")
    ok = fails == 0 and bad == 0 and mismatch == 0
    print("判定：", "通过" if ok else "失败")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
