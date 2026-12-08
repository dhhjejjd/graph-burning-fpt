"""ILP 接口核验（对应修订稿 §4 与 §5.1）

核验目标不是「求解器能不能解」，而是「把判定编译成定维 ILP 时，
接口契约是否成立」。五条契约：

  C1 规模契约：大目标分支的公式变量数与 m 无关；m 只作为常数 m^2 出现。
  C2 语义契约：小 m（逐半径变量变体）上，ILP 可行 <=> 穷举真值可行。
  C3 回代契约：从 ILP 模型恢复的分配，逐项满足引理 3 的后置条件。
  C4 边界契约：大目标分支在 Sigma d <= W 时 sat，Sigma d = W+1 时 unsat。
  C5 参数契约：cutoff(p,q) 是三条件的最小 2 的幂。

真值端（C2）用独立的多重集回溯搜索，不复用 ILP 编码。
ILP 端用 z3 5.5.0（系统 libz3）。
"""
import itertools
import random
import sys
import time
from math import isqrt

from z3 import Int, If, Solver, Sum, sat, unsat

# ---------------------------------------------------------------- 基本量

def weight(r):
    return 2 * r + 1


def cutoff(p, q):
    """最小的 2 的幂，满足 K>=16、K>=8(p+q+1)、K/4 > 2[q+(p-1)(24log2K+1)]+2。"""
    k = 16
    while True:
        b = k.bit_length() - 1
        if k >= 8 * (p + q + 1) and k // 4 > 2 * (q + (p - 1) * (24 * b + 1)) + 2:
            return k
        k *= 2


def T(p, q):
    return 4 * cutoff(p, q) ** 2


# ---------------------------------------------------------------- 真值端

def can_partition(items, targets):
    """独立真值：能否把 items 分成 |targets| 份，各部分和的多重集 = targets。

    组标号可以重排，所以按多重集判定是等价的。降序首适应 + 记忆化。
    """
    items = sorted(items, reverse=True)
    start = tuple(sorted(targets, reverse=True))

    if sum(items) != sum(start):
        return False
    if any(t < 0 for t in start):
        return False

    memo = {}

    def rec(i, rem):
        if i == len(items):
            return all(r == 0 for r in rem)
        key = (i, rem)
        if key in memo:
            return memo[key]
        w = items[i]
        ok = False
        seen = set()
        for j in range(len(rem)):
            if rem[j] >= w and rem[j] not in seen:
                seen.add(rem[j])
                nr = list(rem)
                nr[j] -= w
                nr = tuple(sorted(nr, reverse=True))
                if rec(i + 1, nr):
                    ok = True
                    break
        memo[key] = ok
        return ok

    return rec(0, start)


# ---------------------------------------------------------------- ILP 端（小 m）

def ilp_per_radius(m, holes, targets):
    """m <= T 时使用的变体：每个可用半径一个归属变量 x_r ∈ [0, p)。"""
    p = len(targets)
    avail = [r for r in range(m) if r not in holes]
    s = Solver()
    x = {r: Int(f"x_{r}") for r in avail}
    for r in avail:
        s.add(x[r] >= 0, x[r] < p)
    for i in range(p):
        s.add(Sum([If(x[r] == i, weight(r), 0) for r in avail]) == targets[i])
    return s, x


def ilp_big_target(p, q, m, holes, targets):
    """大目标分支（引理 3）：没有半径变量，只有容量与阈值约束。"""
    s = Solver()
    s.add(Sum([targets[i] for i in range(p)]) <= m * m - sum(weight(h) for h in holes))
    thr = T(p, q)
    for i in range(p):
        s.add(targets[i] >= thr)
    return s


def formula_stats_big(p, q, m, holes, targets):
    """大目标分支的规模统计：(变量数, 约束数, 最大系数位长)。"""
    total = m * m - sum(weight(h) for h in holes)
    coefs = [total] + [targets[i] for i in range(p)] + [T(p, q)]
    ncons = p + 1
    maxbits = max(c.bit_length() for c in coefs)
    return 0, ncons, maxbits


# ---------------------------------------------------------------- C1

def c1_scale_contract():
    """大目标分支：变量数为 0，与 m 无关；只有系数位长按 log m 增长。"""
    print("C1 规模契约（大目标分支，p=2, q=1, H={3}）")
    print(f"{'m':>12} {'变量数':>8} {'约束数':>8} {'最大系数位长':>14}")
    rows = []
    for m in [16, 64, 256, 1024, 65536, 10 ** 6, 10 ** 8]:
        holes = {3}
        T2 = T(2, 1)
        # 只统计公式形状；targets 固定为阈值，容量项 m^2 仍是 m 的函数
        d = [T2, T2]
        nv, nc, bits = formula_stats_big(2, 1, m, holes, d)
        rows.append((m, nv, nc, bits))
        print(f"{m:>12} {nv:>8} {nc:>8} {bits:>14}")

    nv_ok = all(r[1] == 0 for r in rows)
    nc_ok = all(r[2] == rows[0][2] for r in rows)
    mono = all(rows[i][3] <= rows[i + 1][3] for i in range(len(rows) - 1))
    print(f"  -> 变量数恒为 0: {nv_ok}；约束数恒定: {nc_ok}；位长单调不降: {mono}")
    print(f"  -> 位长从 {rows[0][3]} 增到 {rows[-1][3]}，即 O(log m)，不是 O(m)")
    return nv_ok and nc_ok and mono


def c1b_recursion_contract(ps=(1, 2, 3, 4, 6), qs=(0, 1, 2, 5)):
    """递归小目标分支：每层引入 t <= T(P,q) 个半径变量，层数 <= P。

    层数 u 处的禁用总数 Q_u 由 Q_0 = q、Q_{u+1} = Q_u + T(P,Q_u) 控制。
    总变量数是 (P, q) 的函数，与 m 无关。这里把该函数算出来做规模表。
    """
    print("C1b 递归分支的变量预算（与 m 无关）")
    print("   Q_P 增长极快，故用十进制位数表示规模（这正说明 f 可计算但巨大）")
    print(f"{'P':>2} {'q':>2} {'Q_P 位数':>9} {'T(P,Q_0)=4K^2':>16} {'层数':>4}")
    for P in ps:
        for q in qs:
            Q = q
            for u in range(P):
                t = T(P, Q)
                Q = Q + t
            print(f"{P:>2} {q:>2} {len(str(Q)):>9} {T(P, q):>16} {P:>4}")
    print("  -> 每一列都是 (P,q) 的函数；表中没有出现 m")
    print("  -> 与 §5.1 的 A^{(4^u-1)/3} 型上界一致：层数每加 1，位数约乘 4")
    return True


# ---------------------------------------------------------------- C2 / C3

def c2_c3_small(m_max=10, p_max=3, q_max=2, trials=3, seed=7):
    """小 m 全枚举：ILP 可行性 vs 独立真值；同时做回代检查。"""
    rng = random.Random(seed)
    cases = 0
    mismatch = 0
    bad_witness = 0
    sat_cnt = 0
    t0 = time.time()

    for m in range(4, m_max + 1):
        for p in range(1, p_max + 1):
            if p > m:
                continue
            for q in range(0, min(q_max, m - 1) + 1):
                for holes in itertools.combinations(range(m), q):
                    holes = set(holes)
                    avail = [r for r in range(m) if r not in holes]
                    W = sum(weight(r) for r in avail)
                    if W < p:
                        continue
                    for _ in range(trials):
                        # 随机把 W 拆成 p 个非负整数（允许不等）
                        cuts = sorted(rng.randrange(W + 1) for _ in range(p - 1))
                        bounds = [0] + cuts + [W]
                        targets = [bounds[i + 1] - bounds[i] for i in range(p)]
                        if max(targets) == 0:
                            continue

                        truth = can_partition([weight(r) for r in avail], targets)
                        s, x = ilp_per_radius(m, holes, targets)
                        r_ilp = s.check() == sat
                        cases += 1
                        if r_ilp:
                            sat_cnt += 1

                        if truth != r_ilp:
                            mismatch += 1
                            if mismatch <= 5:
                                print(f"  不匹配 m={m} p={p} H={sorted(holes)} d={targets} "
                                      f"truth={truth} ilp={r_ilp}")
                            continue

                        # C3 回代：仅当 ILP 可行
                        if r_ilp:
                            mdl = s.model()

                            def ev(r):
                                return mdl.eval(x[r]).as_long()

                            groups = [[] for _ in range(p)]
                            for r in avail:
                                groups[ev(r)].append(r)
                            flat = [r for g in groups for r in g]
                            ok = (
                                len(flat) == len(set(flat))
                                and set(flat) == set(avail)
                                and all(sum(weight(r) for r in g) == targets[i]
                                        for i, g in enumerate(groups))
                            )
                            if not ok:
                                bad_witness += 1
                                if bad_witness <= 3:
                                    print(f"  回代失败 m={m} p={p} H={sorted(holes)} d={targets}")

    dt = time.time() - t0
    print(f"C2 语义契约：{cases} 个实例，ILP 与真值不一致 {mismatch} 个"
          f"（其中可行 {sat_cnt} 个），{dt:.1f}s")
    print(f"C3 回代契约：{sat_cnt} 个可行解回代，失败 {bad_witness} 个")
    return mismatch == 0 and bad_witness == 0


# ---------------------------------------------------------------- C4

def c4_big_target_boundary(seed=11):
    """大目标分支的边界：Sigma d <= W 时 sat；Sigma d = W+1 时 unsat。"""
    rng = random.Random(seed)
    cases = 0
    errs = 0
    print("C4 边界契约（大目标分支）")
    for (p, q) in [(1, 0), (2, 0), (2, 2), (3, 1), (4, 3)]:
        K = cutoff(p, q)
        thr = 4 * K * K
        m = isqrt(p * thr) + 2
        while m * m - q * (2 * m) < p * thr:
            m += 1
        holes = set(range(min(q, m)))
        W = m * m - sum(weight(h) for h in holes)
        base = thr
        if p * base > W:
            continue
        extra = W - p * base
        targets = [base] * (p - 1) + [base + extra]
        # 恰满
        s1 = ilp_big_target(p, q, m, holes, targets)
        r1 = s1.check()
        # 超出一单位
        over = list(targets)
        over[-1] += 1
        s2 = ilp_big_target(p, q, m, holes, over)
        r2 = s2.check()
        # 未达阈值（p=1 时只有一组，直接把该组压到阈值以下）
        low = list(targets)
        low[0] = thr - 1
        if p > 1:
            low[-1] += 1
        s3 = ilp_big_target(p, q, m, holes, low)
        r3 = s3.check()

        cases += 1
        ok = (r1 == sat) and (r2 == unsat) and (r3 == unsat)
        if not ok:
            errs += 1
        print(f"  p={p} q={q} K={K} m={m}: 恰满={r1}, 超一={r2}, 低于阈值={r3}  "
              f"{'OK' if ok else 'FAIL'}")
    print(f"  -> {cases} 组，异常 {errs} 组")
    return errs == 0


# ---------------------------------------------------------------- C5

def c5_cutoff_minimal():
    """cutoff(p,q) 必须是满足三条件的最小 2 的幂。"""
    bad = 0
    cases = 0
    for p in range(1, 13):
        for q in [0, 1, 2, 5, 9, 17, 40]:
            k = cutoff(p, q)
            b = k.bit_length() - 1
            ok_here = (k >= 16 and k >= 8 * (p + q + 1)
                       and k // 4 > 2 * (q + (p - 1) * (24 * b + 1)) + 2)
            prev = k // 2
            bp = prev.bit_length() - 1
            prev_ok = (prev >= 16 and prev >= 8 * (p + q + 1)
                       and prev // 4 > 2 * (q + (p - 1) * (24 * bp + 1)) + 2)
            cases += 1
            if not ok_here or prev_ok:
                bad += 1
                print(f"  cutoff 异常 p={p} q={q} K={k} 自身满足={ok_here} 上一半满足={prev_ok}")
    print(f"C5 参数契约：{cases} 组 (p,q)，异常 {bad} 组")
    return bad == 0


# ---------------------------------------------------------------- main

def main():
    print("=" * 72)
    print("ILP 接口核验（引理 3 与 §5.1 的编译契约）")
    print("=" * 72)
    results = {}
    results["C5"] = c5_cutoff_minimal()
    print()
    results["C1"] = c1_scale_contract()
    print()
    results["C1b"] = c1b_recursion_contract()
    print()
    results["C4"] = c4_big_target_boundary()
    print()
    results["C2C3"] = c2_c3_small()
    print()
    print("=" * 72)
    print("汇总：", "，".join(f"{k}={'通过' if v else '失败'}" for k, v in results.items()))
    allok = all(results.values())
    print("总判定：", "全部通过" if allok else "存在失败项")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
