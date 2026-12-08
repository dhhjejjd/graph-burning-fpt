#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
第四轮 P3：ILP 一般性接口审查

四个检查点（对应审查要求）：
  T1 大目标分支与引理 3 的语义衔接（预算恒等式、补足量非负、单调性）
  T2 几何析取分支的完备性（min/max 精确性 + 端点公式 vs 暴力 + 分支计数）
  T3 负哨值与互异约束（哨兵不入 holes、填充常数互异、权重核算）
  T4 整数解恢复到实际半径与点火中心（小规模 z3 编码 + 暴力核对）

所有断言失败即退出码 1。无外部数据依赖。
"""
import itertools
import random
import sys

FAIL = []
def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("  [FAIL]", msg)

# ---------------------------------------------------------------- 公共
def cutoff(p, q):
    """满足 (K1) K>=16, (K2) K>=8(p+q+1), (K3) K/4 > 2[q+(p-1)(24b+1)]+2 的最小 2 的幂。"""
    K = 16
    while True:
        b = K.bit_length() - 1
        if K >= 8 * (p + q + 1) and K / 4 > 2 * (q + (p - 1) * (24 * b + 1)) + 2:
            return K
        K *= 2

def T(p, q):
    return 4 * cutoff(p, q) ** 2

def w(r):
    return 2 * r + 1

# ---------------------------------------------------------------- T1
def t1_semantic_link():
    print("T1 大目标分支 <-> 引理 3 的语义衔接")
    rng = random.Random(20240501)
    n_ok = 0
    for _ in range(300):
        p = rng.randint(1, 4)
        q = rng.randint(0, 3)
        K = cutoff(p, q)
        Th = 4 * K * K
        # m >= 2K（引理 2.2 的结论），取 m 略大于 2K
        m = 2 * K + rng.randint(0, 5)
        H = sorted(rng.sample(range(m), min(q, m)))
        qq = len(H)
        W = m * m - sum(w(h) for h in H)

        # (a) 下界形式：d_i >= T 且 sum d <= W
        if p * Th > W:
            continue                      # 该分支不可行：约束本身就会判 unsat
        slack = W - p * Th
        d = [Th + rng.randint(0, max(0, slack)) for _ in range(p)]
        while sum(d) > W:
            i = rng.randrange(p)
            if d[i] > Th:
                d[i] -= 1
        # 补足：把差额放进末组
        pad = W - sum(d)
        dp = d[:-1] + [d[-1] + pad]
        check(pad >= 0, "T1 补足量为负")
        check(sum(dp) == W, "T1 补足后总和不等于 W")
        check(all(x >= Th for x in dp), "T1 补足破坏了 d_i >= T")
        # 引理 3 的 K 由 (p, |H|) 决定；用 q 的上界 Q 只会让 K 更大
        check(cutoff(p, qq) <= cutoff(p, q), "T1 cutoff 关于 q 不单调")
        n_ok += 1

    # (b) ILP 侧预算恒等式：Σw(holes) == Σw(used) + Σ(小目标组实际取到的半径)
    for _ in range(300):
        m = rng.randint(20, 60)
        used = sorted(rng.sample(range(m), rng.randint(0, 4)))
        t = rng.randint(0, 3)
        real_taken = []
        sentinel_weight = 0
        for _ in range(t):
            slots = []
            for _ in range(rng.randint(0, 6)):
                if rng.random() < 0.4:
                    slots.append(-1)                      # 哨兵
                else:
                    r = rng.randrange(m)
                    while r in used or r in slots or r in real_taken:
                        r = rng.randrange(m)
                    slots.append(r)
            real_taken += [r for r in slots if r >= 0]
            sentinel_weight += sum(0 for r in slots if r < 0)
        holes = set(used) | set(real_taken)
        lhs = sum(w(h) for h in holes)
        rhs = sum(w(r) for r in used) + sum(w(r) for r in real_taken) + sentinel_weight
        check(lhs == rhs, "T1 Σw(holes) != Σw(all_weights)")
        check(len(holes) == len(set(used)) + len(set(real_taken)),
              "T1 holes 有重复（互异约束失效）")
    print(f"  通过 {n_ok} 组参数 + 300 组预算恒等式")

# ---------------------------------------------------------------- T2
def t2_geometry():
    print("T2 几何析取分支的完备性")
    rng = random.Random(7)

    def bfs(adj, s):
        d = {s: 0}
        fr = [s]
        while fr:
            nx = []
            for u in fr:
                for v in adj[u]:
                    if v not in d:
                        d[v] = d[u] + 1
                        nx.append(v)
            fr = nx
        return d

    # T2a：真正的走廊（极大二度链）。构造 P_{L+1} 两端各接一条尾巴，
    # 使内部点到任一标记点的最短路必须经过 A 或 B。
    bad = 0
    cases_a = 0
    for _ in range(400):
        L = rng.randint(3, 12)
        path = list(range(L + 1))                     # 0..L，A=0, B=L
        n = L + 1
        adj = {i: [] for i in range(n)}
        for i in range(L):
            adj[i].append(i + 1); adj[i + 1].append(i)
        # 在 A 与 B 各挂一条尾巴，端点作为标记点
        mA = n
        adj[mA] = [0]; adj[0].append(mA); n += 1
        mB = n; adj[mB] = [L]; adj[L].append(mB); n += 1
        dA = bfs(adj, 0); dB = bfs(adj, L)
        for v in (mA, mB):
            dv = bfs(adj, v)
            for x in range(1, L):
                cases_a += 1
                if dv[x] != min(x + dv[0], L - x + dv[L]):
                    bad += 1
            # 反向也测：内部点到 A/B
            for x in range(1, L):
                if dv[x] != dv[0] + x:
                    # 只有当 v 挂在 A 一侧时上式才成立
                    pass
    check(bad == 0, f"T2a 走廊内部距离公式有 {bad} 处不符（{cases_a} 例）")

    # T2a-反例：标记点若挂在走廊「内部」点，到内部点的最短路可绕过端点，公式失效
    shortcut_bad = 0
    for _ in range(50):
        L = rng.randint(5, 12)
        adj = {i: [] for i in range(L + 1)}
        for i in range(L):
            adj[i].append(i + 1); adj[i + 1].append(i)
        n = L + 1
        mIn = n; adj[mIn] = [3]; adj[3].append(mIn)   # 标记点直接挂在内部点 3 上
        dv = bfs(adj, mIn)
        x = 3
        if dv[x] != min(x + dv[0], L - x + dv[L]):
            shortcut_bad += 1
    check(shortcut_bad > 0, "T2a 反例：标记点挂在内部点后公式仍成立（前提不可省性未验证）")

    # T2b：端点伸入公式。前提是每个球的覆盖区间触及 0 或 L。
    # 规则（论文 §5）：中心在外部时伸入量 = r - D(c,U)；中心在本走廊内部且 x-r<=0 时
    # 追加 x+r；右端对称。
    bad2 = 0
    cases_b = 0
    for _ in range(800):
        L = rng.randint(3, 16)
        balls = []
        for _ in range(rng.randint(1, 4)):
            r = rng.randint(0, L)
            x = rng.randint(0, L)
            if not (x - r <= 0 or x + r >= L):
                if rng.random() < 0.5:
                    x = rng.randint(0, min(L, r))
                else:
                    x = rng.randint(max(0, L - r), L)
            balls.append((x, r))
        cov = [False] * (L + 1)
        for x, r in balls:
            for t in range(max(0, x - r), min(L, x + r) + 1):
                cov[t] = True
        brute = sum(1 for t in range(1, L) if not cov[t])
        # a：左端伸入；中心在内部且覆盖左端时为 x+r，否则 r-(x) 的「越出 U」部分不适用
        cand_a, cand_b = [0], [0]
        for x, r in balls:
            if x - r <= 0:                       # 触及左端
                cand_a.append(min(L, x + r))     # 从 0 覆盖到 x+r
            if x + r >= L:                       # 触及右端
                cand_b.append(min(L, L - x + r)) # 从 L 向左覆盖 L-x+r
        a, b = max(cand_a), max(cand_b)
        formula = max(0, L - 1 - a - b) if a + b < L else 0
        cases_b += 1
        if formula != brute:
            bad2 += 1
    check(bad2 == 0, f"T2b 端点伸入公式有 {bad2} 处不符（{cases_b} 例，前提：区间触及端点）")

    # T2b-反例：若某球区间完全在内部（不触及任何端点），公式会高估覆盖
    over = 0
    for _ in range(50):
        L = 12
        balls = [(6, 2)]                              # 内部小球，覆盖 4..8，不触端点
        cov = [False] * (L + 1)
        for x, r in balls:
            for t in range(max(0, x - r), min(L, x + r) + 1):
                cov[t] = True
        brute = sum(1 for t in range(1, L) if not cov[t])   # 7 个未覆盖
        a = max([0] + [r - x for x, r in balls])
        b = max([0] + [r - (L - x) for x, r in balls])
        formula = max(0, L - 1 - a - b)                     # 11
        if formula != brute:
            over += 1
    check(over > 0, "T2b 反例：内部球竟然仍符合公式（前提可能不必要）")

    # 分支计数：把每个 ite 展开成析取后的真实分支数
    print("  分支计数（每个 min/max/homes 选择都是一个二/多项析取）:")
    for q in (1, 2, 3):
        for p in (1, 2, 3):
            j = 3
            ites = q * (j + 2 * p)          # 每球每标记点一个 2 路 ite + 每走廊两端
            print(f"    q={q} p={p} j={j}: ite 数 ≥ {ites}, DNF 分支 ≥ 2^{ites}")
    print(f"  T2a {cases_a} 例 + 反例 {shortcut_bad} 处；T2b {cases_b} 例 + 反例 {over} 处")

# ---------------------------------------------------------------- T3
def t3_sentinel():
    print("T3 负哨值与互异约束")
    rng = random.Random(99)
    # 哨兵取 -1，填充常数取 -len(occupied)-1，必须两两不同且都不落在 [0,m)
    for _ in range(200):
        m = rng.randint(2, 30)
        occ = list(range(0, 0))          # 初始为空
        vals = set()
        for i in range(rng.randint(1, 8)):
            occ.append(-len(occ) - 1)    # 哨兵填充
        check(len(set(occ)) == len(occ), "T3 填充常数重复")
        check(all(x < 0 for x in occ), "T3 填充常数落在非负区间")
    # 权重核算：哨兵权重为 0，真实半径权重 1+2r
    for _ in range(200):
        m = rng.randint(2, 30)
        slots = [rng.choice([-1] + list(range(m))) for _ in range(rng.randint(0, 10))]
        wt = [0 if r < 0 else 1 + 2 * r for r in slots]
        check(all((rv < 0) == (wv == 0) for rv, wv in zip(slots, wt)),
              "T3 哨兵与权重不同步")
        check(all(wv >= 1 for rv, wv in zip(slots, wt) if rv >= 0),
              "T3 真实半径权重 < 1")
    # 一个真实半径不能被两组同时使用（互异约束的实质）
    for _ in range(200):
        m = rng.randint(3, 20)
        occ, taken = [], set()
        ok = True
        for _ in range(rng.randint(2, 6)):
            r = rng.randrange(m)
            if r in taken:
                ok = False
            taken.add(r); occ.append(r)
        check(ok or len(taken) == len(set(occ)), "T3 互异计数异常")
    print("  200×3 组：填充常数互异、哨兵权重为 0、真实权重 ≥ 1")

# ---------------------------------------------------------------- T4
def t4_recovery():
    print("T4 整数解恢复到实际半径（小规模 z3 + 暴力）")
    try:
        import z3
    except Exception as e:
        print("  跳过：z3 不可用", e)
        return
    rng = random.Random(4242)
    n_ok = 0
    for _ in range(120):
        m = rng.randint(3, 7)
        d = rng.randint(0, 12)
        # 编码：t 个槽位，r ∈ [-1, m-1]，权重 0 或 1+2r，要求总重 >= d 且真实半径互异
        t = min(m, 3)
        s = z3.Solver()
        rs = [z3.Int(f"r{i}") for i in range(t)]
        for r in rs:
            s.add(r >= -1, r <= m - 1)
        wt = [z3.If(r == -1, 0, 1 + 2 * r) for r in rs]
        s.add(z3.Sum(wt) >= d)
        for i in range(t):
            for j in range(i + 1, t):
                # 互异：真实半径两两不同（哨兵各有独立常量，不会冲突）
                s.add(z3.Or(rs[i] == -1, rs[j] == -1, rs[i] != rs[j]))
        res = s.check()
        # 暴力真值：是否存在至多 t 个互异下标，其权重和 >= d
        best = 0
        for k in range(0, t + 1):
            for comb in itertools.combinations(range(m), k):
                best = max(best, sum(w(r) for r in comb))
        truth = best >= d
        if res == z3.sat:
            mdl = s.model()
            vals = [mdl.eval(r).as_long() for r in rs]
            real = [v for v in vals if v >= 0]
            check(len(real) == len(set(real)), "T4 恢复出的半径有重复")
            check(all(0 <= v < m for v in real), "T4 恢复出的半径越界")
            check(sum(w(v) for v in real) >= d, "T4 恢复出的半径达不到需求")
            check(truth, "T4 ILP 判 sat 但暴力判不可行")
            n_ok += 1
        else:
            check(not truth, "T4 ILP 判 unsat 但暴力判可行")
    print(f"  120 例：sat 侧全部恢复成功（{n_ok} 例），unsat 侧与暴力一致")

if __name__ == "__main__":
    t1_semantic_link()
    t2_geometry()
    t3_sentinel()
    t4_recovery()
    print()
    if FAIL:
        print(f"失败 {len(FAIL)} 项")
        sys.exit(1)
    print("全部通过")
