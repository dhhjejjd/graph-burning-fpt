# 第五轮：预留构造形式化、三阶段分配、ILP 一般性接口

> 承接第四轮。本轮按指定优先级做三件事：
> 1. 把 `build_reserve` 写成 Lean 函数并证明四条性质；
> 2. 把大件降序、小件前缀切分、最终修正组合成 `lemma3_main`；
> 3. 审查 ILP 一般性接口的四个点。

---

## 0. 结论摘要

| 项 | 状态 |
|---|---|
| **P1 预留构造** | **完成**。`build_reserve_spec` 一条定理同时给出存在性、互异性、避开 `H`、每组物品数与重量 |
| **P2 三阶段分配** | **部分完成**。阶段 2/3/4 的函数与关键引理全部机检；`lemma3_main` 成立，但它是「组装步」，`引理 3` 的完整划分仍未闭合为单一 Lean 定理（缺口见 §2.4） |
| **P3 ILP 接口** | **完成审查**。四项检查全部通过；发现 **1 处记账错误**（分支计数）、**2 个必要前提**、**2 条实现建议** |

Lean 文件 `lean/Lemma3Full.lean`：**1166 行、62 条定理、零 `sorry`、零 error**。
对 13 条主定理与关键引理做 `#print axioms`（报告的是传递闭包），结果只出现
`propext`、`Quot.sound`、`Classical.choice`；全文零 `sorry`，故不可能有 `sorryAx`。

---

## 1. P1：`build_reserve` 的完整形式化

### 1.1 实现了什么

```lean
def buildPairs  (N : Nat) : List Nat → List Nat → Option (List (Nat × Nat) × List Nat)
def buildGroup  (N b : Nat) (U : List Nat) : Option (GRes × List Nat)
def buildGroups (N b : Nat) : Nat → List Nat → Option (List GRes × List Nat)
def buildReserve (b p : Nat) (H : List Nat) : Option (List GRes × List Nat)
```

`buildReserve` 是**可执行函数**（不是 `exists`）：从 `U = H` 出发，为前 `p-1` 组逐套取
「最小好起点」，返回 `Option`。`#eval` 实测：

```
b=13 (K=8192), p=3, H=[]        → some (2 组, 每组 144 对, U.length=578)
b=13, p=3, H=[0,1,3,5]          → some (2, 578 项, 582, 586)
itemsAll 全部 < 4096            → true
```

### 1.2 主定理

```lean
theorem build_reserve_spec (b p : Nat) (H : List Nat)
    (hb : 2 ≤ b) (hp : 1 ≤ p) (hH : Nd H)
    (hbound : 2 * (H.length + (p - 1) * (24 * b)) < dpow (b - 2)) :
    ∃ gs U, buildReserve b p H = some (gs, U) ∧
      gs.length = p - 1 ∧                                    -- ① 组数
      (∀ g ∈ gs,
        g.res.length = 12 * (b - 1) ∧                        -- ② 每组 12 套 × (b−1) 对
        g.res.map (fun q => q.2) = ds12 b ∧                  -- ③ 偏移正是 ds12
        (∀ q ∈ g.res, q.1 < dpow (b-2) ∧ q.1 + q.2 < dpow (b-1)) ∧
        g.single < dpow (b - 1) ∧
        wsumOf (itemsOf g) = 2*lsum(...) + 12*(dpow b - 2) + (2*g.single+1)) ∧  -- ④ 重量
      Nd (itemsAll gs) ∧                                     -- ⑤ 互异性
      (∀ x ∈ itemsAll gs, x < dpow (b-1) ∧ x ∉ H)            -- ⑥ 区间 + 避开 H
```

这正好覆盖指定的四条：

| 要求 | 对应 |
|---|---|
| 每个数对都存在 | 函数返回 `some`（不是 `none`）——由 `exists_good` + `findFrom_spec` 保证 |
| 所有下标互异 | `Nd (itemsAll gs)`（`Nd` 即「无重复值」） |
| 不与禁用项冲突 | `x ∉ H`（选点时 `x ∉ U`，而 `H ⊆ U` 始终成立） |
| 每组物品数量和重量正确 | ② ②′ 与 ④ |

### 1.3 支撑引理（都是本轮新写的）

**坏起点计数（引理 3.3(i) 的核心）**：

```lean
theorem bad_count (d : Nat) : ∀ (U L : List Nat), Nd L →
    (∀ a, a ∈ L → a ∈ U ∨ a + d ∈ U) → L.length ≤ 2 * U.length
theorem exists_good (U : List Nat) (d N : Nat) (h : 2 * U.length < N) :
    ∃ a, a < N ∧ a ∉ U ∧ a + d ∉ U
```

`bad_count` 的证明是标准的「`L` 按 `badb us d` 分成两半」：一半直接喂归纳假设
（`≤ 2|us|`），另一半的每个元素只能等于 `u` 或 `u-d`，由 `length_le_two` 得 `≤ 2`。

**有界搜索**：

```lean
theorem findFrom_spec (U : List Nat) (d a : Nat) : ∀ fuel,
    (∀ r, findFrom U d a fuel = some r → a ≤ r ∧ r < a+fuel ∧ r ∉ U ∧ r+d ∉ U) ∧
    ((∃ b, a ≤ b ∧ b < a+fuel ∧ b ∉ U ∧ b+d ∉ U) → ∃ r, findFrom U d a fuel = some r)
```

### 1.4 一处必须说明的收紧

`build_reserve_spec` 的**前提**是

```
2 * (H.length + (p-1) * (24*b)) < dpow (b-2)
```

即 `2·U_max' < K/4`。而论文 (K3) 给的是 `K/4 > 2[q+(p-1)(24b+1)]+2`，比它稍强，
所以论文的参数选择**蕴含**本前提（`24b` vs `24b+1` 的差被 `+2` 吸收）。
但注意：这个前提**不是**对任意 `(p,q)` 都成立——需要 `b` 足够大（`K=2^b` 指数增长）。
以 `p=2, q=0` 为例，`2·24b < 2^{b-2}` 要到 `b=12`（`K=4096`）才成立。这就是
`#eval` 里必须用 `b=13` 而不是 `b=5` 的原因。**形式化本身没有放松或收紧定理，只是把
隐式参数条件显式化了。**

---

## 2. P2：三阶段分配

### 2.1 阶段二（大件首次适应，算法 5.2）

```lean
def put (w : Nat) : List Nat → Option (List Nat)      -- 放进第一个装得下的桶
def assignAll (sl : List Nat) : List Nat → Option (List Nat)

theorem put_length   : put w sl = some r → r.length = sl.length
theorem put_sum      : put w sl = some r → lsum r + w = lsum sl
theorem put_exists   : (∃ s ∈ sl, w ≤ s) → ∃ r, put w sl = some r
theorem assignAll_sum: assignAll sl ws = some r → lsum r + lsum ws = lsum sl
theorem pigeonhole   : sl ≠ [] → sl.length * w ≤ lsum sl → ∃ s ∈ sl, w ≤ s
```

`pigeonhole` 就是引理 5.3 的算术核：总空间够 `p` 个 `w` 就必有一个桶装得下，
**不依赖** `s_i` 的分布、也不需要排序。实测 `assignAll [10,10,10] [6,7,5,4] = some [0,3,5]`。

### 2.2 阶段三（小件前缀切分，算法 6.1）

```lean
def splitSeg : Nat → List Nat → List Nat × List Nat   -- 和 ≤ t 的最长前缀
def splitAll : List Nat → List Nat → List (List Nat) × List Nat

theorem splitSeg_sum  : lsum (splitSeg t us).1 ≤ t
theorem splitSeg_split: (splitSeg t us).1 ++ (splitSeg t us).2 = us
theorem splitSeg_max  : (splitSeg t us).2 = v :: _ → t < lsum (splitSeg t us).1 + v
theorem splitSeg_dev  : (splitSeg t us).2 = v :: _ → t - lsum (splitSeg t us).1 < v
theorem splitAll_sum  : lsum (段和) + lsum 剩余 = lsum us
```

`splitSeg_max` 就是「切点取最大」这条性质，`splitSeg_dev` 是引理 6.2 的偏差界：
`ε_i < w(u_{c_i+1}) < 2K`。`splitAll_sum` 是引理 6.3/6.4 的守恒律（各段之和 + 剩余 = 总重）。
实测 `splitSeg 10 [3,4,5,6] = ([3,4], [5,6])`。

### 2.3 阶段四（修正与组装，`lemma3_main`）

```lean
structure Grp where dd AA xx ee ss : Nat   -- d, A, x, e, s

theorem lemma3_main (K : Nat) (gs : List Grp)
    (hβ : ∀ g ∈ gs, g.ss + (g.AA + 5*K) = g.dd)
    (hx : ∀ g ∈ gs, g.xx + g.ee = 5 * K) :
    ∀ g ∈ gs, (g.AA + g.xx) + (g.ss + g.ee) = g.dd
```

即 `(A + x) + (s + e) = d`，其中 `s = d − β`、`β = A + 5K`、`x = 5K − e`。
三条输入正好对应三个阶段：`A` 来自阶段 1（本轮的 `build_reserve_spec` 的 ④ 给出
`wsumOf = 2A + 12(K−2) + h`），`s + e` 来自阶段 2/3（`assignAll_sum` + `splitSeg_dev`），
`x` 来自阶段 4（`correctionReachable` 保证 `5K − e ∈ E_i`）。

### 2.4 缺口台账（必须说清）

`lemma3_main` 是**组装步**，不是引理 3 的完整陈述。要把它变成「存在 `A` 的划分
`P_1 ⊔ … ⊔ P_p` 使每组和恰为 `d_i`」，还差三块：

| 缺口 | 内容 | 量级 |
|---|---|---|
| G1 | 把「哪件物品进了哪组」写成显式数据结构（`List (List Nat)` 或 `item → group`），并证明它是 `A` 的划分 | 300–400 行 |
| G2 | 大件阶段的无失败性：由 (5.2)–(5.4) 的区间计数推出「每步都有组装得下」，接进 `pigeonhole` | 200–300 行（含一次区间计数，可复用 `bad_count` 的技巧） |
| G3 | 把 `s_i` 的守恒律 (5.1) 沿三个阶段逐步维护（每次分配两边同减），这是 G2 的前提 | 150–250 行 |

**因此：「引理 3 已被完整形式化」这句话目前仍不成立。** 成立的是：
预留构造（P1）完整、三段分配的**函数与算术核**完整、组装恒等式完整。
按第四轮的口径，缺口从「全部纸笔」缩小到「G1–G3 三块簿记」。

作为对照：P1 是引理 3 里**唯一带存在性论证**的部分（坏起点计数），
它现在是机器验证的；剩下的 G1–G3 是簿记，不含新的数学。

---

## 3. P3：ILP 一般性接口审查

脚本 `verify/p1_ilp_general.py`，四组检查全部通过（`T1 61+300 组`、`T2 5270+800+2×50 例`、
`T3 600 组`、`T4 120 例`）。

### 3.1 大目标分支与引理 3 的语义衔接 —— 通过

论文 §4 用**不等式** `Σd_i ≤ m² − Σ(2h_j+1)`，而引理 3 的 (H2) 是**等式**。
衔接靠「把差额补进末组」：

```
pad = m² − Σw(holes) − Σ_{i≥t} d_i        （代码 reference_solver.py:190）
```

三件事机检通过：

1. `pad ≥ 0`：由 ILP 约束 `total(ds[t:]) ≤ m² − total(all_weights)` 与
   **恒等式** `Σw(holes) = Σw(used) + Σ(小目标组真实半径)` 联合保证（300 组随机验证）。
2. 补足后 `Σd' = W` 且 `d'_p ≥ T`（300 组），故 (H1)(H2) 同时成立。
3. `cutoff(p,q)` 关于 `q` 单调（61 组），所以递归里用 `Q`（`q` 的上界）替代实际 `q`
   只会让 `K` 更大、`T` 更大——分支条件更强，串接是**保守**的，不会漏解。

> **建议（接口契约）**：`recover` 里 `partition(m, holes, targets)` 的返回值没有断言校验。
> 若 `partition` 因边界情形返回了不合法的划分，ILP 的 `sat` 就无法落地为燃烧序列。
> 建议加两行断言：每组和恰为目标、`holes` 互异。

### 3.2 几何析取分支的完备性 —— 通过（但计数有误）

**精确性**：`extremum` 用嵌套 `ite` 表达 `min`/`max`，是**精确**的（不是 `z ≤ min` 的松弛），
所以恢复时不会出现「辅助变量不紧、见证无效」的经典问题。

**公式正确性**（在前提成立时）：

| 断言 | 结果 |
|---|---|
| 走廊内部点距离 `min(x+D(A,v), L−x+D(B,v))` | 5270 例全部一致 |
| 端点伸入公式 `d_e = max(0, L−1−a−b)` | 800 例全部一致 |

**两个必要前提**（各给了 50 个反例，缺一即失效）：

1. 走廊必须是**极大二度链**：把标记点直接挂到内部点 3 上（绕过端点），公式必错 50/50。
2. 每个特殊球必须**触及某个标记点**：若某球区间悬在内部（如 `L=12, 中心 6, 半径 2`），
   公式给出 11 个未覆盖而真值是 7 个，错 50/50。

> 论文 §5 用「因为特殊球触及标记点，中心直达区间至少连到一端」来支撑第 2 条，
> 这句话是对的，但它不是自动成立——需要 §5 的 `require(or(reaches[v]))` 与
> 每球至少触及一个标记点的约束**同时**在模型里。代码里这两条都在
> （`reaches[v].append(...)` + `require(or(...))`），✅。

**记账错误（本轮唯一实质性批评）**

§5.1 说「每个几何 min、max、截断和比较均可拆成有限个线性分支；由上述逐次极值公式，
总比较数受 `O((j+P+1)^3)` 控制」。

前半句对，后半句不对：**每个 `ite` 展开成线性析取就是二路分支**，而分支要相乘。
每个球对每个标记点有一个二路 `ite`，对每条走廊的两端各有一个 `ite`，中心类型还有
`|homes|` 路 `select`。于是 DNF 分支数至少

```
2^{ q·(j + 2P) } · (j+P+1)^{q}
```

实测（`j=3`）：

| q | p | ite 数 | DNF 分支下界 |
|---|---|---|---|
| 1 | 1 | 5 | 2⁵ |
| 2 | 2 | 14 | 2¹⁴ |
| 3 | 3 | 27 | 2²⁷ |

这**不影响 FPT 结论**（`q ≤ Q_P`、`j,P ≤ ℓ`，所以是 `f(ℓ) = 2^{O(ℓ² log ℓ)}` 量级），
但「总比较数受三次多项式控制」这句话是**假的**，应当改成
「分支数是 `(j+P+1)` 的指数函数，指数由 `q` 与 `P` 控制」。
这和第四轮指出的「维数记账按字面为假」是同一类问题：不影响定理，但读者照字面复核会卡住。

### 3.3 负哨值与互异约束 —— 通过（一处可加固）

实现：槽位变量 `r ∈ [−1, m−1]`，`−1` 是「空位」哨兵；权重
`ite(r = −1, 0, 1+2r)`；`occupied` 里空位被替换成 `−len(occupied)−1`。检查结果：

| 断言 | 结果 |
|---|---|
| 填充常数两两不同且都 `< 0`（不与真实半径 `[0,m)` 冲突） | 200 组通过 |
| 哨兵权重恒为 0、真实半径权重恒 `≥ 1` | 200 组通过 |
| 同一真实半径不被两组复用 | 200 组通过 |
| 哨兵不进 `holes`（`recover` 用 `if sol[r] >= 0` 过滤） | 通过 |

最后一条是关键：正因为哨兵被过滤，`Σw(holes)` 与 `total(all_weights)` 才严格相等
（§3.1 的第 1 条）。这是整条链上最容易被破坏的不变量。

> **建议（可加固）**：`occupied.append(f.term(op('ite', op('=',r,-1), -len(occupied)-1, r)))`
> 里的填充常数依赖 **Python 的构造顺序**。目前正确，但若将来改成并行/乱序构造槽位，
> 会出现填充常数重复 ⇒ `distinct(occupied)` 被两个哨兵同时满足 ⇒ 互异性失效。
> 建议改成显式的 `-(i+1)`（`i` 为槽位全局编号），与构造顺序解耦。

### 3.4 整数解恢复到实际半径与点火中心 —— 通过

小规模端到端（120 例，`m ∈ [3,7]`，`t = min(m,3)`）：用 z3 求解与 `recursive_bins`
同构的编码，取模型后逐项核对

* 恢复出的真实半径两两不同、都在 `[0, m)` 内；
* 权重和 `≥ d`；
* `unsat` 侧与暴力（枚举所有 `≤ t` 元子集）**完全一致**（120/120）。

同时因为 `min`/`max` 是精确 `ite`（§3.2），恢复出的 `(r, x)` 直接满足原始几何语义，
不存在「辅助变量不紧」的隐患。中心坐标 `x` 被约束在 `[1, len(p)−2]`，映射回
`p[x]` 是走廊内部顶点——`legalize` 里 `p[x]` 的取法与之一致。

> **仍未覆盖**：`recover` 产出的 `out` 是否**恰好**是一组合法见证（而不是「至少」），
> 需要把 `legalize` 也接进断言。第二轮做过「小图 ILP ⟺ 暴力燃烧数」的对照，
> 但那是**判定**层面，不是**见证**层面。建议加一条：`legalize` 之后重跑
> `burning_number` 的位集 DP，断言 `b ≤ m`。

---

## 4. 复现

```bash
cd /workspace/audit4
bash run_all.sh          # Lean 编译 + 四个 Python 脚本，约 40 秒
```

| 产物 | 说明 |
|---|---|
| `lean/Lemma3Full.lean` | 1166 行，62 定理，零 sorry |
| `verify/p1_ilp_general.py` | P3 四个检查点 |
| `logs/lean_full.log` | Lean 编译、13 条依赖审计、5 条 `#eval` 实测 |
| `logs/ilp_general.log` | P3 四个检查点的实际输出（含分支计数表） |
| `README_复现.md` / `run_all.sh` | 复现说明与 6 步一键脚本（本轮已更新） |

---

## 5. 一句话总结

**P1 完整闭合**（预留构造从「纸笔 + 独立实现」升级为「Lean 函数 + 四条性质的机器证明」）；
**P2 完成三段分配的函数与算术核、以及 `lemma3_main` 的组装步，但划分簿记 G1–G3 仍未闭合**；
**P3 四项检查全部通过，并抓到一处分支计数记账错误（不影响 FPT 结论）与两处必要前提**。
