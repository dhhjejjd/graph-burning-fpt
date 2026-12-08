# 图燃烧第 28 轮：可核验的整数界传播与首批非平凡最优证书

上一轮的精确求解器逐点搜索有限整数盒，正确但很慢。这一轮改为**先传播整数界，再按收紧后的区间分支**。传播推出的每条界都能编译成旧证书格式里的线性组合和整数取整；原图检查器不必信任传播程序，也不用改规则。本轮核验了五点路径 \(P_5\) 和五点环 \(C_5\) 的三轮最优证书。

## 1. 一次界传播为何正确

设一条已满足的整数行是 \(\sum_i a_i x_i\le b\)，当前列域为 \([l_i,u_i]\)。先合并同列系数并删掉零项。要消去 \(i\ne j\)，若 \(a_i>0\)，使用已核验的下界行 \(-x_i\le-l_i\)，乘 \(a_i\)；若 \(a_i<0\)，使用已核验的上界行 \(x_i\le u_i\)，乘 \(-a_i\)。乘数都非负。记 \(m_i=l_i\)（正系数）或 \(u_i\)（负系数），相加得
\[
a_j x_j\le c=b-\sum_{i\ne j}a_i m_i .
\]
对于 \(a_j\ne0\)，除以 \(|a_j|\) 并只对右端向下取整：正系数得 \(x_j\le\lfloor c/|a_j|\rfloor\)，负系数得 \(x_j\ge-\lfloor c/|a_j|\rfloor\)。负数除法不能向零截断。消去所有列后若右端为负，即得矛盾。

Lean 中，`dot_compact` 证明稀疏合并不改变行的值；`cancelling_spec` 证明编出来的实际行号及乘数产生上述消元；`round_mono_exact`、`propose_exact` 证明旧检查器的实际取整函数生成预期单列界，而非另行假设输出等于公式。`proposeClose_checked` 对应不必再分支的矛盾。使用的界必须由实际约束行推出，不能在状态里自报数字。

## 2. 从一步到完整可执行求解

`evolve_verified` 证明每次新增约束放在表首时，原有效行号正确平移，新界指向真实新行。`replayHints_sound` 证明加入整条有效推导仍是同一可行集合。

对当前域定义
\[
\mu=\sum_i\max(0,u_i-l_i+1).
\]
每次只接收严格收紧的有效界。所以只要原盒一致，成功的一步使 \(\mu\) 严格下降，即使该步让某列上下界交叉也成立。`propagate_valid` 证明以 \(\mu+1\) 为燃料的传播不会耗尽。若停止但未发现矛盾，`stalled_original_bounds` 证明相对于当前界，**每条原始行的最小可能左端不超右端，且没有按这条规则还能严格收紧的单列界**。这不是可行结论：\(x+y=1,\ x=y\) 在初始盒 \([0,1]^2\) 上可以停住，但无整数解。本包对这点给出形式反例，并检验继续分支后能得到反证。

分支取整数中点，两侧分别加入 \(x_j\le k\) 与 \(x_j\ge k+1\)，两个子盒的 \(\mu\) 都小于父盒。若没有未固定的列，固定点规则保证唯一赋值能通过全部行；若发现矛盾，则把实际传播链包在分支证书前。每个节点都先传播。`tryTree_valid` 证明返回的正模型或反证能通过原检查器；`solveBoxBranch_finishes` 证明对合法的带盒整数系统，用初始 \(\mu+1\) 深度必有返回。代码保留上一轮参考回退，定理表明不必触发。`RefuteDecide` 已改用此运行路径，原图全局最优性定理随之重新核验。以上是对实际程序的全称证明，不是用小图枚举来验证一个猜想。 另外，`solveBoxBranch_refutation_depth` 和 `solveBoxBranch_refutation_nodes` 证明：若带盒求解返回反证，它的树深至多为 \(\mu_{\rm initial}+1\)，节点数严格小于 \(2^{\mu_{\rm initial}+1}\)。这个界只计结点，不是字节数或位时间界。

## 3. 原图复核与边界

| 原图 | 可行序列长度 | 被否证的预算 | 实际重放的整数情形 | 证书规模 |
|---|---:|---:|---:|---|
| 五点路径 \(P_5\) | 3 | 2 | 26 | 29,063 个取整、1,587 个二分、855,798 字节 |
| 五点环 \(C_5\) | 3 | 2 | 6 | 2,766 个取整、124 个二分、84,839 字节 |
| 单点原图 | 1 | 0 | 2 | 由纯 Lean 参考优化器直接算出，并由独立检查器重放 |

路径和环的证书候选由 Python 做整数界传播，停住时可用 SciPy/HiGHS 提建议。浮点结果既不是证据，也不决定真假；乘子须重建为精确整数并算过消元，最终由 Lean 对从**原图重建**的所有真实矩阵独立重放。候选生成器还按依赖倒着删去无用推导；这一步不受信任，删错由重放拒绝。路径束最大深度 479，环束为 253。 在已导出矩阵上，路径候选生成器实测约 26 秒，逐字节复现了随包证书；这个数字不包括导出矩阵和 Lean 重放。另有负取整、重复列、分数固定点与零除数变异用例。

这些是已知简单图的燃烧数，不是新极值定理。实验推进在于：上一轮的五点路径返回 UNKNOWN，本轮终于在同一原图管线上生成并验收了三轮最优证书；上一轮纯 Lean 单点优化在给定限时未完成，本轮已经通过。不能据此推断大图速度，也不能推断证书总是短的。

## 4. 复核

包内 `verify_lean.sh` 使用 Lean 4.33.1 和对应 Mathlib。两份附带证书的复核不需要外部求解器：

~~~sh
lake env lean --run "$DIR/RefuteCli.lean" box-optimal 512 \
  "$DIR/raw_named_example_graph.json" "$DIR/raw_named_example_firing.json" \
  "$DIR/path_five_optimal_box_bundle.json"

lake env lean --run "$DIR/RefuteCli.lean" box-optimal 512 \
  "$DIR/raw_cycle_five_graph.json" "$DIR/raw_cycle_five_firing.json" \
  "$DIR/raw_cycle_five_bundle.json"
~~~

若要从头生成路径证书，用 `RefuteCli.lean box-lower RAW SEQUENCE` 导出矩阵，再运行 `python3 "$DIR/propose_propagation.py" matrices.json regenerated.json 50000`，最后用 `box-optimal` 检查。纯 Lean 的原图参考优化与验收仍用 `RefuteExactCli.lean optimal RAW` 和 `verify RAW RESULT`。

## 5. 归属及未完成部分

已有 [Borst–Eifler–Gleixner 的精确 MIP 可认证传播](https://arxiv.org/abs/2403.13567) 和 [LeanVIPR 的一般 VIPR 核验](https://hocdot.github.io/assets/papers/song2026leanvipr.pdf)。图燃烧的精确整数求解已有 [Pereira 等的行生成算法](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2024.94)。本轮增量是把具体图燃烧模型的**界传播、有限下降、原证书兼容、原图最优性**接到同一条 Lean 证明链，并在路径与环上真实重放，不主张首创传播规则、通用核验、燃烧数值或运行时间结果。

尚未完成：端到端的高效位复杂度与短证书界、大图上的实际性能，以及二进制压缩图不枚举半径的恢复。势能 \(\mu\) 是区间里整数点个数的和，不等于数值的二进制编码长度，不能把它冒充多项式时间界。
