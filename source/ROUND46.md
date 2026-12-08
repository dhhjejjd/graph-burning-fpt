# 图燃烧第 46 轮：自动整数窗口、递归降维与完整最优性证书

本轮的主结论是一个可执行的充要判据，而不是有限样例上的推断。给定列索引合法、且有理松弛有界的整数矩阵，新的降维程序返回反证，当且仅当原矩阵没有整数解。图燃烧矩阵的有理有界性由矩阵里的显式箱约束推出，不是额外输入。该程序已经接到原始图 JSON 的最优求解：原始输入无需提供最优轮数、分割法向量、窗口端点或下界证书；输出的上界方案和下界证明可以交给原有核验器独立复核。

## 1. 给定方向，求最紧的整数窗口

令 \(P=\{x\in\mathbb Q^d:Ax\le b\}\)，给定整数方向 \(a\)。加一列 \(t\)，用两条不等式令 \(t=a\cdot x\)，消去原列。剩下的每行是 \(c_it\le d_i\)。其中 \(c_i=0\) 时必须核对 \(0\le d_i\)；\(c_i<0\) 给出下界，\(c_i>0\) 给出上界。下界取最大，上界取最小。缺失端点表示该侧无界，不表示系统不可行。精确消元的反向定理证明：满足标量约束的每个有理数确实能扩充成原矩阵的有理解，因此闭的有限端点不是仅供参考的界，而是可达的极值。

若非空投影为 \([L,U]\)，可容纳的整数层恰为
$$
[\lceil L\rceil,\lfloor U\rfloor]\cap\mathbb Z,
\qquad
s=\max(0,\lfloor U\rfloor-\lceil L\rceil+1).
$$
如果整数层非空，任何覆盖这些层的连续整数窗口都必须包含两个报出的端点。层数 \(s\le\lfloor U-L\rfloor+1\)。所有原有理解都严格高于 \(\lceil L\rceil-1\)，并严格低于 \(\lfloor U\rfloor+1\)。所以两侧尾支都能各自给出一份有理不可行证书。若有理投影非空但没有整数层，两个取整端点恰好相差一，只需一次分割；若投影本身空，直接给有理不可行证书。负数按数学上的向上和向下取整，不使用向零截断。

对应 Lean：`directionBand_exact`、`RationalBand.empty_exact`、`directionBand_levels`、`band_tails`、`tight_level_interval`、`count_le_width`。

## 2. 自动递归为什么总能返回正确答案

窗口的每一层固定 \(a\cdot x=k\)。对本原方向（坐标最大公因数为 1），上一轮的整数坐标变换把这一层和一个少一列的矩阵对应起来。本轮证明两个必要的全局连接：

1. `complete_band_model_iff`：原整数矩阵有解，当且仅当某个窗口子矩阵有解。证明按窗口层数归纳，核对右支的历史守卫，没有把不同层交给同一个无约束子矩阵。
2. `child_rational_recovers` 与 `child_bounded`：任意有理子解都能写回父系统。对每个子坐标，把整数变换的具体线性式延拓到有理点，并在标准基上证明系数相同。若父坐标满足 \(|x_i|\le B\)，子坐标满足 \(|y_j|\le B\sum_i|c_{ji}|\)。因此子有理松弛仍有界，下一轮仍可取得有限窗口，或者直接证明有理不可行。证明不要求父多面体满维或有内点。

`proveDim` 按列数做结构递归。零列时，有理可行和空整数向量可行完全等价。归纳步中，若原矩阵无整数解，窗口中所有子矩阵都无整数解；归纳假设给每层证书，再用第 45 轮的证明回写机制，加上左右尾支构造原矩阵的反证。反过来，无论输入是否有界，凡程序返回的证明都通过 `checkNumbered`，从而排除整数解。完整结论见 `dimensionalProof_exact`。另有带窗口层数上限的 `autoBand`；超出层数只返回“未生成证明”，不把失败误报为不可行。这个上限不约束有理消元的总体时间或内存。

### 证书有多少节点

若基础矩阵共 \(m\) 行，窗口有 \(s\) 层，则第 \(i\) 层（从 0 起）回写恰多 \(m+2+i\) 个前缀割节点。设 \(N_L,N_R\) 为两边尾证书节点数、\(N_i\) 为第 \(i\) 个子证书节点数，完整证书的节点数是
$$
N_L+N_R+(s+1)+\sum_i N_i+s(m+2)+s(s-1)/2.
$$
叶数恰为两边尾证书和所有子证书叶数之和。这里计算的是实际编译表示，不声称它是最小证明。Lean：`compileWindow_counts`、`padTotal_double`、`windowWith_leaves`。

## 3. 接回原始图与最优值

`rational_addBox` 从图矩阵已生成的正负列界直接证明有理有界。对预算 \(k\)，`synthesizeDimensionalLower_exact` 给出：
$$
\exists\text{ 可执行程序输出的下界证书组}
\quad\Longleftrightarrow\quad
G\text{ 不能在 }k\text{ 轮内烧完}.
$$
每个几何/整数分支由原始图重新生成，证书文件不能更换矩阵或省去分支。接入二分后，`dimensionalOptimizeText_end_to_end` 对每个能成功解析的原始图 JSON 同时证明：优化器返回结果、独立证书核验器接收该 JSON 值、在原图中存在合法燃烧且任何更小轮数都不可行。负向证明由新的递归程序生成；正向方案沿用之前已证的模型恢复器，不宣称本轮重写了正向构造。

## 4. 对抗性审查与复杂度边界

最重要的反例不是程序错误，而是**不能把正确性当成位复杂度**。考虑
$$
x-y=\tfrac12,qquad |x|,|y|\le B,quad B\in\mathbb Z_{\ge1}.
$$
它没有整数解。默认取第一坐标，精确投影是 \([-B+\frac12,B]\)，故必须保留 \(2B\) 个整数层，程序输出的证书至少 \(2B+2\) 个叶。Lean 证明了任意 \(B\ge1\) 的 `halfAxis_levels`、`halfAxis_exists`、`halfAxis_leaves`。输入只有两列、固定行数，\(B\) 只需 \(O(\log B)\) 位，所以这是当前默认策略的指数级输出下界，不是对所有证书的下界。取方向 \(x-y\) 则一次分割即可闭合，原方向和反向都独立通过核验。

也核查了负数取整、整数窗口为空但有理投影非空、无界不等于空、错误法向量宽度、零法向量、非本原法向量先归一化、零列矩阵、可行输入不应产生反证、缺失下界分支和变造最优预算。从原始单边图运行优化器得到最优值 2，独立重放了预算 1 的全部 8 个分支。四点路径复用已有的 2 轮正证书，新生成并复核预算 1 的全部 816 个单叶反证。有限运行例只检验序列化和实现接口；以上充要条件、反例和叶数下界均来自一般 Lean 证明。本轮 18 个模块逐一重建并经独立 `leanchecker` 重放，关键定理无 `sorryAx`。运行结果在 `runtime46.txt`；核验记录在 `verification-round46.txt`。

## 5. 原创性审查与明确未完成项

- [Lenstra, *Integer Programming with a Fixed Number of Variables* (1983)](https://doi.org/10.1287/moor.8.4.538) 已证明固定维整数规划的多项式时间结果；不能把整数分层或本项目程序的正确性当成这个复杂度定理的新证明。
- [Dadush 与 Tiwari, *On the Complexity of Branching Proofs* (2020)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2020.34) 已研究分支反证及一般大小界。本轮项目增量是自动窗口、子系统有理有界性、可执行完整负向生成器与图燃烧最优性之间的机器可检验连接；没有提出一般分支法的优先权，也不把上述下界外推到任意选向。
- [Kobayashi 与 Otachi, *Parameterized Complexity of Graph Burning*](https://link.springer.com/article/10.1007/s00453-022-00962-8) 在最大叶数参数下给出了 XP 结果并提出 FPT 问题。本轮可执行降维器不构成该 FPT 时间上界的 Lean 验证；未作全面优先权判断。

下一关键缺口是选向：用可验证的窄方向避免按输入数值逐层展开，并证明选向、投影证书生成和整棵树的位复杂度。当前 Fourier–Motzkin 中间行数也可能膨胀。上一轮纸面参数化界与这里可执行实现的运行代价仍需区分。算法正确性和端到端最优性闭合；多项式位复杂度没有闭合。

## 6. 复核

Lean 4.33.1，Mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`。压缩包含本轮源文件、传递依赖、样例、检查脚本与 SHA256 清单。用已准备好的对应 Mathlib 工程运行：

```sh
bash verify_fast46.sh /path/to/matching/mathlib-lake-project
```

单独使用 CLI 时，先把生成的 Lean 模块目录加入 `LEAN_PATH`。例如：

```sh
lean --run BandCli.lean inspect window_triangle.json request_x1.json
lean --run BandCli.lean dimension window_triangle.json > certificate.json
lean --run BandCli.lean verify window_triangle.json certificate.json 60
lean --run BandCli.lean optimize graph_edge_raw.json > optimum.json
lean --run BandCli.lean verify-optimum graph_edge_raw.json optimum.json
```
