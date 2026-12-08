# 图燃烧第 63 轮：短原行反证与精确重建

设编号有理约束系统有 d 列，所有变量编号合法，合并后的整数系数和右端项绝对值至多 2^h。若无有理解，Lean 定理 `small_farkas_original` 给出原系统的编号关闭证书：至多 d+1 个非负整数乘子，每个至多 2^((d+1)(2(d+1)+2h))。没有假定外部程序会正确报告“不可行”。

1. 从已验证的有理不可行性定理取得编号关闭证书。乘子归一化后，增广行（系数，右端）把目标 (0,…,0,−1) 表成非负锥组合。
2. 取正支撑最小的表示。若其增广行线性相关，取非零依赖关系、必要时改符号；沿该依赖减少最小正比值，保持非负性与目标，且至少去掉一项，矛盾。支撑由原行编号索引，不把相同内容的两行误当作同一个编号。
3. 对这组独立列 V 用 Gram 矩阵 VᵀV。它的二次型为平方和，故行列式非零。整数 Cramer 公式加上共用行列式清分母，给出原编号的非负整数乘子；避免分别清分母再把分母相乘。对整数行列式逐项界定得到上述上界。
4. `reconstructSupport`：只收候选原行编号，重建乘子并交给已有的编号检查器。定理证明有效输入必有某个会通过的支撑，且任意返回的证书都通过检查。超长、越界、相关或无效的候选不能导致假反证。支撑搜索本身不是此定理的运行时间结论。

另证明 `fullPlan_height_from_active`：当真实检查过的仿射图表的各顶点均由 d 个独立活跃输入行确定，真实规划返回的方向和所用整数层位高受输入高度乘显式维数因子控制。此结论不保证图表候选一定能取得。

原理归属：有限锥支撑消元、Farkas 引理和 Cramer 界均为经典结果。对照 [Schrijver, Theory of Linear and Integer Programming](https://promathmedia.wordpress.com/wp-content/uploads/2013/10/alexander_schrijver_theory_of_linear_and_integerbookfi-org.pdf#page=107) 和 [Mathlib 的伴随矩阵](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Adjugate.html)。本项目增量是将短证书、原行编号、可执行重建以及现有检查器核验放进同一 Lean 定理链，不主张经典定理首创。

复核：verification63.txt 记录 9 个模块重建与内核重放；runtime63.txt 是有限接口回归，不是一般性证明。
