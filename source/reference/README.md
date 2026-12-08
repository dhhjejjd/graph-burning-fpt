# 图燃烧最大叶数 FPT 修订稿与复核

先读 graph_burning_fpt_v2.md。输入模型为显式无向简单图。reference_solver.py 的实际接口支持连通图。复现环境使用 Python 3 和系统 libz3（须能被 ctypes.util.find_library("z3") 找到）。原始两份脚本仅依赖 Python 标准库。请正常启动 Python，保留 assert 检查。

在解压目录执行：

```sh
python3 check_geometry.py
python3 odd_reservoir.py
python3 reference_solver.py
python3 check_boundaries.py
```

调用示例：

```python
from reference_solver import witness
adj = [[1], [0, 2], [1, 3], [2, 4], [3]]
assert witness(adj, 2) is None
sequence = witness(adj, 3)
assert sequence is not None
print(sequence)
```

## 给 WorkBuddy 的复审任务

读取随包的 workbuddy_graph_burning_audit.txt，将其中的旧稿文件名替换为本包的 graph_burning_fpt_v2.md。本轮请优先检查下列变化，再从干净解压目录重跑上述四条命令。

1. 请用实际用掉的半径数 q 与最坏预算 Q 区分小组递归，独立推导维数、约束数、位长与分支数。检验使用较大阈值和负哨兵的参考实现能否产生伪见证。检查脚本的 SMT 后端与定理使用的定维整数规划算法的区别。
2. 验证第 3 节每组预留总重量的恒等式，检查末组预定量非负及所有前 p−1 组的调整可同时实现。对可用总重超过需求和的情况单独重算。
3. 用完全图 K13 检验线性走廊数猜测，再核原文第 4.2 定理采用的二次界。请直接验证同端点环、重复端点的不同走廊和图外捷径的伸入长度公式。
4. 构造超出本包测试的真、假实例；对所有返回序列用原图 BFS 同时验证点火距离及按时覆盖。逐项区分代数证明、程序复现与 Lean 结论。附带报告没有提供三条主命题的无 sorry 形式化证明。
