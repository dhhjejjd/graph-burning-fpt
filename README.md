# Graph burning: proofs and verification code

这份资料研究有限连通图上的图燃烧问题，以最大叶数为参数，构造可核验的证书并估计其位数。当前版本的原图定理见 [FlatnessStatement.lean](source/FlatnessStatement.lean) 中的 `graph_burn_certified_bits_of_classical`。它对每个轮数上限给出等价条件：不存在合格燃烧历史，当且仅当存在检查器接受且满足位数预算的反证。定理显式假设 `ClassicalQuadraticFlatness`。[第 66 轮说明](source/ROUND66.md) 给出几何归约和文献依据。此声明本身不提供搜索算法的机器运行时间界。

## 版本与审查

Git 历史按提供的 52 个压缩包分别保存研究源码快照。某些包涵盖多轮。每个快照只包含该包面向读者的材料，早期文件可按提交取回。原始交接压缩包、内部交接说明和机器缓存不随库分发。

[逐包清单](archive-audit.json) 每行依次记录轮次上限、包名、原包 SHA-256、普通文件数、保留的源码与资料文件数、核对的清单条数、清单不匹配数。已测试所有包的 ZIP CRC，其中 51 个包提供了可解析的清单，逐项匹配 12,169 条包内 SHA-256 记录，解析了所选 JSON 并对 Python 源码进行了语法检查。这些核验覆盖文件完整性，不证明数学结论。

第 66 轮包缺少三个已被导入的本地模块。当前版本从第 42、45、49 轮恢复相应源码，其来源和散列见 [恢复记录](restored-modules.json)。恢复后已检查直接本地导入对应文件均存在。对 Lean 文本的检查未发现显式 axiom 声明或 sorry；文本检查不能替代构建。

## 复核

运行 `python check_graph_fixtures.py` 可从四个原始图独立枚举燃烧状态，并与随包的最优轮数比较。本次四项通过，空图、单边、四点路径、三个孤立点的结果依次为 0、2、2、3。

本次在 Lean 4.33.1、mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474` 下独立检查通过 8 个基础模块：BurningSemantics、DartCycle、FiniteBand、OrdinaryPacking、LeafExtremal、MirrorArithmetic、Round7Arithmetic、SymbolicAffine。其 legal_iff_cover 的公理输出为 propext、Classical.choice、Quot.sound。第 65、66 轮随附的 verification 文本为原包记录。本次未独立完成最终定理的全依赖重建，三个补回模块与最终定理的编译兼容性仍待核验。

要重建第 66 轮脚本选定的根模块及其依赖，在带有上述 mathlib 的环境中运行：

```sh
bash source/verify_round66.sh /absolute/path/to/mathlib-project
```
