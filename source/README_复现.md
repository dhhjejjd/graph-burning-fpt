# 第五轮：预留构造形式化、三阶段分配、ILP 一般性接口

本目录同时保留第四轮产物（引理 3 的正式证明与接口核验）。第五轮在其上做了三件事：
把 `build_reserve` 写成 Lean 函数并证明四条性质；把三段分配组合成 `lemma3_main`；
审查 ILP 一般性接口的四个点。

## 交付内容

| 文件 | 内容 |
|---|---|
| `HANDOFF.md` | **交接文档**：现状、已确认事实、论文必改三处、下一轮四件事、环境与坑 |
| `第五轮_预留形式化与ILP接口.pdf` / `.md` | 本轮审查报告（5 页）：结论摘要、P1/P2/P3 三节、缺口台账 G1–G3、一处记账错误 |
| `lean/Lemma3Full.lean` | **本轮核心**。1166 行，62 条定理，零 `sorry`，零 error。可执行的 `buildReserve` + 坏起点计数 + 三段分配 + `lemma3_main` |
| `lean/Lemma3.lean` | 第四轮的算术骨架，445 行，35 条定理。仍可独立编译，作为对照保留 |
| `verify/p1_ilp_general.py` | 本轮 P3 的四个检查点：语义衔接、几何分支完备性、负哨值与互异、整数解恢复 |
| `verify/n1_ilp_interface.py` | 第四轮：ILP 接口五条契约 |
| `verify/n2_reserve.py` | 第四轮：预留贪心的独立核验（280 例） |
| `verify/n3_lemma3_e2e.py` | 第四轮：引理 3 端到端 + 与作者实现逐例对照（126 例） |
| `引理3_正式证明.pdf` / `lemma3_proof.md` | 第四轮：引理 3 的完整纸面证明（11 节，7 张常数验证表） |
| `第四轮_引理3证明与ILP接口.pdf` / `.md` | 第四轮审查报告 |
| `logs/*.log` | 六项检查的实际输出 |
| `run_all.sh` | 一键复现（6 步，约 45 秒，全部 EXIT=0） |
| `make_pdf5.py` / `make_pdf.py` / `make_pdf_proof.py` | 三份 PDF 的生成脚本（markdown → weasyprint） |

## 三条一句话结论

1. **P1 完整闭合。** `build_reserve` 不再是 `exists`，而是返回 `Option` 的可执行函数；
   `build_reserve_spec` 一条定理同时给出「每个数对都存在（不是 `none`）、下标互异、
   避开禁用集 `H`、每组物品数与重量正确」。支撑它的是 `bad_count`（坏起点 ≤ 2|U|）
   与 `findFrom_spec`（有界搜索），两者都机检。
2. **P2 部分完成，缺口如实列出。** 阶段二/三/四的函数与算术核全部机检，`lemma3_main`
   （`(A+x)+(s+e)=d`）成立，但它只是**组装步**；把「哪件物品进了哪组」写成显式划分
   并证明它是 `A` 的划分，仍是纸笔（缺口 G1–G3，见报告 §2.4）。
   **「引理 3 已被完整形式化」这句话目前不成立。**
3. **P3 四项检查全部通过**，并抓到一处实质性记账错误：§5.1 称「总比较数受
   `O((j+P+1)^3)` 控制」为假，`ite` 展开成析取后分支相乘，实为
   `2^{q(j+2P)}·(j+P+1)^q`（`j=3,q=3,p=3` 时下界 2²⁷）。不影响 FPT 结论
   （`f(ℓ)=2^{O(ℓ² log ℓ)}`），但按字面复核会卡住。

## 环境

```
Python 3.11 + z3-solver 5.5.0
Lean 4.9.0（x86_64-linux），解压在 /tmp/lean-4.9.0-linux，仅 Init，无需 mathlib
```

z3 需要系统 libz3：

```sh
python3 -m pip install z3-solver
cp -a $(python3 -c "import z3,os;print(os.path.dirname(z3.__file__))")/lib/libz3.so* \
      /usr/local/lib/ && ldconfig
```

若 `/tmp/lean-4.9.0-linux` 已失效，重新下载：

```sh
curl -sL https://github.com/leanprover/lean4/releases/download/v4.9.0/lean-4.9.0-linux.tar.zst \
  | tar --zstd -x -C /tmp
```

## 一键复现

```sh
bash /workspace/audit4/run_all.sh
```

预期输出（实测 44 秒）：

```
== 1/6 Lean 4.9.0：引理 3 算术骨架（第四轮） ==   lean Lemma3     EXIT=0
== 2/6 Lean 4.9.0：预留构造 + 三阶段分配（本轮） == lean Lemma3Full EXIT=0
== 3/6 ILP 接口五条契约 ==                        n1 EXIT=0
== 4/6 预留贪心独立核验 ==                        n2 EXIT=0
== 5/6 引理 3 端到端 ==                           n3 EXIT=0
== 6/6 ILP 一般性接口四个检查点（本轮） ==        p1 EXIT=0

== 摘要 ==
Lemma3Full 定理数: 62
Lemma3Full error : 0
Lemma3Full sorry : 0
依赖审计行数     : 13
some (2, [144, 144], 578)
some (2, 578, 582, 586)
some 578
some true
some ([0, 3, 5], 8)
总判定： 全部通过
判定： 通过
判定： 通过
T1 大目标分支 <-> 引理 3 的语义衔接
  通过 61 组参数 + 300 组预算恒等式
T2 几何析取分支的完备性
  T2a 5270 例 + 反例 50 处；T2b 800 例 + 反例 50 处
T3 负哨值与互异约束
  200×3 组：填充常数互异、哨兵权重为 0、真实权重 ≥ 1
T4 整数解恢复到实际半径（小规模 z3 + 暴力）
  120 例：sat 侧全部恢复成功（117 例），unsat 侧与暴力一致
全部通过
```

## 单独运行

```sh
export PATH=/tmp/lean-4.9.0-linux/bin:$PATH

# 本轮主文件：编译 + 13 条 #print axioms + 4 条 #eval
LEAN_PATH=/tmp/lean-4.9.0-linux/lib/lean lean lean/Lemma3Full.lean

# 若只想看哪些定理依赖 sorryAx（应为空）
LEAN_PATH=/tmp/lean-4.9.0-linux/lib/lean lean lean/Lemma3Full.lean | grep sorryAx

cd verify
python3 n1_ilp_interface.py    # 约 7 秒
python3 n2_reserve.py          # 约 4 秒
python3 n3_lemma3_e2e.py       # 约 40 秒
python3 p1_ilp_general.py      # 约 1 秒（不含下图枚举）
```

`Lemma3Full.lean` 的 `#eval` 有两条值得单独看：

```lean
#eval buildReserve 13 3 []          -- some (2, [144, 144], 578)   两组，各 144 对
#eval buildReserve 13 3 [0,1,3,5]   -- some (2, 578, 582, 586)    避开禁用项后的起点
```

`b=13`（`K=8192`）不是随便选的：`build_reserve_spec` 的前提
`2·(H.length+(p−1)·24b) < K/4` 要到 `b=12` 才成立（见报告 §1.4）。

## 仍未形式化的部分

报告 §2.4 的缺口台账：

| 缺口 | 内容 | 量级 |
|---|---|---|
| G1 | 显式划分数据结构（`List (List Nat)` 或 `item → group`）+ 它是 `A` 的划分 | 300–400 行 |
| G2 | 大件阶段无失败性：(5.2)–(5.4) 的区间计数 ⇒ 每步都有桶装得下，接 `pigeonhole` | 200–300 行 |
| G3 | `s_i` 守恒律 (5.1) 沿三阶段逐步维护 | 150–250 行 |

与第四轮相比口径变了：缺口从「全部纸笔」缩小到「G1–G3 三块簿记」。
引理 3 里唯一带存在性论证的部分（坏起点计数）现在是机器验证的，剩下的不含新数学。
