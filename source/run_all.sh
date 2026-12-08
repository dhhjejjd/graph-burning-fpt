#!/usr/bin/env bash
# 第五轮：预留构造形式化（P1）+ 三阶段分配（P2）+ ILP 一般性接口（P3）。
# 共 6 步，全部应 EXIT=0。
set -u
cd "$(dirname "$0")"
mkdir -p logs

export PATH=/tmp/lean-4.9.0-linux/bin:$PATH
leanp() { LEAN_PATH=/tmp/lean-4.9.0-linux/lib/lean lean "$1"; }

echo "== 1/6 Lean 4.9.0：引理 3 算术骨架（第四轮） =="
leanp lean/Lemma3.lean > logs/lean_lemma3.log 2>&1
echo "lean Lemma3     EXIT=$?"

echo "== 2/6 Lean 4.9.0：预留构造 + 三阶段分配（本轮，1166 行） =="
leanp lean/Lemma3Full.lean > logs/lean_full.log 2>&1
echo "lean Lemma3Full EXIT=$?"

echo "== 3/6 ILP 接口五条契约 =="
python3 verify/n1_ilp_interface.py > logs/ilp_interface.log 2>&1
echo "n1 EXIT=$?"

echo "== 4/6 预留贪心独立核验 =="
python3 verify/n2_reserve.py > logs/reserve.log 2>&1
echo "n2 EXIT=$?"

echo "== 5/6 引理 3 端到端 =="
python3 verify/n3_lemma3_e2e.py > logs/lemma3_e2e.log 2>&1
echo "n3 EXIT=$?"

echo "== 6/6 ILP 一般性接口四个检查点（本轮） =="
python3 verify/p1_ilp_general.py > logs/ilp_general.log 2>&1
echo "p1 EXIT=$?"

echo
echo "== 摘要 =="
echo "Lemma3Full 定理数: $(grep -c '^theorem' lean/Lemma3Full.lean)"
echo "Lemma3Full error : $(grep -c 'error' logs/lean_full.log)"
echo "Lemma3Full sorry : $(grep -c 'sorryAx' logs/lean_full.log)"
echo "依赖审计行数     : $(grep -c 'depends on axioms' logs/lean_full.log)"
echo "--- Lemma3Full #eval 实测 ---"
grep '^some' logs/lean_full.log
echo "--- 其余五项 ---"
grep "总判定" logs/ilp_interface.log
tail -1 logs/reserve.log
tail -1 logs/lemma3_e2e.log
grep -E "^T[1-4]|^  通过|^  T2a|^  200|^  120" logs/ilp_general.log
grep -v '^$' logs/ilp_general.log | tail -1
