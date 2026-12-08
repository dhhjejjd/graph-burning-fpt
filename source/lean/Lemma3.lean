/-
  引理 3 的 Lean 4 形式化（Lean 4.9.0，仅 Init，无 mathlib）

  覆盖：引理 3 的**算术骨架**——单套二进制覆盖、12 套合并、
  修正量可实现性、末组预算非负、鸽巢、切分误差界、组装恒等式。
  全部定理无 sorry；文件末尾 #print axioms 给出依赖审计。

  **未覆盖**（见报告 §10 的缺口台账）：预留贪心过程的存在性
  （引理 3.3 的坏起点计数）与两个贪心算法的具体分配，属纸笔 + 独立
  参考实现核验。

  编译：
    LEAN_PATH=/tmp/lean-4.9.0-linux/lib/lean /tmp/lean-4.9.0-linux/bin/lean Lemma3.lean
-/
import Init

set_option maxRecDepth 100000

namespace Lemma3

/-! ## 0. 重量、列表和、前缀和 -/

def w (r : Nat) : Nat := 2 * r + 1

theorem w_injective : ∀ a b : Nat, w a = w b → a = b := by
  intro a b h
  unfold w at h
  omega

theorem w_mono : ∀ a b : Nat, a < b → w a < w b := by
  intro a b h
  unfold w
  omega

def lsum : List Nat → Nat
  | [] => 0
  | x :: xs => x + lsum xs

theorem lsum_append : ∀ (a b : List Nat), lsum (a ++ b) = lsum a + lsum b
  | [], b => by simp [lsum]
  | x :: xs, b => by
      show x + lsum (xs ++ b) = (x + lsum xs) + lsum b
      rw [lsum_append xs b]
      omega

/-! ## 1. 前缀和 `P` 与面值 `pw`

`P b = 2^(b+1) - 2` 是面值 `2,4,…,2^b` 的总和；`pw b = 2^(b+1)`。
用递推而非 `Nat.pow`，使后续算术落在 `omega` 的片段内。 -/

def P : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * P k + 2

def pw : Nat → Nat
  | 0 => 2
  | k + 1 => 2 * pw k

theorem P_succ : ∀ k : Nat, P (k + 1) = 2 * P k + 2 := fun _ => rfl

theorem P_zero : P 0 = 0 := rfl

/-- 核心对齐：`P k + 2 = pw k`，即「剩余容量 + 2 = 下一个面值」。 -/
theorem P_add_two : ∀ k : Nat, P k + 2 = pw k := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
      show 2 * P n + 2 + 2 = 2 * pw n
      omega

theorem P_even : ∀ k : Nat, ∃ t, P k = 2 * t := by
  intro k
  induction k with
  | zero => exact ⟨0, P_zero⟩
  | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨2 * t + 1, ?_⟩
      rw [P_succ, ht]
      omega

/-! ## 2. 单套覆盖（引理 4.6）

`cov k v` 判定「用面值 2,4,…,2^k 能否凑出 v」。 -/

def cov : Nat → Nat → Bool
  | 0, v => v == 0
  | k + 1, v => cov k v || (if pw k ≤ v then cov k (v - pw k) else false)

/-- 引理 4.6：不超过 `P k` 的偶数都可由 `2,4,…,2^k` 凑出。 -/
theorem cov_spec : ∀ (k v : Nat), (∃ t, v = 2 * t) → v ≤ P k → cov k v = true := by
  intro k
  induction k with
  | zero =>
      intro v hv hle
      obtain ⟨t, ht⟩ := hv
      have hP0 : P 0 = 0 := P_zero
      have hv0 : v = 0 := by omega
      subst hv0
      simp [cov]
  | succ n ih =>
      intro v hv hle
      obtain ⟨t, ht⟩ := hv
      subst ht
      have hPs : P (n + 1) = 2 * P n + 2 := P_succ n
      obtain ⟨u, hu⟩ := P_even n
      by_cases hsmall : 2 * t ≤ P n
      · have h1 : cov n (2 * t) = true := ih (2 * t) ⟨t, rfl⟩ hsmall
        simp only [cov]
        rw [h1]
        simp
      · have hge : pw n ≤ 2 * t := by
          have := P_add_two n
          omega
        have hle' : 2 * t - pw n ≤ P n := by
          have := P_add_two n
          omega
        have hsub : ∃ t', 2 * t - pw n = 2 * t' := by
          obtain ⟨u, hu⟩ := P_even n
          have hpw : pw n = 2 * (u + 1) := by
            have := P_add_two n
            omega
          exact ⟨t - (u + 1), by omega⟩
        have h1 : cov n (2 * t - pw n) = true := ih (2 * t - pw n) hsub hle'
        simp only [cov]
        rw [if_pos hge, h1]
        simp

/-! ## 3. 12 套合并（引理 4.7） -/

def splitN : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, c, v => min v c :: splitN n c (v - min v c)

theorem splitN_length : ∀ (n c v : Nat), (splitN n c v).length = n := by
  intro n
  induction n with
  | zero => intro c v; rfl
  | succ n ih =>
      intro c v
      show (min v c :: splitN n c (v - min v c)).length = n + 1
      simp only [List.length_cons]
      rw [ih]

theorem splitN_sum : ∀ (n c v : Nat), v ≤ n * c → lsum (splitN n c v) = v := by
  intro n
  induction n with
  | zero =>
      intro c v h
      have hv : v = 0 := by omega
      subst hv
      rfl
  | succ n ih =>
      intro c v h
      by_cases hle : v ≤ c
      · have hmin : min v c = v := Nat.min_eq_left hle
        have hgoal : splitN (n + 1) c v = v :: splitN n c (v - v) := by
          have h1 : splitN (n + 1) c v = min v c :: splitN n c (v - min v c) := rfl
          rw [h1, hmin]
        rw [hgoal]
        show v + lsum (splitN n c (v - v)) = v
        clear hmin
        have hvv : v - v = 0 := by omega
        have hzero : lsum (splitN n c 0) = 0 := ih c 0 (Nat.zero_le _)
        rw [hvv, hzero]
        omega
      · have hmin : min v c = c := Nat.min_eq_right (by omega)
        have hgoal : splitN (n + 1) c v = c :: splitN n c (v - c) := by
          have h1 : splitN (n + 1) c v = min v c :: splitN n c (v - min v c) := rfl
          rw [h1, hmin]
        rw [hgoal]
        show c + lsum (splitN n c (v - c)) = v
        clear hmin
        have h' : v ≤ n * c + c := by
          have h2 := h
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact h2
        have hrec : lsum (splitN n c (v - c)) = v - c := ih c (v - c) (by omega)
        rw [hrec]
        omega

theorem splitN_le : ∀ (n c v : Nat), ∀ x, x ∈ splitN n c v → x ≤ c := by
  intro n
  induction n with
  | zero => intro c v x hx; simp [splitN] at hx
  | succ n ih =>
      intro c v x hx
      have hx' : x = min v c ∨ x ∈ splitN n c (v - min v c) := by
        simpa [splitN] using hx
      rcases hx' with h | h
      · subst h; exact Nat.min_le_right v c
      · exact ih c (v - min v c) x h

theorem splitN_even : ∀ (n c v : Nat), (∃ t, v = 2 * t) → (∃ t, c = 2 * t) →
    ∀ x, x ∈ splitN n c v → ∃ t, x = 2 * t := by
  intro n
  induction n with
  | zero => intro c v _ _ x hx; simp [splitN] at hx
  | succ n ih =>
      intro c v hv hc x hx
      have hx' : x = min v c ∨ x ∈ splitN n c (v - min v c) := by
        simpa [splitN] using hx
      rcases hx' with h | h
      · subst h
        obtain ⟨tv, htv⟩ := hv
        obtain ⟨tc, htc⟩ := hc
        by_cases hle : v ≤ c
        · rw [Nat.min_eq_left hle]; exact ⟨tv, htv⟩
        · rw [Nat.min_eq_right (by omega)]; exact ⟨tc, htc⟩
      · apply ih c (v - min v c) _ hc x h
        obtain ⟨tv, htv⟩ := hv
        obtain ⟨tc, htc⟩ := hc
        by_cases hle : v ≤ c
        · rw [Nat.min_eq_left hle]; exact ⟨0, by omega⟩
        · rw [Nat.min_eq_right (by omega)]; exact ⟨tv - tc, by omega⟩

/-- 引理 4.7：任何不超过 `12 * P b` 的偶数是 12 个「不超过 `P b` 的偶数」之和。 -/
theorem cover12 (b v : Nat) (hv : ∃ t, v = 2 * t) (hle : v ≤ 12 * P b)
    (hPb : ∃ t, P b = 2 * t) :
    ∃ vs : List Nat, vs.length = 12 ∧ lsum vs = v ∧
      (∀ x, x ∈ vs → x ≤ P b) ∧ (∀ x, x ∈ vs → ∃ t, x = 2 * t) := by
  refine ⟨splitN 12 (P b) v, splitN_length 12 (P b) v, ?_, ?_, ?_⟩
  · exact splitN_sum 12 (P b) v hle
  · intro x hx; exact splitN_le 12 (P b) v x hx
  · intro x hx; exact splitN_even 12 (P b) v hv hPb x hx

/-! ## 4. 修正量可实现（引理 4.10）

`ep`、`en` 是偏差 `e` 的正部与负部，`ep + en < 2K` 表示 `|e| < 2K`。
修正量 `x = 5K + en - ep` 必须落在「偶部」或「h 加偶部」之内。 -/

theorem even_or_odd : ∀ n : Nat, (∃ t, n = 2 * t) ∨ (∃ t, n = 2 * t + 1) := by
  intro n
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ k ih =>
      rcases ih with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact Or.inr ⟨t, by omega⟩
      · exact Or.inl ⟨t + 1, by omega⟩

theorem odd_sub_odd (a b : Nat) (ha : ∃ t, a = 2 * t + 1) (hb : ∃ t, b = 2 * t + 1)
    (hle : b ≤ a) : ∃ t, a - b = 2 * t := by
  obtain ⟨ta, hta⟩ := ha
  obtain ⟨tb, htb⟩ := hb
  exact ⟨ta - tb, by omega⟩

/-- 引理 4.10：`K ≥ 16`、`|e| < 2K`、`h` 为小于 `K` 的奇数时，
修正量 `x = 5K + en - ep` 满足 `3K < x < 7K`，且 `x` 偶或 `x - h` 为非负偶数。 -/
theorem correctionReachable (K h ep en : Nat) (_hK : 16 ≤ K)
    (hh : ∃ t, h = 2 * t + 1) (hhK : h < K) (hbound : ep + en < 2 * K) :
    let x := 5 * K + en - ep
    3 * K < x ∧ x < 7 * K ∧
      ((∃ t, x = 2 * t) ∨ (h ≤ x ∧ ∃ t, x - h = 2 * t)) := by
  intro x
  have hxlo : 3 * K < x := by omega
  have hxhi : x < 7 * K := by omega
  refine ⟨hxlo, hxhi, ?_⟩
  rcases even_or_odd x with hx | hx
  · exact Or.inl hx
  · exact Or.inr ⟨by omega, odd_sub_odd x h hx hh (by omega)⟩

/-- 修正量落在 `12(K-2)` 以内，从而落在 12 套的覆盖范围内。 -/
theorem correction_bound (K ep en : Nat) (hK : 16 ≤ K) (hbound : ep + en < 2 * K) :
    5 * K + en - ep < 12 * (K - 2) := by
  omega

theorem seven_k_le (K : Nat) (hK : 16 ≤ K) : 7 * K ≤ 12 * (K - 2) := by
  omega

/-! ## 5. 末组预算非负（引理 4.3）与预定量上界（引理 4.4） -/

theorem lastBudget_nonneg (A h K : Nat) (hK : 16 ≤ K) :
    A + 5 * K ≤ A + 12 * (K - 2) + h := by
  have h1 : 5 * K ≤ 12 * (K - 2) := by omega
  omega

/-- 引理 4.4 的数值核：`4b ≤ K` 时 `6b - 1 < 4K`（纯线性，可 `omega`）。
    由它除以 `K` 得到 `6(b-1)K + 5K < 4K²`，见报告 §9 表 A。 -/
theorem six_b_lt (b K : Nat) (hK : 16 ≤ K) (hb : 4 * b ≤ K) : 6 * b - 1 < 4 * K := by
  omega

/-- 同一事实乘以 `K`：`(6b-1)K < 4K²`（`K > 0`）。 -/
theorem six_b_mul (b K : Nat) (hK : 16 ≤ K) (hb : 4 * b ≤ K) :
    (6 * b - 1) * K < 4 * K * K := by
  have h1 : 6 * b - 1 < 4 * K := six_b_lt b K hK hb
  exact Nat.mul_lt_mul_of_pos_right h1 (by omega)

/-! ## 6. 鸽巢（引理 5.3 的算术核） -/

def wsum : List Nat → Nat
  | [] => 0
  | x :: xs => x + wsum xs

theorem wsum_le_mul_length :
    ∀ (s : List Nat) (c : Nat), (∀ x, x ∈ s → x ≤ c) → wsum s ≤ s.length * c
  | [], c, _ => by simp [wsum]
  | x :: xs, c, h => by
      have hx : x ≤ c := h x (by simp)
      have hxs : ∀ y, y ∈ xs → y ≤ c := fun y hy => h y (by simp [hy])
      have ih := wsum_le_mul_length xs c hxs
      have h1 : (xs.length + 1) * c = xs.length * c + c := by
        rw [Nat.add_mul, Nat.one_mul]
      show x + wsum xs ≤ (xs.length + 1) * c
      rw [h1]
      omega

/-- 若 `p` 个槽位的总空间不少于 `p(2r+1)`，则有一个槽位放得下重量 `2r+1`。 -/
theorem exists_group_with_space (s : List Nat) (r : Nat) (hlen : 0 < s.length)
    (h : s.length * (2 * r + 1) ≤ wsum s) : ∃ x, x ∈ s ∧ 2 * r + 1 ≤ x := by
  by_cases hex : ∃ x, x ∈ s ∧ 2 * r + 1 ≤ x
  · exact hex
  · exfalso
    have hall : ∀ x, x ∈ s → x ≤ 2 * r := by
      intro x hx
      have h2 : ¬ (2 * r + 1 ≤ x) := fun hh => hex ⟨x, hx, hh⟩
      omega
    have hbound := wsum_le_mul_length s (2 * r) hall
    have h2 : s.length * (2 * r + 1) = s.length * (2 * r) + s.length := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- 大件降序的容量核验：`r ≥ 8(p+q+1)` 时 `(r/2 - q)(r+1) > p(2r+1)`。 -/
theorem big_item_capacity (p q r : Nat) (hr : 8 * (p + q + 1) ≤ r) :
    p * (2 * r + 1) < (r / 2 - q) * (r + 1) := by
  have h2 : 4 * p + 4 ≤ r / 2 - q := by omega
  have hle : (4 * p + 4) * (r + 1) ≤ (r / 2 - q) * (r + 1) :=
    Nat.mul_le_mul_right _ h2
  refine Nat.lt_of_lt_of_le ?_ hle
  have e1 : 2 * r + 1 < 2 * (r + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have e2a : p * (2 * r + 1) < (p + 1) * (2 * r + 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have e2b : (p + 1) * (2 * r + 1) ≤ (p + 1) * (2 * (r + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt e1)
  have e2 : p * (2 * r + 1) < (p + 1) * (2 * (r + 1)) :=
    Nat.lt_of_lt_of_le e2a e2b
  have e3 : (p + 1) * (2 * (r + 1)) = 2 * ((p + 1) * (r + 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (p + 1) 2, Nat.mul_assoc]
  have e4 : 2 * ((p + 1) * (r + 1)) ≤ 4 * ((p + 1) * (r + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have e5 : 4 * (p + 1) = 4 * p + 4 := by
    rw [Nat.mul_add, Nat.mul_one]
  calc p * (2 * r + 1) < (p + 1) * (2 * (r + 1)) := e2
    _ = 2 * ((p + 1) * (r + 1)) := e3
    _ ≤ 4 * ((p + 1) * (r + 1)) := e4
    _ = (4 * p + 4) * (r + 1) := by rw [← Nat.mul_assoc, e5]

/-! ## 7. 切分误差（引理 6.2 / 6.3） -/

theorem err_lt (S Pnext Pcur weight : Nat) (h1 : Pcur ≤ S) (h2 : S < Pnext)
    (h3 : Pnext ≤ Pcur + weight) : S - Pcur < weight := by
  omega

theorem dev_abs (e0 e1 d : Nat) (h0 : e0 < d) (h1 : e1 < d) :
    e1 - e0 < d ∧ e0 - e1 < d := by
  omega

/-! ## 8. 组装（引理 7.2 的算术核）

组 `i` 的重量 = 配对基准 `A` + 修正增量 `x` + 普通物品 `s + e`，
其中 `s = d - (A + 5K)`、`x = 5K - e`。结论为恰等于 `d`。 -/

theorem assemble (A s e x d K : Nat)
    (hs : s + (A + 5 * K) = d) (hx : x + e = 5 * K) :
    A + x + (s + e) = d := by
  omega

/-- 调用侧：把「剩余空间 = 目标 − 基准」转成加法形式。 -/
theorem slack_add (s d A K : Nat) (h : s = d - (A + 5 * K)) (hb : A + 5 * K ≤ d) :
    s + (A + 5 * K) = d := by omega

/-- 调用侧：把「修正量 = 5K − 偏差」转成加法形式。 -/
theorem corr_add (x e K : Nat) (h : x = 5 * K - e) (he : e ≤ 5 * K) :
    x + e = 5 * K := by omega

/-! ## 9. 数值实例（`native_decide`） -/

theorem P_three : P 3 = 14 := by decide

/-- 面值 2,4,8 覆盖 0..14 的全部偶数（K = 16 的单套）。 -/
theorem cov_16_all : (List.range 15).all (fun v => if v % 2 == 0 then cov 3 v else true) = true := by
  native_decide

/-- 12 套覆盖 0..168 的全部偶数（K = 16 时 12(K-2) = 168）。 -/
theorem cover12_16_all :
    (List.range 169).all (fun v => if v % 2 == 0 then (lsum (splitN 12 14 v) == v) else true) = true := by
  native_decide

/-- 引理 4.10 在 K = 16、h = 1、`|e| < 32` 的全部偏差上的实例检查。 -/
theorem correction_16_all :
    (List.range 32).all (fun ep =>
      (List.range 32).all (fun en =>
        if ep + en < 32 then
          let x := 5 * 16 + en - ep
          (3 * 16 < x) && (x < 7 * 16) && (x < 12 * (16 - 2) + 1) &&
            (x % 2 == 0 || (1 ≤ x && (x - 1) % 2 == 0))
        else true)) = true := by
  native_decide

/-- 表 A（报告 §9）：`K = 2^b`、`b = 4..12` 时 `6b - 1 < 4K`。 -/
theorem table_A : (List.range 9).all (fun i =>
    let b := 4 + i
    let K := 2 ^ b
    decide (6 * b - 1 < 4 * K)) = true := by
  native_decide

/-- 表 C（报告 §9）：`K = 2^b`、`b = 4..12` 时 `7K ≤ 12(K-2)`。 -/
theorem table_C : (List.range 9).all (fun i =>
    let K := 2 ^ (4 + i)
    decide (7 * K ≤ 12 * (K - 2))) = true := by
  native_decide

/-! ## 10. 依赖审计 -/

#print axioms Lemma3.w_injective
#print axioms Lemma3.P_add_two
#print axioms Lemma3.P_even
#print axioms Lemma3.cov_spec
#print axioms Lemma3.splitN_length
#print axioms Lemma3.splitN_sum
#print axioms Lemma3.splitN_even
#print axioms Lemma3.cover12
#print axioms Lemma3.even_or_odd
#print axioms Lemma3.odd_sub_odd
#print axioms Lemma3.correctionReachable
#print axioms Lemma3.correction_bound
#print axioms Lemma3.lastBudget_nonneg
#print axioms Lemma3.six_b_lt
#print axioms Lemma3.six_b_mul
#print axioms Lemma3.exists_group_with_space
#print axioms Lemma3.big_item_capacity
#print axioms Lemma3.err_lt
#print axioms Lemma3.dev_abs
#print axioms Lemma3.assemble
#print axioms Lemma3.slack_add
#print axioms Lemma3.corr_add
#print axioms Lemma3.seven_k_le
#print axioms Lemma3.cov_16_all
#print axioms Lemma3.cover12_16_all
#print axioms Lemma3.correction_16_all
#print axioms Lemma3.table_A
#print axioms Lemma3.table_C

end Lemma3
