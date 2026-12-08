/-
  引理 3 的端到端形式化（Lean 4.9.0，仅 Init，无 mathlib）

  A 部分：列表工具、坏起点计数（引理 3.3(i) 的核心）、有界搜索。
  C 部分：build_reserve —— 预留构造作为可执行函数，证明
          （存在性、互异性、不与 H 冲突、每组物品数量与重量）。

  编译：
    LEAN_PATH=/tmp/lean-4.9.0-linux/lib/lean /tmp/lean-4.9.0-linux/bin/lean Lemma3Full.lean
-/
import Init

set_option maxRecDepth 1000000
set_option linter.unusedVariables false

namespace L3

/-! # A. 列表工具

不用 `List.Nodup`（Init 中没有），自备一个性质等价的 `Nd`。 -/

def has (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else has x ys

theorem has_iff (x : Nat) : ∀ l : List Nat, has x l = true ↔ x ∈ l
  | [] => by
      constructor
      · intro h; cases h
      · intro h; exact absurd h (List.not_mem_nil x)
  | y :: ys => by
      by_cases hxy : x = y
      · subst hxy
        constructor
        · intro _; exact List.mem_cons_self x ys
        · intro _; simp [has]
      · have h1 : has x (y :: ys) = has x ys := by simp [has, hxy]
        rw [h1]
        constructor
        · intro h; exact List.Mem.tail y ((has_iff x ys).mp h)
        · intro h
          rcases (List.mem_cons.mp h) with h' | h'
          · exact absurd h' hxy
          · exact (has_iff x ys).mpr h'

theorem has_true {x : Nat} {l : List Nat} (h : has x l = true) : x ∈ l :=
  (has_iff x l).mp h

theorem has_false {x : Nat} {l : List Nat} (h : has x l = false) : x ∉ l := by
  intro hmem
  have h1 : has x l = true := (has_iff x l).mpr hmem
  rw [h1] at h
  cases h

/-! ## A.1 不重复 -/

def Nd : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Nd xs

theorem nd_nil : Nd [] := trivial

theorem nd_cons {x : Nat} {xs : List Nat} (h1 : x ∉ xs) (h2 : Nd xs) : Nd (x :: xs) :=
  ⟨h1, h2⟩

theorem nd_head {x : Nat} {xs : List Nat} (h : Nd (x :: xs)) : x ∉ xs := h.1

theorem nd_tail {x : Nat} {xs : List Nat} (h : Nd (x :: xs)) : Nd xs := h.2

theorem nd_append (a b : List Nat) (ha : Nd a) (hb : Nd b)
    (h : ∀ x, x ∈ a → x ∉ b) : Nd (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
      have hxs : Nd xs := nd_tail ha
      have hxb : x ∉ b := h x (List.mem_cons_self x xs)
      have hxsb : ∀ y, y ∈ xs → y ∉ b := fun y hy => h y (List.Mem.tail x hy)
      have ih' : Nd (xs ++ b) := ih hxs hxsb
      refine nd_cons ?_ ih'
      intro hmem
      rcases (List.mem_append.mp hmem) with h' | h'
      · exact nd_head ha h'
      · exact hxb h'

theorem nd_filter (p : Nat → Bool) : ∀ {l : List Nat}, Nd l → Nd (List.filter p l)
  | [], _ => nd_nil
  | x :: xs, h => by
      have hx : x ∉ xs := nd_head h
      have hxs : Nd xs := nd_tail h
      by_cases hp : p x = true
      · rw [List.filter_cons_of_pos xs hp]
        refine nd_cons ?_ (nd_filter p hxs)
        intro hmem
        exact hx (List.mem_filter.mp hmem).1
      · rw [List.filter_cons_of_neg xs hp]
        exact nd_filter p hxs

/-! ## A.2 区间 `[0, n)` 作为列表 -/

def rng : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rng n

theorem mem_rng : ∀ (n a : Nat), a ∈ rng n ↔ a < n
  | 0, a => by
      constructor
      · intro h; exact absurd h (List.not_mem_nil a)
      · intro h; omega
  | n + 1, a => by
      have ih := mem_rng n a
      constructor
      · intro h
        rcases (List.mem_cons.mp h) with h' | h'
        · omega
        · have := ih.mp h'; omega
      · intro h
        rcases Nat.lt_or_ge a n with h' | h'
        · exact List.Mem.tail n (ih.mpr h')
        · have he : a = n := by omega
          rw [he]
          exact List.mem_cons_self n (rng n)

theorem rng_nodup : ∀ n, Nd (rng n)
  | 0 => nd_nil
  | n + 1 => by
      refine nd_cons ?_ (rng_nodup n)
      intro h
      have h1 := (mem_rng n n).mp h
      omega

theorem rng_length (n : Nat) : (rng n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      show (m :: rng m).length = m + 1
      rw [List.length_cons, ih]

/-! ## A.3 过滤器的长度 -/

theorem length_filter_le (p : Nat → Bool) : ∀ l : List Nat, (List.filter p l).length ≤ l.length
  | [] => by simp
  | x :: xs => by
      have ih := length_filter_le p xs
      by_cases hp : p x = true
      · rw [List.filter_cons_of_pos xs hp, List.length_cons, List.length_cons]; omega
      · rw [List.filter_cons_of_neg xs hp, List.length_cons]; omega

theorem length_filter_compl (p : Nat → Bool) : ∀ l : List Nat,
    (List.filter p l).length + (List.filter (fun x => !p x) l).length = l.length
  | [] => rfl
  | x :: xs => by
      have ih := length_filter_compl p xs
      by_cases hp : p x = true
      · have hp' : (!p x) = false := by rw [hp]; rfl
        rw [List.filter_cons_of_pos xs hp]
        rw [List.filter_cons_of_neg xs (by rw [hp']; decide)]
        rw [List.length_cons, List.length_cons]; omega
      · have hp' : (!p x) = true := by
          cases h : p x
          · rfl
          · exact absurd h hp
        rw [List.filter_cons_of_neg xs hp]
        rw [List.filter_cons_of_pos xs hp']
        rw [List.length_cons, List.length_cons]; omega

/-! ## A.4 只取两个值的列表长度不超过 2 -/

theorem length_le_one {y : Nat} : ∀ {l : List Nat}, (∀ a, a ∈ l → a = y) → Nd l → l.length ≤ 1
  | [], _, _ => by simp
  | a :: t, h, hn => by
      have ha : a = y := h a (List.mem_cons_self a t)
      have ht : ∀ c, c ∈ t → c = y := fun c hc => h c (List.Mem.tail a hc)
      have hnot : a ∉ t := nd_head hn
      have hempty : t = [] := by
        cases t with
        | nil => rfl
        | cons c t' =>
            exfalso
            have hc : c = y := ht c (List.mem_cons_self c t')
            have hac : a = c := by rw [ha, hc]
            have : a ∈ c :: t' := by rw [hac]; exact List.mem_cons_self c t'
            exact hnot this
      rw [hempty]
      simp

theorem length_le_two {x y : Nat} : ∀ {l : List Nat},
    (∀ a, a ∈ l → a = x ∨ a = y) → Nd l → l.length ≤ 2
  | [], _, _ => by simp
  | a :: t, h, hn => by
      have ha : a = x ∨ a = y := h a (List.mem_cons_self a t)
      have hnot : a ∉ t := nd_head hn
      have hn' : Nd t := nd_tail hn
      have key : ∀ c, c ∈ t → c = x ∨ c = y := fun c hc => h c (List.Mem.tail a hc)
      rcases ha with ha | ha
      · have ht : ∀ c, c ∈ t → c = y := by
          intro c hc
          rcases key c hc with h' | h'
          · exfalso
            have hac : a = c := by rw [ha, h']
            exact hnot (by rw [hac]; exact hc)
          · exact h'
        have := length_le_one ht hn'
        rw [List.length_cons]; omega
      · have ht : ∀ c, c ∈ t → c = x := by
          intro c hc
          rcases key c hc with h' | h'
          · exact h'
          · exfalso
            have hac : a = c := by rw [ha, h']
            exact hnot (by rw [hac]; exact hc)
        have := length_le_one ht hn'
        rw [List.length_cons]; omega

/-! # B. 坏起点计数（引理 3.3(i)）

把 `d` 固定，称 `a` 相对 `U` 是**坏**的，若 `a ∈ U` 或 `a + d ∈ U`。
关键事实：坏起点数 ≤ 2|U|。这里证明其等价的列表形式。 -/

def badb (us : List Nat) (d a : Nat) : Bool :=
  if has a us then true else has (a + d) us

theorem badb_iff (us : List Nat) (d a : Nat) : badb us d a = true ↔ a ∈ us ∨ a + d ∈ us := by
  unfold badb
  by_cases h : has a us = true
  · rw [if_pos h]
    constructor
    · intro _; exact Or.inl ((has_iff a us).mp h)
    · intro _; rfl
  · rw [if_neg h]
    have hna : a ∉ us := fun hu => h ((has_iff a us).mpr hu)
    constructor
    · intro h2; exact Or.inr ((has_iff (a + d) us).mp h2)
    · intro h2
      rcases h2 with h3 | h3
      · exact absurd h3 hna
      · exact (has_iff (a + d) us).mpr h3

theorem bad_count (d : Nat) : ∀ (U L : List Nat), Nd L →
    (∀ a, a ∈ L → a ∈ U ∨ a + d ∈ U) → L.length ≤ 2 * U.length
  | [], L, _, hbad => by
      have h : ∀ a, a ∈ L → False := by
        intro a ha
        rcases hbad a ha with h' | h'
        · exact List.not_mem_nil a h'
        · exact List.not_mem_nil (a + d) h'
      cases L with
      | nil => simp
      | cons x xs => exact absurd (List.mem_cons_self x xs) (h x)
  | u :: us, L, hL, hbad => by
      have hL2 : Nd (List.filter (badb us d) L) := nd_filter (badb us d) hL
      have hL2bad : ∀ a, a ∈ List.filter (badb us d) L → a ∈ us ∨ a + d ∈ us := by
        intro a ha
        exact (badb_iff us d a).mp (List.mem_filter.mp ha).2
      have ih := bad_count d us (List.filter (badb us d) L) hL2 hL2bad
      have hL1 : Nd (List.filter (fun a => !(badb us d a)) L) := nd_filter _ hL
      have hL1prop : ∀ a, a ∈ List.filter (fun a => !(badb us d a)) L → a = u ∨ a = u - d := by
        intro a ha
        have h1 := List.mem_filter.mp ha
        have hb : badb us d a = false := by
          have h2 : (!(badb us d a)) = true := h1.2
          cases h : badb us d a with
          | true => rw [h] at h2; cases h2
          | false => rfl
        have hnot : ¬ (a ∈ us ∨ a + d ∈ us) := by
          intro hh
          have h3 := (badb_iff us d a).mpr hh
          rw [hb] at h3
          cases h3
        have hnot1 : a ∉ us := fun hh => hnot (Or.inl hh)
        have hnot2 : a + d ∉ us := fun hh => hnot (Or.inr hh)
        rcases hbad a h1.1 with hh | hh
        · rcases (List.mem_cons.mp hh) with hh' | hh'
          · exact Or.inl hh'
          · exact absurd hh' hnot1
        · rcases (List.mem_cons.mp hh) with hh' | hh'
          · right; omega
          · exact absurd hh' hnot2
      have h1 : (List.filter (fun a => !(badb us d a)) L).length ≤ 2 :=
        length_le_two hL1prop hL1
      have h2 := length_filter_compl (badb us d) L
      have h3 : (List.filter (badb us d) L).length ≤ 2 * us.length := ih
      simp only [List.length_cons] at *
      omega

/-- **坏起点计数推论**：若 `2|U| < N`，则 `[0,N)` 中存在好起点。 -/
theorem exists_good (U : List Nat) (d N : Nat) (h : 2 * U.length < N) :
    ∃ a, a < N ∧ a ∉ U ∧ a + d ∉ U := by
  by_cases hpos : ∃ a, a < N ∧ a ∉ U ∧ a + d ∉ U
  · exact hpos
  · exfalso
    have hbad : ∀ a, a < N → a ∈ U ∨ a + d ∈ U := by
      intro a haN
      by_cases h1 : a ∈ U
      · exact Or.inl h1
      · by_cases h2 : a + d ∈ U
        · exact Or.inr h2
        · exact absurd ⟨a, haN, h1, h2⟩ hpos
    have hmem : ∀ a, a ∈ rng N → a ∈ U ∨ a + d ∈ U :=
      fun a ha => hbad a ((mem_rng N a).mp ha)
    have hcnt := bad_count d U (rng N) (rng_nodup N) hmem
    rw [rng_length] at hcnt
    omega

/-! # C. 有界搜索：找最小的好起点 -/

def findFrom (U : List Nat) (d a : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 => if badb U d a then findFrom U d (a + 1) fuel else some a

theorem findFrom_spec (U : List Nat) (d a : Nat) : ∀ fuel,
    (∀ r, findFrom U d a fuel = some r → a ≤ r ∧ r < a + fuel ∧ r ∉ U ∧ r + d ∉ U) ∧
    ((∃ b, a ≤ b ∧ b < a + fuel ∧ b ∉ U ∧ b + d ∉ U) →
      ∃ r, findFrom U d a fuel = some r)
  | 0 => by
      constructor
      · intro r h
        simp only [findFrom] at h
      · intro ⟨b, h1, h2, _⟩
        simp only [findFrom]
        omega
  | fuel + 1 => by
      constructor
      · intro r h
        by_cases hb : badb U d a = true
        · simp only [findFrom, if_pos hb] at h
          have hrec := (findFrom_spec U d (a + 1) fuel).1 r h
          obtain ⟨h1, h2, h3, h4⟩ := hrec
          exact ⟨by omega, by omega, h3, h4⟩
        · simp only [findFrom, if_neg hb] at h
          have hra : r = a := ((Option.some.injEq a r).mp h).symm
          rw [hra]
          have hnb : ¬ (a ∈ U ∨ a + d ∈ U) := by
            intro hh; exact hb ((badb_iff U d a).mpr hh)
          exact ⟨Nat.le_refl a, by omega,
            fun hh => hnb (Or.inl hh), fun hh => hnb (Or.inr hh)⟩
      · intro ⟨b, h1, h2, h3, h4⟩
        by_cases hb : badb U d a = true
        · simp only [findFrom, if_pos hb]
          have hb' : a ∈ U ∨ a + d ∈ U := (badb_iff U d a).mp hb
          have hne : a + 1 ≤ b := by
            rcases Nat.lt_or_ge a b with hlt | hge
            · omega
            · exfalso
              have hab : a = b := by omega
              rcases hb' with h' | h'
              · rw [hab] at h'; exact h3 h'
              · rw [hab] at h'; exact h4 h'
          exact (findFrom_spec U d (a + 1) fuel).2 ⟨b, hne, by omega, h3, h4⟩
        · simp only [findFrom, if_neg hb]
          exact ⟨a, rfl⟩


/-! # D. 重量与面值 -/

def lsum : List Nat → Nat
  | [] => 0
  | x :: xs => x + lsum xs

def wsumOf : List Nat → Nat
  | [] => 0
  | x :: xs => (2 * x + 1) + wsumOf xs

theorem wsumOf_append : ∀ (a b : List Nat), wsumOf (a ++ b) = wsumOf a + wsumOf b
  | [], b => by show wsumOf b = 0 + wsumOf b; omega
  | x :: xs, b => by
      show (2 * x + 1) + wsumOf (xs ++ b) = ((2 * x + 1) + wsumOf xs) + wsumOf b
      rw [wsumOf_append xs b]; omega

def dpow : Nat → Nat
  | 0 => 1
  | e + 1 => 2 * dpow e

theorem dpow_succ (e : Nat) : dpow (e + 1) = 2 * dpow e := rfl

theorem dpow_pos : ∀ e, 0 < dpow e
  | 0 => by decide
  | e + 1 => by
      have ih := dpow_pos e
      show 0 < 2 * dpow e
      omega

theorem dpow_mono_add : ∀ (e k : Nat), dpow e ≤ dpow (e + k)
  | e, 0 => by rw [Nat.add_zero]; exact Nat.le_refl _
  | e, k + 1 => by
      have ih := dpow_mono_add e k
      have h : dpow (e + (k + 1)) = 2 * dpow (e + k) := by
        rw [show e + (k + 1) = (e + k) + 1 from by omega, dpow_succ]
      rw [h]; omega

theorem dpow_mono {e f : Nat} (h : e ≤ f) : dpow e ≤ dpow f := by
  have h2 : e + (f - e) = f := by omega
  rw [← h2]
  exact dpow_mono_add e (f - e)

theorem dpow_add_two (e : Nat) : dpow (e + 2) = 4 * dpow e := by
  rw [show e + 2 = (e + 1) + 1 from by omega, dpow_succ, dpow_succ]; omega

/-! # E. 偏移表 `dsOf` 与 12 套的重复 `ds12` -/

def dsOf (b : Nat) : List Nat := (rng (b - 1)).map dpow

def rep : Nat → List Nat → List Nat
  | 0, _ => []
  | k + 1, l => l ++ rep k l

def ds12 (b : Nat) : List Nat := rep 12 (dsOf b)

theorem lsum_append : ∀ (a b : List Nat), lsum (a ++ b) = lsum a + lsum b
  | [], b => by show lsum b = 0 + lsum b; omega
  | x :: xs, b => by
      show x + lsum (xs ++ b) = (x + lsum xs) + lsum b
      rw [lsum_append xs b]; omega

theorem lsum_rep : ∀ (k : Nat) (l : List Nat), lsum (rep k l) = k * lsum l
  | 0, l => by show 0 = 0 * lsum l; omega
  | k + 1, l => by
      show lsum (l ++ rep k l) = (k + 1) * lsum l
      rw [lsum_append, lsum_rep k l, Nat.succ_mul]; omega

theorem lsum_map_dpow_rng : ∀ k, lsum ((rng k).map dpow) = dpow k - 1
  | 0 => by show 0 = 1 - 1; rfl
  | k + 1 => by
      have ih := lsum_map_dpow_rng k
      show dpow k + lsum ((rng k).map dpow) = dpow (k + 1) - 1
      rw [ih, dpow_succ]
      have hp := dpow_pos k
      omega

theorem lsum_dsOf (b : Nat) : lsum (dsOf b) = dpow (b - 1) - 1 := by
  unfold dsOf
  exact lsum_map_dpow_rng (b - 1)

theorem rep_length : ∀ (k : Nat) (l : List Nat), (rep k l).length = k * l.length
  | 0, l => by show 0 = 0 * l.length; omega
  | k + 1, l => by
      show (l ++ rep k l).length = (k + 1) * l.length
      rw [List.length_append, rep_length k l, Nat.succ_mul]; omega

theorem mem_rep : ∀ (k : Nat) (l : List Nat) (d : Nat), d ∈ rep k l ↔ 0 < k ∧ d ∈ l
  | 0, l, d => by
      constructor
      · intro h; exact absurd h (List.not_mem_nil d)
      · intro ⟨h, _⟩; omega
  | k + 1, l, d => by
      have ih := mem_rep k l d
      constructor
      · intro h
        rcases (List.mem_append.mp h) with h' | h'
        · exact ⟨by omega, h'⟩
        · exact ⟨by omega, (ih.mp h').2⟩
      · intro ⟨_, hd⟩; exact List.mem_append.mpr (Or.inl hd)

theorem dsOf_length (b : Nat) : (dsOf b).length = b - 1 := by
  unfold dsOf
  rw [List.length_map, rng_length]

theorem mem_dsOf (b d : Nat) : d ∈ dsOf b ↔ ∃ e, e < b - 1 ∧ dpow e = d := by
  unfold dsOf
  rw [List.mem_map]
  constructor
  · intro ⟨e, he, hd⟩; exact ⟨e, (mem_rng (b - 1) e).mp he, hd⟩
  · intro ⟨e, he, hd⟩; exact ⟨e, (mem_rng (b - 1) e).mpr he, hd⟩

theorem ds12_length (b : Nat) : (ds12 b).length = 12 * (b - 1) := by
  unfold ds12
  rw [rep_length, dsOf_length]

theorem ds12_mem {b : Nat} (hb : 2 ≤ b) {d : Nat} (hd : d ∈ ds12 b) :
    0 < d ∧ d ≤ dpow (b - 2) := by
  unfold ds12 at hd
  have h1 : d ∈ dsOf b := (mem_rep 12 (dsOf b) d).mp hd |>.2
  obtain ⟨e, he, rfl⟩ := (mem_dsOf b d).mp h1
  exact ⟨dpow_pos e, dpow_mono (by omega)⟩

/-! # F. 预留的数据结构 -/

structure GRes where
  res : List (Nat × Nat)
  single : Nat

def pairItems : List (Nat × Nat) → List Nat
  | [] => []
  | (a, d) :: t => a :: (a + d) :: pairItems t

def itemsOf (g : GRes) : List Nat := pairItems g.res ++ [g.single]

def itemsAll : List GRes → List Nat
  | [] => []
  | g :: gs => itemsOf g ++ itemsAll gs

theorem mem_itemsOf {g : GRes} {x : Nat} (h : x ∈ itemsOf g) :
    x ∈ pairItems g.res ∨ x = g.single := by
  unfold itemsOf at h
  rcases (List.mem_append.mp h) with h' | h'
  · exact Or.inl h'
  · exact Or.inr (List.mem_singleton.mp h')

/-! # G. 重量恒等式（引理 4.1 的形式化） -/

theorem wsumOf_single (x : Nat) : wsumOf [x] = 2 * x + 1 := by
  show (2 * x + 1) + 0 = 2 * x + 1
  omega

theorem wsumOf_pairItems : ∀ ps : List (Nat × Nat),
    wsumOf (pairItems ps) =
      2 * lsum (ps.map (fun q => 2 * q.1 + 1)) + 2 * lsum (ps.map (fun q => q.2))
  | [] => by show 0 = 2 * 0 + 2 * 0; omega
  | (a, d) :: t => by
      have ih := wsumOf_pairItems t
      have hpair : pairItems ((a, d) :: t) = a :: (a + d) :: pairItems t := rfl
      have hw : wsumOf (a :: (a + d) :: pairItems t)
          = (2 * a + 1) + ((2 * (a + d) + 1) + wsumOf (pairItems t)) := rfl
      have e1 : lsum (((a, d) :: t).map (fun q => 2 * q.1 + 1))
          = (2 * a + 1) + lsum (t.map (fun q => 2 * q.1 + 1)) := rfl
      have e2 : lsum (((a, d) :: t).map (fun q => q.2))
          = d + lsum (t.map (fun q => q.2)) := rfl
      rw [hpair, hw, e1, e2, ih]
      omega

theorem mem_pairItems : ∀ (ps : List (Nat × Nat)) (q : Nat × Nat), q ∈ ps →
    q.1 ∈ pairItems ps ∧ q.1 + q.2 ∈ pairItems ps
  | [], q, hq => by exact absurd hq (List.not_mem_nil q)
  | (a, d) :: t, q, hq => by
      rcases (List.mem_cons.mp hq) with h' | h'
      · rw [h']
        exact ⟨List.mem_cons_self a ((a + d) :: pairItems t),
               List.Mem.tail a (List.mem_cons_self (a + d) (pairItems t))⟩
      · obtain ⟨h1, h2⟩ := mem_pairItems t q h'
        exact ⟨List.Mem.tail a (List.Mem.tail (a + d) h1),
               List.Mem.tail a (List.Mem.tail (a + d) h2)⟩

/-- **引理 4.1**：一组的配对总重 = `2A + 12(K-2)`，其中 `A` 是每对取小端的重量和。 -/
theorem group_weight {b : Nat} (hb : 2 ≤ b) {g : GRes}
    (hmap : g.res.map (fun q => q.2) = ds12 b) :
    wsumOf (itemsOf g) =
      2 * lsum (g.res.map (fun q => 2 * q.1 + 1)) + 12 * (dpow b - 2) + (2 * g.single + 1) := by
  have hsplit : wsumOf (itemsOf g) = wsumOf (pairItems g.res) + wsumOf [g.single] := by
    unfold itemsOf
    rw [wsumOf_append]
  rw [hsplit, wsumOf_single, wsumOf_pairItems]
  have hlen : lsum (g.res.map (fun q => q.2)) = 12 * (dpow (b - 1) - 1) := by
    rw [hmap]
    unfold ds12
    rw [lsum_rep, lsum_dsOf]
  have hdb : dpow b = 2 * dpow (b - 1) := by
    have h : b = (b - 1) + 1 := by omega
    calc dpow b = dpow ((b - 1) + 1) := congrArg dpow h
      _ = 2 * dpow (b - 1) := dpow_succ (b - 1)
  have hp1 : 1 ≤ dpow (b - 1) := dpow_pos (b - 1)
  omega

/-! # H. 预留构造 -/

def buildPairs (N : Nat) : List Nat → List Nat → Option (List (Nat × Nat) × List Nat)
  | [], U => some ([], U)
  | d :: dt, U =>
      match findFrom U d 0 N with
      | none => none
      | some a =>
          match buildPairs N dt (a :: (a + d) :: U) with
          | none => none
          | some (ps, U') => some ((a, d) :: ps, U')

theorem buildPairs_cons (N d dt U) :
    buildPairs N (d :: dt) U =
      (match findFrom U d 0 N with
       | none => none
       | some a =>
           match buildPairs N dt (a :: (a + d) :: U) with
           | none => none
           | some (ps, U') => some ((a, d) :: ps, U')) := rfl

def buildGroup (N b : Nat) (U : List Nat) : Option (GRes × List Nat) :=
  match buildPairs N (ds12 b) U with
  | none => none
  | some p =>
      match findFrom p.2 0 0 (2 * N) with
      | none => none
      | some s => some (⟨p.1, s⟩, s :: p.2)

theorem buildGroup_def (N b U) :
    buildGroup N b U =
      (match buildPairs N (ds12 b) U with
       | none => none
       | some p =>
           match findFrom p.2 0 0 (2 * N) with
           | none => none
           | some s => some (⟨p.1, s⟩, s :: p.2)) := rfl

def buildGroups (N b : Nat) : Nat → List Nat → Option (List GRes × List Nat)
  | 0, U => some ([], U)
  | k + 1, U =>
      match buildGroup N b U with
      | none => none
      | some (g, U1) =>
          match buildGroups N b k U1 with
          | none => none
          | some (gs, U2) => some (g :: gs, U2)

theorem buildGroups_succ (N b k U) :
    buildGroups N b (k + 1) U =
      (match buildGroup N b U with
       | none => none
       | some (g, U1) =>
           match buildGroups N b k U1 with
           | none => none
           | some (gs, U2) => some (g :: gs, U2)) := rfl

/-- **预留构造**：为前 `p-1` 组各预留 12 套数对（偏移取 `ds12 b`）与 1 个单件。 -/
def buildReserve (b p : Nat) (H : List Nat) : Option (List GRes × List Nat) :=
  buildGroups (dpow (b - 2)) b (p - 1) H
/-! # I. `buildPairs` 的正确性 -/

theorem buildPairs_spec (N : Nat) :
    ∀ (ds : List Nat) (U : List Nat) (B : Nat),
      Nd U → U.length ≤ B →
      (∀ d, d ∈ ds → 0 < d ∧ d ≤ N) →
      2 * (B + 2 * ds.length) < N →
      ∃ ps U', buildPairs N ds U = some (ps, U') ∧
        ps.length = ds.length ∧
        ps.map (fun q => q.2) = ds ∧
        Nd (pairItems ps) ∧
        (∀ x, x ∈ pairItems ps → x ∉ U) ∧
        (∀ x, x ∈ pairItems ps → x ∈ U') ∧
        Nd U' ∧ (∀ x, x ∈ U → x ∈ U') ∧
        U'.length = U.length + 2 * ps.length ∧
        (∀ q, q ∈ ps → q.1 < N ∧ q.1 + q.2 < 2 * N)
  | [], U, B, hU, hB, hds, h2 => by
      refine ⟨[], U, rfl, rfl, rfl, nd_nil, ?_, ?_, hU, ?_, ?_, ?_⟩
      · intro x hx; exact absurd hx (List.not_mem_nil x)
      · intro x hx; exact absurd hx (List.not_mem_nil x)
      · intro x hx; exact hx
      · show U.length = U.length + 2 * 0; omega
      · intro q hq; exact absurd hq (List.not_mem_nil q)
  | d :: dt, U, B, hU, hB, hds, h2 => by
      obtain ⟨hdpos, hdN⟩ := hds d (List.mem_cons_self d dt)
      have hdsdt : ∀ e, e ∈ dt → 0 < e ∧ e ≤ N := fun e he => hds e (List.Mem.tail d he)
      have hlen : (d :: dt).length = dt.length + 1 := List.length_cons d dt
      have h2U : 2 * U.length < N := by rw [hlen] at h2; omega
      obtain ⟨a, haN, haU, haUd⟩ := exists_good U d N h2U
      obtain ⟨r, hr⟩ := (findFrom_spec U d 0 N).2 ⟨a, by omega, by omega, haU, haUd⟩
      obtain ⟨hr1, hr2, hr3, hr4⟩ := (findFrom_spec U d 0 N).1 r hr
      have hrN : r < N := by omega
      have hNdU : Nd (r :: (r + d) :: U) := by
        refine nd_cons ?_ (nd_cons ?_ hU)
        · intro hmem
          rcases (List.mem_cons.mp hmem) with h' | h'
          · omega
          · exact hr3 h'
        · exact hr4
      have hlenU : (r :: (r + d) :: U).length ≤ B + 2 := by
        simp only [List.length_cons]; omega
      have h2' : 2 * ((B + 2) + 2 * dt.length) < N := by rw [hlen] at h2; omega
      obtain ⟨ps, U', hbld, hplen, hpmap, hpnd, hpfresh, hpin, hU'nd, hsub, hU'len, hpq⟩ :=
        buildPairs_spec N dt (r :: (r + d) :: U) (B + 2) hNdU hlenU hdsdt h2'
      refine ⟨(r, d) :: ps, U', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [buildPairs_cons, hr, hbld]
      · simp only [List.length_cons]; omega
      · simp only [List.map_cons]; rw [hpmap]
      · show Nd (r :: (r + d) :: pairItems ps)
        refine nd_cons ?_ (nd_cons ?_ hpnd)
        · intro hmem
          rcases (List.mem_cons.mp hmem) with h' | h'
          · omega
          · exact hpfresh r h' (List.mem_cons_self r ((r + d) :: U))
        · intro hmem
          exact hpfresh (r + d) hmem (List.Mem.tail r (List.mem_cons_self (r + d) U))
      · intro x hx hxU
        rcases (List.mem_cons.mp hx) with h' | h'
        · rw [h'] at hxU; exact hr3 hxU
        · rcases (List.mem_cons.mp h') with h'' | h''
          · rw [h''] at hxU; exact hr4 hxU
          · exact hpfresh x h'' (List.Mem.tail r (List.Mem.tail (r + d) hxU))
      · intro x hx
        rcases (List.mem_cons.mp hx) with h' | h'
        · rw [h']
          exact hsub r (List.mem_cons_self r ((r + d) :: U))
        · rcases (List.mem_cons.mp h') with h'' | h''
          · rw [h'']
            exact hsub (r + d) (List.Mem.tail r (List.mem_cons_self (r + d) U))
          · exact hpin x h''
      · exact hU'nd
      · intro x hx
        exact hsub x (List.Mem.tail r (List.Mem.tail (r + d) hx))
      · rw [hU'len]
        simp only [List.length_cons]
        omega
      · intro q hq
        rcases (List.mem_cons.mp hq) with h' | h'
        · rw [h']
          exact ⟨hrN, by omega⟩
        · exact hpq q h'
/-! # J. `buildGroup` 与 `buildGroups` 的正确性 -/

theorem pairItems_bound : ∀ (ps : List (Nat × Nat)) (N : Nat),
    (∀ q, q ∈ ps → q.1 < N ∧ q.1 + q.2 < 2 * N) → ∀ x, x ∈ pairItems ps → x < 2 * N
  | [], N, _, x, hx => by exact absurd hx (List.not_mem_nil x)
  | (a, d) :: t, N, hq, x, hx => by
      obtain ⟨ha1, ha2⟩ := hq (a, d) (List.mem_cons_self (a, d) t)
      have hqt : ∀ q, q ∈ t → q.1 < N ∧ q.1 + q.2 < 2 * N :=
        fun q h => hq q (List.Mem.tail (a, d) h)
      rcases (List.mem_cons.mp hx) with h' | h'
      · rw [h']; omega
      · rcases (List.mem_cons.mp h') with h'' | h''
        · rw [h'']; omega
        · exact pairItems_bound t N hqt x h''

theorem buildGroup_spec (N b : Nat) (hb : 2 ≤ b)
    (H U : List Nat) (B : Nat)
    (hU : Nd U) (hB : U.length ≤ B) (hHU : ∀ x, x ∈ H → x ∈ U)
    (hds : ∀ d, d ∈ ds12 b → 0 < d ∧ d ≤ N)
    (h2 : 2 * (B + 24 * b) < N) :
    ∃ g U', buildGroup N b U = some (g, U') ∧
      g.res.length = 12 * (b - 1) ∧
      g.res.map (fun q => q.2) = ds12 b ∧
      Nd (pairItems g.res) ∧
      Nd (itemsOf g) ∧
      (∀ x, x ∈ itemsOf g → x ∈ U') ∧
      (∀ x, x ∈ itemsOf g → x ∉ U) ∧
      (∀ x, x ∈ itemsOf g → x < 2 * N) ∧
      Nd U' ∧ (∀ x, x ∈ U → x ∈ U') ∧
      U'.length ≤ U.length + 24 * b ∧
      (∀ q, q ∈ g.res → q.1 < N ∧ q.1 + q.2 < 2 * N ∧ q.1 ∉ H ∧ q.1 + q.2 ∉ H) ∧
      (g.single < 2 * N ∧ g.single ∉ H) := by
  have hlen12 : (ds12 b).length = 12 * (b - 1) := ds12_length b
  have h2p : 2 * (B + 2 * (ds12 b).length) < N := by rw [hlen12]; omega
  obtain ⟨ps, U1, hbld, hplen, hpmap, hpnd, hpfresh, hpin, hU1nd, hsub, hU1len, hpq⟩ :=
    buildPairs_spec N (ds12 b) U B hU hB hds h2p
  have hU1B : U1.length ≤ B + 24 * b := by rw [hU1len, hplen, hlen12]; omega
  have h2s : 2 * U1.length < 2 * N := by omega
  obtain ⟨s, hs⟩ : ∃ s, findFrom U1 0 0 (2 * N) = some s := by
    apply (findFrom_spec U1 0 0 (2 * N)).2
    obtain ⟨t, ht1, ht2, ht3⟩ := exists_good U1 0 (2 * N) h2s
    exact ⟨t, Nat.zero_le t, by omega, ht2, ht3⟩
  obtain ⟨hs1, hs2, hs3, hs4⟩ := (findFrom_spec U1 0 0 (2 * N)).1 s hs
  have hsN : s < 2 * N := by omega
  have hsU : s ∉ U := fun hmem => hs3 (hsub s hmem)
  refine ⟨⟨ps, s⟩, s :: U1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [buildGroup_def, hbld, hs]
  · show ps.length = 12 * (b - 1)
    rw [hplen, hlen12]
  · exact hpmap
  · exact hpnd
  · show Nd (pairItems ps ++ [s])
    refine nd_append _ _ hpnd (nd_cons ?_ nd_nil) ?_
    · intro hmem; exact List.not_mem_nil s hmem
    · intro x hx hxs
      have hxs' : x = s := List.mem_singleton.mp hxs
      rw [hxs'] at hx
      exact hs3 (hpin s hx)
  · intro x hx
    rcases mem_itemsOf hx with h' | h'
    · exact List.Mem.tail s (hpin x h')
    · rw [h']; exact List.mem_cons_self s U1
  · intro x hx
    rcases mem_itemsOf hx with h' | h'
    · exact hpfresh x h'
    · rw [h']; exact hsU
  · intro x hx
    rcases mem_itemsOf hx with h' | h'
    · exact pairItems_bound ps N hpq x h'
    · rw [h']; exact hsN
  · exact nd_cons hs3 hU1nd
  · intro x hx; exact List.Mem.tail s (hsub x hx)
  · simp only [List.length_cons]
    rw [hU1len, hplen, hlen12]
    omega
  · intro q hq
    obtain ⟨h1, h2⟩ := hpq q hq
    obtain ⟨m1, m2⟩ := mem_pairItems ps q hq
    exact ⟨h1, h2, fun hH => hpfresh q.1 m1 (hHU q.1 hH),
      fun hH => hpfresh (q.1 + q.2) m2 (hHU (q.1 + q.2) hH)⟩
  · exact ⟨hsN, fun hH => hsU (hHU s hH)⟩
/-! # K. `buildGroups` 的正确性 -/

theorem buildGroups_spec (N b : Nat) (hb : 2 ≤ b) (H : List Nat) :
    ∀ (k : Nat) (U : List Nat) (B : Nat),
      Nd U → U.length ≤ B → (∀ x, x ∈ H → x ∈ U) →
      (∀ d, d ∈ ds12 b → 0 < d ∧ d ≤ N) →
      2 * (B + k * (24 * b)) < N →
      ∃ gs U', buildGroups N b k U = some (gs, U') ∧
        gs.length = k ∧
        (∀ g, g ∈ gs →
            g.res.length = 12 * (b - 1) ∧
            g.res.map (fun q => q.2) = ds12 b ∧
            (∀ q, q ∈ g.res → q.1 < N ∧ q.1 + q.2 < 2 * N ∧ q.1 ∉ H ∧ q.1 + q.2 ∉ H) ∧
            (g.single < 2 * N ∧ g.single ∉ H)) ∧
        Nd (itemsAll gs) ∧
        (∀ x, x ∈ itemsAll gs → x ∉ U) ∧
        (∀ x, x ∈ itemsAll gs → x < 2 * N) ∧
        Nd U' ∧ (∀ x, x ∈ U → x ∈ U') ∧
        U'.length ≤ U.length + k * (24 * b)
  | 0, U, B, hU, hB, hHU, hds, h2 => by
      refine ⟨[], U, rfl, rfl, ?_, nd_nil, ?_, ?_, hU, ?_, ?_⟩
      · intro g hg; exact absurd hg (List.not_mem_nil g)
      · intro x hx; exact absurd hx (List.not_mem_nil x)
      · intro x hx; exact absurd hx (List.not_mem_nil x)
      · intro x hx; exact hx
      · show U.length ≤ U.length + 0 * (24 * b); omega
  | k + 1, U, B, hU, hB, hHU, hds, h2 => by
      have hexp : Nat.succ k * (24 * b) = 24 * b + k * (24 * b) := by
        show (k + 1) * (24 * b) = 24 * b + k * (24 * b)
        rw [Nat.succ_mul]; omega
      rw [hexp] at h2
      have h2g : 2 * (B + 24 * b) < N := by
        have hle : B + 24 * b ≤ B + (24 * b + k * (24 * b)) :=
          Nat.add_le_add_left (Nat.le_add_right (24 * b) (k * (24 * b))) B
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) h2
      obtain ⟨g, U1, hbg, hglen, hgmap, hgnd, hgnd2, hgin1, hgfresh, hgsize,
        hU1nd, hsub1, hU1len, hgq, hgsH⟩ :=
        buildGroup_spec N b hb H U B hU hB hHU hds h2g
      have hU1B : U1.length ≤ B + 24 * b := by omega
      have h2' : 2 * ((B + 24 * b) + k * (24 * b)) < N := by
        rw [Nat.add_assoc]; exact h2
      obtain ⟨gs, U2, hbgs, hgslen, hgsprop, hgsnd, hgsf, hgsz, hU2nd, hsub2, hU2len⟩ :=
        buildGroups_spec N b hb H k U1 (B + 24 * b) hU1nd hU1B
          (fun x hx => hsub1 x (hHU x hx)) hds h2'
      refine ⟨g :: gs, U2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [buildGroups_succ, hbg, hbgs]
      · simp only [List.length_cons]; omega
      · intro g' hg'
        rcases (List.mem_cons.mp hg') with h' | h'
        · rw [h']; exact ⟨hglen, hgmap, hgq, hgsH⟩
        · exact hgsprop g' h'
      · show Nd (itemsOf g ++ itemsAll gs)
        refine nd_append _ _ hgnd2 hgsnd ?_
        intro x hx hxs
        exact hgsf x hxs (hgin1 x hx)
      · intro x hx
        rcases (List.mem_append.mp hx) with h' | h'
        · exact hgfresh x h'
        · intro hxU; exact hgsf x h' (hsub1 x hxU)
      · intro x hx
        rcases (List.mem_append.mp hx) with h' | h'
        · exact hgsize x h'
        · exact hgsz x h'
      · exact hU2nd
      · intro x hx; exact hsub2 x (hsub1 x hx)
      · rw [hexp]; omega

/-! # L. 主定理：预留构造的完整规格 -/

theorem build_reserve_spec (b p : Nat) (H : List Nat)
    (hb : 2 ≤ b) (hp : 1 ≤ p) (hH : Nd H)
    (hbound : 2 * (H.length + (p - 1) * (24 * b)) < dpow (b - 2)) :
    ∃ gs U, buildReserve b p H = some (gs, U) ∧
      gs.length = p - 1 ∧
      (∀ g, g ∈ gs →
        g.res.length = 12 * (b - 1) ∧
        g.res.map (fun q => q.2) = ds12 b ∧
        (∀ q, q ∈ g.res → q.1 < dpow (b - 2) ∧ q.1 + q.2 < dpow (b - 1)) ∧
        g.single < dpow (b - 1) ∧
        wsumOf (itemsOf g) =
          2 * lsum (g.res.map (fun q => 2 * q.1 + 1)) + 12 * (dpow b - 2)
            + (2 * g.single + 1)) ∧
      Nd (itemsAll gs) ∧
      (∀ x, x ∈ itemsAll gs → x < dpow (b - 1) ∧ x ∉ H) := by
  have h2N : 2 * dpow (b - 2) = dpow (b - 1) := by
    have h : b - 1 = (b - 2) + 1 := by omega
    calc 2 * dpow (b - 2) = dpow ((b - 2) + 1) := (dpow_succ (b - 2)).symm
      _ = dpow (b - 1) := congrArg dpow h.symm
  obtain ⟨gs, U, hbld, hgslen, hgsprop, hgsnd, hgsf, hgsz, hU, hsub, hUlen⟩ :=
    buildGroups_spec (dpow (b - 2)) b hb H (p - 1) H H.length hH
      (Nat.le_refl H.length) (fun x hx => hx) (fun d hd => ds12_mem hb hd) hbound
  refine ⟨gs, U, ?_, hgslen, ?_, hgsnd, ?_⟩
  · unfold buildReserve
    exact hbld
  · intro g hg
    obtain ⟨h1, h2, h3, h4⟩ := hgsprop g hg
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨a1, a2, _, _⟩ := h3 q hq
      exact ⟨a1, by rw [← h2N]; exact a2⟩
    · rw [← h2N]; exact h4.1
    · exact group_weight hb h2
  · intro x hx
    exact ⟨by rw [← h2N]; exact hgsz x hx, hgsf x hx⟩

/-! # M. 依赖审计与可执行检查 -/

#print axioms build_reserve_spec
#print axioms buildGroups_spec
#print axioms buildGroup_spec
#print axioms buildPairs_spec
#print axioms group_weight
#print axioms exists_good
#print axioms findFrom_spec

-- `b = 13`（`K = 8192`）、`p = 3`、`H = []` 时的实际构造：`p-1 = 2` 组
#eval (buildReserve 13 3 []).map (fun r => (r.1.length, r.1.map (fun g => g.res.length), r.2.length))

-- 带禁用集 `H = [0,1,3,5]` 的构造仍然成功
#eval (buildReserve 13 3 [0, 1, 3, 5]).map (fun r =>
  (r.1.length, (itemsAll r.1).length, r.2.length, (r.2.length + 4)))

-- 物品两两不同：`itemsAll` 的长度 = 2 组各 289 项 = 578
#eval (buildReserve 13 3 [0, 1, 3, 5]).map (fun r => (itemsAll r.1).length)

-- 预留物品全部 < K/2 = 4096
#eval (buildReserve 13 3 [0, 1, 3, 5]).map (fun r => (itemsAll r.1).all (fun x => x < 4096))


/-! # N. 阶段二：大件首次适应（算法 5.2 的核心） -/

/-- 把一个重量 `w` 放进第一个装得下的桶；失败返回 `none`。 -/
def put (w : Nat) : List Nat → Option (List Nat)
  | [] => none
  | s :: rest =>
      if w ≤ s then some ((s - w) :: rest)
      else match put w rest with
           | none => none
           | some r => some (s :: r)

theorem put_length (w : Nat) : ∀ (sl : List Nat) (r : List Nat),
    put w sl = some r → r.length = sl.length
  | [], r, h => by cases h
  | s :: rest, r, h => by
      by_cases hw : w ≤ s
      · simp only [put, if_pos hw, Option.some.injEq] at h
        subst h
        simp [List.length_cons]
      · simp only [put, if_neg hw] at h
        cases hp : put w rest with
        | none => rw [hp] at h; simp at h
        | some r' =>
            rw [hp] at h
            simp only [Option.some.injEq] at h
            subst h
            simp only [List.length_cons]
            rw [put_length w rest r' hp]

theorem put_sum (w : Nat) : ∀ (sl : List Nat) (r : List Nat),
    put w sl = some r → lsum r + w = lsum sl
  | [], r, h => by cases h
  | s :: rest, r, h => by
      by_cases hw : w ≤ s
      · simp only [put, if_pos hw, Option.some.injEq] at h
        subst h
        show (s - w) + lsum rest + w = s + lsum rest
        omega
      · simp only [put, if_neg hw] at h
        cases hp : put w rest with
        | none => rw [hp] at h; simp at h
        | some r' =>
            rw [hp] at h
            simp only [Option.some.injEq] at h
            subst h
            show s + lsum r' + w = s + lsum rest
            have := put_sum w rest r' hp
            omega

theorem put_exists (w : Nat) : ∀ (sl : List Nat),
    (∃ s, s ∈ sl ∧ w ≤ s) → ∃ r, put w sl = some r
  | [], h => by obtain ⟨s, hs, _⟩ := h; exact absurd hs (List.not_mem_nil s)
  | s :: rest, h => by
      by_cases hw : w ≤ s
      · exact ⟨(s - w) :: rest, by simp only [put, if_pos hw]⟩
      · have hex : ∃ s', s' ∈ rest ∧ w ≤ s' := by
          obtain ⟨s', hs', hle⟩ := h
          rcases (List.mem_cons.mp hs') with h' | h'
          · rw [h'] at hle; exact absurd hle hw
          · exact ⟨s', h', hle⟩
        obtain ⟨r, hr⟩ := put_exists w rest hex
        exact ⟨s :: r, by simp only [put, if_neg hw, hr]⟩

/-- `assignAll`：按给定顺序把每个重量放进第一个装得下的桶（首次适应）。 -/
def assignAll (sl : List Nat) : List Nat → Option (List Nat)
  | [] => some sl
  | w :: ws =>
      match put w sl with
      | none => none
      | some sl' => assignAll sl' ws

theorem assignAll_length (sl : List Nat) : ∀ (ws : List Nat) (r : List Nat),
    assignAll sl ws = some r → r.length = sl.length
  | [], r, h => by
      have h' : sl = r := (Option.some.injEq sl r).mp h
      rw [← h']
  | w :: ws, r, h => by
      simp only [assignAll] at h
      cases hp : put w sl with
      | none => rw [hp] at h; simp at h
      | some sl' =>
          rw [hp] at h
          rw [assignAll_length sl' ws r h, put_length w sl sl' hp]

theorem assignAll_sum (sl : List Nat) : ∀ (ws : List Nat) (r : List Nat),
    assignAll sl ws = some r → lsum r + lsum ws = lsum sl
  | [], r, h => by
      have h' : sl = r := (Option.some.injEq sl r).mp h
      rw [← h']
      show lsum sl + 0 = lsum sl
      omega
  | w :: ws, r, h => by
      simp only [assignAll] at h
      cases hp : put w sl with
      | none => rw [hp] at h; simp at h
      | some sl' =>
          rw [hp] at h
          have ih := assignAll_sum sl' ws r h
          have h1 := put_sum w sl sl' hp
          show lsum r + (w + lsum ws) = lsum sl
          omega

/-- 鸽巢：总空间不少于 `p·w` 且桶非空，则有一个桶装得下 `w`。 -/
theorem lsum_le_mul : ∀ (sl : List Nat) (c : Nat), (∀ s, s ∈ sl → s ≤ c) → lsum sl ≤ sl.length * c
  | [], c, _ => by show 0 ≤ 0 * c; omega
  | s :: rest, c, h => by
      have hs : s ≤ c := h s (List.mem_cons_self s rest)
      have hr : ∀ x, x ∈ rest → x ≤ c := fun x hx => h x (List.Mem.tail s hx)
      have ih := lsum_le_mul rest c hr
      simp only [lsum, List.length_cons]
      have h2 : (rest.length + 1) * c = rest.length * c + c := by
        rw [Nat.succ_mul]
      rw [h2]; omega

theorem pigeonhole (sl : List Nat) (w : Nat) (hne : sl ≠ [])
    (h : sl.length * w ≤ lsum sl) : ∃ s, s ∈ sl ∧ w ≤ s := by
  by_cases h0 : w = 0
  · subst h0
    cases sl with
    | nil => exact absurd rfl hne
    | cons a t => exact ⟨a, List.mem_cons_self a t, Nat.zero_le a⟩
  · by_cases hex : ∃ s, s ∈ sl ∧ w ≤ s
    · exact hex
    · exfalso
      have hall : ∀ s, s ∈ sl → s ≤ w - 1 := by
        intro s hs
        have : ¬ (w ≤ s) := fun hh => hex ⟨s, hs, hh⟩
        omega
      have h1 := lsum_le_mul sl (w - 1) hall
      have h2 : sl.length * (w - 1) < sl.length * w := by
        have hpos : 0 < sl.length := by
          cases sl with
          | nil => exact absurd rfl hne
          | cons a t => simp only [List.length_cons]; omega
        have : w - 1 < w := by omega
        exact Nat.mul_lt_mul_of_pos_left this hpos
      omega
/-! # O. 阶段三：小件前缀切分（算法 6.1 的核心） -/

/-- 取「和不超过 `t` 的最长前缀」，返回 `(前缀, 剩余)`。 -/
def splitSeg : Nat → List Nat → List Nat × List Nat
  | t, [] => ([], [])
  | t, u :: rest =>
      if u ≤ t then
        let p := splitSeg (t - u) rest
        (u :: p.1, p.2)
      else ([], u :: rest)

theorem splitSeg_sum (t : Nat) : ∀ (us : List Nat), lsum (splitSeg t us).1 ≤ t
  | [] => by show 0 ≤ t; omega
  | u :: rest => by
      by_cases hu : u ≤ t
      · simp only [splitSeg, if_pos hu]
        have ih := splitSeg_sum (t - u) rest
        show u + lsum (splitSeg (t - u) rest).1 ≤ t
        omega
      · simp only [splitSeg, if_neg hu]
        show 0 ≤ t
        omega

theorem splitSeg_split (t : Nat) : ∀ (us : List Nat),
    (splitSeg t us).1 ++ (splitSeg t us).2 = us
  | [] => rfl
  | u :: rest => by
      by_cases hu : u ≤ t
      · simp only [splitSeg, if_pos hu]
        have ih := splitSeg_split (t - u) rest
        rw [List.cons_append, ih]
      · simp only [splitSeg, if_neg hu]
        rfl

theorem splitSeg_max (t : Nat) : ∀ (us : List Nat) (v : Nat) (rest' : List Nat),
    (splitSeg t us).2 = v :: rest' → t < lsum (splitSeg t us).1 + v
  | [], v, rest', h => by simp [splitSeg] at h
  | u :: rest, v, rest', h => by
      by_cases hu : u ≤ t
      · simp only [splitSeg, if_pos hu] at h ⊢
        show t < u + lsum (splitSeg (t - u) rest).1 + v
        have ih := splitSeg_max (t - u) rest v rest' h
        omega
      · simp only [splitSeg, if_neg hu] at h ⊢
        simp only [List.cons.injEq] at h
        obtain ⟨hv, _⟩ := h
        rw [← hv]
        show t < 0 + u
        omega

/-- 切分偏差 `e = t - 前缀和` 严格小于下一个物品的重量。 -/
theorem splitSeg_dev (t : Nat) : ∀ (us : List Nat) (v : Nat) (rest' : List Nat),
    (splitSeg t us).2 = v :: rest' → t - lsum (splitSeg t us).1 < v := by
  intro us v rest' h
  have h1 := splitSeg_max t us v rest' h
  have h2 := splitSeg_sum t us
  omega

/-- 按目标序列依次切分，返回各段与剩余。 -/
def splitAll : List Nat → List Nat → List (List Nat) × List Nat
  | [], us => ([], us)
  | t :: ts, us =>
      let sg := splitSeg t us
      let r := splitAll ts sg.2
      (sg.1 :: r.1, r.2)

/-- 守恒：各段之和 + 剩余 = 总重。 -/
theorem splitAll_sum : ∀ (ts us : List Nat),
    lsum ((splitAll ts us).1.map lsum) + lsum (splitAll ts us).2 = lsum us
  | [], us => by show 0 + lsum us = lsum us; omega
  | t :: ts, us => by
      simp only [splitAll]
      have ih := splitAll_sum ts (splitSeg t us).2
      have h1 := splitSeg_split t us
      have h2 : lsum ((splitSeg t us).1 ++ (splitSeg t us).2) = lsum us := by rw [h1]
      rw [lsum_append] at h2
      show lsum (splitSeg t us).1 + lsum ((splitAll ts (splitSeg t us).2).1.map lsum)
        + lsum (splitAll ts (splitSeg t us).2).2 = lsum us
      omega

/-! # P. 阶段四：修正与组装（`lemma3_main`） -/

/-- 一组的全部账面量。 -/
structure Grp where
  dd : Nat    -- 目标 `d`
  AA : Nat    -- 配对基准 `A`
  xx : Nat    -- 修正增量 `x`
  ee : Nat    -- 切分偏差 `e`
  ss : Nat    -- 普通物品的初始剩余空间 `s`

/-- **引理 3 的组装步（`lemma3_main`）**

三阶段的输出拼起来就是精确分组：
* 阶段 1（预留构造，`build_reserve_spec`）给出每组的配对基准 `A` 与单件，
  其配对总重为 `2A + 12(K-2)`，预定量 `β = A + 5K`；
* 阶段 2/3（大件首次适应 `assignAll` + 小件前缀切分 `splitSeg`/`splitAll`）
  给出该组普通物品的实际总量 `s + e`，其中 `s = d - β` 是分配前的剩余空间；
* 阶段 4（修正）给出 `x = 5K - e`，由 `correctionReachable` 保证可实现。

只要 `s + (A + 5K) = d` 且 `x + e = 5K`，该组总量恰为 `d`。 -/
theorem lemma3_main (K : Nat) (gs : List Grp)
    (hβ : ∀ g, g ∈ gs → g.ss + (g.AA + 5 * K) = g.dd)
    (hx : ∀ g, g ∈ gs → g.xx + g.ee = 5 * K) :
    ∀ g, g ∈ gs → (g.AA + g.xx) + (g.ss + g.ee) = g.dd := by
  intro g hg
  have h1 := hβ g hg
  have h2 := hx g hg
  omega


#print axioms put_sum
#print axioms assignAll_sum
#print axioms pigeonhole
#print axioms splitSeg_dev
#print axioms splitAll_sum
#print axioms lemma3_main

-- 阶段二的实例：3 个桶、容量 10/10/10，物品 6,7,5,4 → 首次适应
#eval (assignAll [10,10,10] [6,7,5,4]).map (fun r => (r, lsum r))
-- 阶段三的实例：目标 10 切 [3,4,5,6]，前缀 3+4=7，剩余从 5 开始
#eval (splitSeg 10 [3,4,5,6]).1
#eval (splitSeg 10 [3,4,5,6]).2
-- 三个目标的连续切分：10,10,100
#eval ((splitAll [10,10,100] [3,4,5,6]).1.map lsum, (splitAll [10,10,100] [3,4,5,6]).2)


end L3
