import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

namespace BurningOrdinary

/-- Items are not identified with their weights: in the graph application
    the item is the actual radius. -/
def mass {α : Type*} (w : α → ℕ) (xs : List α) : ℕ := (xs.map w).sum

@[simp] theorem mass_nil {α} (w : α → ℕ) : mass w [] = 0 := rfl

@[simp] theorem mass_cons {α} (w : α → ℕ) (x : α) (xs : List α) :
    mass w (x :: xs) = w x + mass w xs := rfl

@[simp] theorem mass_append {α} (w : α → ℕ) (xs ys : List α) :
    mass w (xs ++ ys) = mass w xs + mass w ys := by
  simp [mass]

/-- Longest prefix affordable under the given budget, computed on actual items. -/
def cut {α : Type*} (w : α → ℕ) : ℕ → List α → List α × List α
  | _, [] => ([], [])
  | b, x :: xs =>
    if w x ≤ b then
      let (pre, post) := cut w (b-w x) xs
      (x :: pre, post)
    else ([], x :: xs)

/-- The stopping witness is the actual next item, not a statement about a
    numerical surrogate. -/
theorem cut_spec {α} (w : α → ℕ) (xs : List α) (b : ℕ) :
    let (pre, post) := cut w b xs
    pre ++ post = xs ∧ mass w pre ≤ b ∧
      ∀ x tail, post = x :: tail → b - mass w pre < w x := by
  induction xs generalizing b with
  | nil => simp [cut]
  | cons x xs ih =>
    by_cases h : w x ≤ b
    · cases E : cut w (b-w x) xs with
      | mk pre post =>
        have H := ih (b-w x)
        rw [E] at H
        rcases H with ⟨part, le, stop⟩
        simp only [cut, if_pos h, E, List.cons_append, mass_cons]
        refine ⟨congrArg (x :: ·) part, by omega, ?_⟩
        intro y tail he
        have J := stop y tail he
        omega
    · simp [cut, h]
      omega

/-- Executable carry version of cuts at cumulative targets. -/
def smallGroups {α : Type*} (w : α → ℕ) :
    List ℕ → ℕ → List α → List (List α × ℕ)
  | [], _, _ => []
  | b :: bs, c, xs =>
    let (pre, post) := cut w (b+c) xs
    let c' := b+c - mass w pre
    (pre,c') :: smallGroups w bs c' post

/-- Exact output invariant. At each group the remaining carry records the
    nonnegative prefix deficit, and at the end it is exactly zero. -/
inductive SmallOK {α : Type*} (w : α → ℕ) (bound : ℕ) :
    ℕ → List ℕ → List (List α × ℕ) → Prop
  | nil : SmallOK w bound 0 [] []
  | cons {c b c' : ℕ} {bs : List ℕ} {pre : List α} {out : List (List α × ℕ)}
      (hb : c' < bound)
      (bal : mass w pre + c' = b+c)
      (rest : SmallOK w bound c' bs out) :
      SmallOK w bound c (b :: bs) ((pre,c') :: out)

theorem smallGroups_spec {α} (w : α → ℕ) (bound : ℕ) (hb : 0 < bound)
    (positive : ∀ a, 0 < w a) (bs : List ℕ) (c : ℕ) (xs : List α)
    (total : mass w xs = bs.sum+c) (empty : bs = [] → c = 0) (wbound : ∀ a ∈ xs, w a < bound) :
    let out := smallGroups w bs c xs
    (out.map Prod.fst).flatten = xs ∧ SmallOK w bound c bs out := by
  induction bs generalizing c xs with
  | nil =>
    have hc := empty rfl
    cases xs with
    | nil =>
      subst c
      exact ⟨rfl, SmallOK.nil⟩
    | cons x xs =>
      have hx := positive x
      simp at total
      omega
  | cons b bs ih =>
    cases E : cut w (b+c) xs with
    | mk pre post =>
      have H := cut_spec w xs (b+c)
      rw [E] at H
      rcases H with ⟨part, le, stop⟩
      let c' := b+c - mass w pre
      have bal : mass w pre + c' = b+c := by dsimp [c']; omega
      have htotal : mass w post = bs.sum+c' := by
        rw [← part, mass_append, List.sum_cons] at total
        omega
      have postbound : ∀ a ∈ post, w a < bound := by
        intro a ha
        apply wbound a
        rw [← part]
        exact List.mem_append_right _ ha
      have cBound : c' < bound := by
        cases post with
        | nil => simp at htotal; omega
        | cons x tl => exact lt_trans (stop x tl rfl) (postbound x (by simp))
      have empty' : bs = [] → c' = 0 := by
        intro Hbs
        cases post with
        | nil => simp at htotal; omega
        | cons x tl =>
          have Hstop := stop x tl rfl
          have Htot : w x + mass w tl = c' := by simpa [Hbs] using htotal
          change c' < w x at Hstop
          omega
      have ⟨flat, ok⟩ := ih c' post htotal empty' postbound
      simp only [smallGroups, E, List.map_cons, List.flatten_cons]
      rw [flat]
      exact ⟨part, SmallOK.cons cBound bal ok⟩

/-- Difference of consecutive carries, with signs retained. -/
theorem signed_error {α} (w : α → ℕ) {bound c b c'} {pre : List α}
    {bs : List ℕ} {out : List (List α × ℕ)}
    (hb : c < bound)
    (ok : SmallOK w bound c (b::bs) ((pre,c')::out)) :
    - (bound : ℤ) < (mass w pre : ℤ) - b ∧
      (mass w pre : ℤ) - b < bound ∧
      (mass w pre : ℤ) - b = (c : ℤ) - c' := by
  cases ok with
  | cons hb' bal rest =>
    omega

/-- Pay once, returning the position of the first affordable bin. -/
def debit (price : ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b :: bs =>
    if price ≤ b then some (0, (b-price)::bs)
    else (debit price bs).map (fun (i, cs) => (i+1,b::cs))

inductive FirstDebit (price : ℕ) : List ℕ → ℕ → List ℕ → Prop
  | here {b : ℕ} {bs : List ℕ} (h : price ≤ b) :
      FirstDebit price (b::bs) 0 ((b-price)::bs)
  | there {b i : ℕ} {bs cs : List ℕ} (h : b < price)
      (rec : FirstDebit price bs i cs) :
      FirstDebit price (b::bs) (i+1) (b::cs)

theorem debit_sound (price : ℕ) (bs : List ℕ) {i cs}
    (hd : debit price bs = some (i,cs)) : FirstDebit price bs i cs := by
  induction bs generalizing i cs with
  | nil => simp [debit] at hd
  | cons b bs ih =>
    by_cases hb : price ≤ b
    · simp [debit,hb] at hd
      rcases hd with ⟨rfl,rfl⟩
      exact FirstDebit.here hb
    · cases E : debit price bs with
      | none => simp [debit,hb,E] at hd
      | some out =>
        rcases out with ⟨j,ds⟩
        simp [debit,hb,E] at hd
        rcases hd with ⟨rfl,rfl⟩
        exact FirstDebit.there (by omega) (ih E)

theorem debit_inv {price : ℕ} {bs cs : List ℕ} {i : ℕ}
    (ok : FirstDebit price bs i cs) :
    cs.length = bs.length ∧ cs.sum + price = bs.sum ∧ i < bs.length := by
  induction ok with
  | here h => simp; omega
  | there h rec ih =>
    rcases ih with ⟨len,bal,hi⟩
    simp
    omega

theorem debit_none_iff (price : ℕ) (bs : List ℕ) :
    debit price bs = none ↔ ∀ x ∈ bs, x < price := by
  induction bs with
  | nil => simp [debit]
  | cons b bs ih =>
    by_cases hb : price ≤ b
    · simp [debit,hb,Nat.not_lt.mpr hb]
    · have bl : b < price := by omega
      simpa [debit,hb,bl] using ih

theorem sum_le_of_pointwise (price : ℕ) (bs : List ℕ)
    (hb : ∀ x ∈ bs, x ≤ price) : bs.sum ≤ bs.length * price := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have ht := ih (fun x hx => hb x (by simp [hx]))
    have h := hb b (by simp)
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem debit_exists_of_total (price : ℕ) (bs : List ℕ)
    (enough : bs.length * price < bs.sum) : ∃ i cs, debit price bs = some (i,cs) := by
  cases E : debit price bs with
  | some out => exact ⟨out.1,out.2,by cases out; rfl⟩
  | none =>
    have H := (debit_none_iff price bs).mp E
    exact False.elim (Nat.not_lt_of_ge (sum_le_of_pointwise price bs fun x hx => (H x hx).le) enough)

/-- Deterministic placement of the requested prefix of the item stream. -/
def largeGroups {α : Type*} (w : α → ℕ) :
    List α → List ℕ → Option (List (α × ℕ) × List ℕ)
  | [], bs => some ([],bs)
  | a::as, bs =>
      match debit (w a) bs with
      | none => none
      | some (i, cs) =>
        match largeGroups w as cs with
        | none => none
        | some (rest,ds) => some ((a,i)::rest, ds)


inductive LargeOK {α : Type*} (w : α → ℕ) :
    List α → List ℕ → List (α × ℕ) → List ℕ → Prop
  | nil (bs) : LargeOK w [] bs [] bs
  | cons {a : α} {as : List α} {bs cs ds : List ℕ} {i : ℕ}
      {rest : List (α × ℕ)}
      (d : FirstDebit (w a) bs i cs)
      (later : LargeOK w as cs rest ds) :
      LargeOK w (a::as) bs ((a,i)::rest) ds

def TailSupply {α : Type*} (w : α → ℕ) (p tailMass : ℕ) :
    List α → Prop
  | [] => True
  | a :: as => p * w a < mass w (a :: as) + tailMass ∧ TailSupply w p tailMass as

theorem largeGroups_spec {α} (w : α → ℕ) (tailMass : ℕ) (as : List α) (bs : List ℕ)
    (total : bs.sum = mass w as + tailMass)
    (supply : TailSupply w bs.length tailMass as) :
    ∃ out ds, largeGroups w as bs = some (out,ds) ∧
      LargeOK w as bs out ds ∧ ds.sum = tailMass ∧ ds.length = bs.length := by
  induction as generalizing bs with
  | nil =>
    exact ⟨[],bs,rfl,LargeOK.nil bs, by simpa using total,rfl⟩
  | cons a as ih =>
    obtain ⟨head,tail⟩ := supply
    obtain ⟨i,cs,E⟩ := debit_exists_of_total (w a) bs (by rwa [total])
    have d := debit_sound _ _ E
    obtain ⟨len,bal,_⟩ := debit_inv d
    have newTotal : cs.sum = mass w as + tailMass := by
      simp only [mass_cons] at total
      omega
    obtain ⟨rest,ds,R,ok,finMass,finLen⟩ := ih cs newTotal (by rw [len]; exact tail)
    exact ⟨(a,i)::rest,ds,by simp [largeGroups,E,R],LargeOK.cons d ok,finMass,finLen.trans len⟩

theorem large_actual_items {α} (w : α → ℕ) {as : List α} {bs out ds}
    (ok : LargeOK w as bs out ds) :
    out.map Prod.fst = as ∧ ∀ z ∈ out, z.2 < bs.length := by
  induction ok with
  | nil => simp
  | cons d later ih =>
    obtain ⟨len,_,pos⟩ := debit_inv d
    obtain ⟨items,bound⟩ := ih
    refine ⟨by simp [items], ?_⟩
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact pos
    · rw [← len]
      exact bound z hz

def budgetAt (bs : List ℕ) (i : ℕ) : ℕ := (bs[i]?).getD 0

theorem debit_at {w : ℕ} {bs cs : List ℕ} {i : ℕ}
    (d : FirstDebit w bs i cs) (j : ℕ) :
    budgetAt cs j + (if j=i then w else 0) = budgetAt bs j := by
  induction d generalizing j with
  | here h =>
    cases j <;> simp [budgetAt]
    omega
  | there h d ih =>
    cases j with
    | zero => simp [budgetAt]
    | succ j =>
      simpa [budgetAt, Nat.succ_eq_add_one] using ih j

/-- The actual large radii credited to a given bin. -/
def charged {α : Type*} (out : List (α × ℕ)) (i : ℕ) : List α :=
  (out.filter (fun z => z.2 == i)).map Prod.fst

theorem large_at {α} (w : α → ℕ) {xs : List α} {bs cs out}
    (ok : LargeOK w xs bs out cs) (i : ℕ) :
    budgetAt cs i + mass w (charged out i) = budgetAt bs i := by
  induction ok with
  | nil => simp [charged]
  | @cons a as bs cs ds j rest d later ih =>
    have dd := debit_at d i
    unfold charged at *
    simp only [List.filter_cons] 
    split <;> rename_i E
    · have h := (beq_iff_eq.mp E).symm
      simp only [List.map_cons, mass_cons]
      rw [if_pos h] at dd
      omega
    · have h : i ≠ j := by
        intro h
        apply E
        exact beq_iff_eq.mpr h.symm
      rw [if_neg h] at dd
      omega

def selectedAt {α : Type*} (out : List (List α × ℕ)) (i : ℕ) : List α :=
  ((out[i]?).map Prod.fst).getD []

/-- Carry entering cut j; at the first bin it is the input carry. -/
def carryAt {α : Type*} (out : List (List α × ℕ)) (c : ℕ) (j : ℕ) : ℕ :=
  match j with
  | 0 => c
  | j+1 => ((out[j]?).map Prod.snd).getD 0

theorem small_at {α} (w : α → ℕ) {bound c bs out}
    (ok : SmallOK w bound c bs out) (i : ℕ) :
    mass w (selectedAt out i) + carryAt out c (i+1) =
      budgetAt bs i + carryAt out c i := by
  induction ok generalizing i with
  | nil => cases i <;> simp [selectedAt,carryAt,budgetAt]
  | cons hc bal rest ih =>
    cases i with
    | zero => simpa [selectedAt,carryAt,budgetAt] using bal
    | succ i =>
      have H := ih i
      cases i <;> simpa [selectedAt,carryAt,budgetAt] using H

theorem carry_bound {α} (w : α → ℕ) {bound c bs out}
    (ok : SmallOK w bound c bs out) (h : c < bound) (i : ℕ) :
    carryAt out c i < bound := by
  induction ok generalizing i with
  | nil => cases i <;> simpa [carryAt] using h
  | cons hc bal rest ih =>
    cases i with
    | zero => exact h
    | succ i =>
      have H := ih hc i
      cases i <;> simpa [carryAt] using H

theorem last_carry_zero {α} (w : α → ℕ) {bound c bs out}
    (ok : SmallOK w bound c bs out) :
    out.length = bs.length ∧ carryAt out c bs.length = 0 := by
  induction ok with
  | nil => simp [carryAt]
  | cons hc bal rest ih =>
    obtain ⟨len,last⟩ := ih
    constructor
    · simp [len]
    · simp only [List.length_cons]
      rename_i c b c' bs pre out
      cases h : bs.length <;> simpa [carryAt,h] using last

/-- After both phases a bin's actual ordinary radii have its initial
    net target plus the signed difference of the two adjacent carries. -/
theorem ordinary_at {α} (w : α → ℕ) {bound c xs bs cs placed out}
    (L : LargeOK w xs bs placed cs) (S : SmallOK w bound c cs out) (i : ℕ) :
    (mass w (charged placed i ++ selectedAt out i) : ℤ) =
      (budgetAt bs i : ℤ) + carryAt out c i - carryAt out c (i+1) := by
  have a := large_at w L i
  have b := small_at w S i
  rw [mass_append]
  omega

/-- This is the item-level contract needed for reserve recovery. -/
theorem with_reserve_at {α} (w : α → ℕ) {bound c xs bs cs placed out}
    (L : LargeOK w xs bs placed cs) (S : SmallOK w bound c cs out)
    (i nominal target : ℕ) (reserve : List α)
    (net : budgetAt bs i + nominal = target)
    (adjust : mass w reserve + carryAt out c i = nominal + carryAt out c (i+1)) :
    mass w ((charged placed i ++ selectedAt out i) ++ reserve) = target := by
  have a := ordinary_at w L S i
  rw [mass_append]
  omega

#print axioms ordinary_at
#print axioms with_reserve_at
#print axioms last_carry_zero
#print axioms debit_sound
#print axioms largeGroups_spec
#print axioms large_actual_items

#print axioms cut_spec
#print axioms smallGroups_spec
#print axioms signed_error
end BurningOrdinary
