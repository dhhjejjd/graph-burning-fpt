import ResidualMemo

namespace BurningVerified.Volume

/-- Outer none is unknown. Some none is a proved negative answer.
    The remaining fuel counts recursive node entries, not elapsed time. -/
structure LimitResult (β : Type) where
  answer : Option (Option β)
  remaining : ℕ

def LimitResult.Valid {β : Type} (R : LimitResult β) (old : Option β) (fuel : ℕ) : Prop :=
  R.remaining≤fuel ∧ ∀ q,R.answer=some q → q=old

def LimitResult.map {α β : Type} (f : α → β) (R : LimitResult α) : LimitResult β :=
  ⟨R.answer.map (Option.map f),R.remaining⟩

theorem LimitResult.map_valid {α β : Type} (f : α → β) (R : LimitResult α) (old : Option α)
    (fuel : ℕ) (V : R.Valid old fuel) : (R.map f).Valid (old.map f) fuel := by
  refine ⟨V.1,?_⟩
  intro q E
  cases F : R.answer with
  | none => simp [LimitResult.map,F] at E
  | some a =>
    have H : a.map f=q := Option.some.inj (by simpa only [LimitResult.map,F,Option.map_some] using E)
    exact H.symm.trans (congrArg (Option.map f) (V.2 a F))

def limitedScan {α β : Type} (f : α → ℕ → LimitResult β) :
    List α → ℕ → LimitResult β
  | [], fuel => ⟨some none,fuel⟩
  | a::as, fuel =>
    let R := f a fuel
    match R.answer with
    | some none => limitedScan f as R.remaining
    | _ => R

theorem limitedScan_valid {α β : Type} (f : α → ℕ → LimitResult β)
    (g : α → Option β × ℕ) (xs : List α) (fuel : ℕ)
    (H : ∀ a∈xs,∀ b,(f a b).Valid (g a).1 b) :
    (limitedScan f xs fuel).Valid (measuredFirst g xs).1 fuel := by
  induction xs generalizing fuel with
  | nil => simp [limitedScan,measuredFirst,LimitResult.Valid]
  | cons a as I =>
    have A := H a (by simp) fuel
    cases E : (f a fuel).answer with
    | none =>
      simp only [limitedScan,E]
      exact ⟨A.1,by simp [E]⟩
    | some q =>
      have G : (g a).1=q := (A.2 q E).symm
      cases q with
      | none =>
        have T := I (f a fuel).remaining (fun x X => H x (by simp [X]))
        simp only [limitedScan,E,measuredFirst,G]
        exact ⟨T.1.trans A.1,T.2⟩
      | some x =>
        simp only [limitedScan,measuredFirst,E,G]
        exact ⟨A.1,fun q Q => (Option.some.inj (E.symm.trans Q)).symm⟩

theorem limitedScan_full {α β : Type} (f : α → ℕ → LimitResult β)
    (g : α → Option β × ℕ) (xs : List α) (fuel : ℕ)
    (H : ∀ a∈xs,∀ b,(g a).2≤b →
        f a b=⟨some (g a).1,b-(g a).2⟩)
    (K : (measuredFirst g xs).2≤fuel) :
    limitedScan f xs fuel=⟨some (measuredFirst g xs).1,fuel-(measuredFirst g xs).2⟩ := by
  induction xs generalizing fuel with
  | nil => simp [limitedScan,measuredFirst]
  | cons a as I =>
    cases E : (g a).1 with
    | none =>
      have T : (g a).2+(measuredFirst g as).2≤fuel := by
        simpa only [measuredFirst,E] using K
      have A := H a (by simp) fuel (by omega)
      have Q := I (fuel-(g a).2) (fun x X => H x (by simp [X])) (by omega)
      simp only [limitedScan,A,E,measuredFirst]
      rw [Q]
      congr 1
      omega
    | some b =>
      have J : (g a).2≤fuel := by simpa [measuredFirst,E] using K
      have A := H a (by simp) fuel J
      simp only [limitedScan,A,E,measuredFirst]

def residualLimited {n : ℕ} (cut : ResidualCut n) :
    List (TaggedRow n) → Finset (Fin n) → ℕ → LimitResult (List (Fin n))
  | _,_,0 => ⟨none,0⟩
  | [],U,fuel+1 => ⟨some (if U=∅ then some [] else none),fuel⟩
  | row::rows,U,fuel+1 =>
    if cut (row::rows) U then ⟨some none,fuel⟩
    else limitedScan (fun c b => (residualLimited cut rows (U\c.2) b).map (c.1::·)) row fuel

theorem residualLimited_valid {n : ℕ} (cut : ResidualCut n)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) (fuel : ℕ) :
    (residualLimited cut rows U fuel).Valid (residualPruned cut rows U).1 fuel := by
  induction rows generalizing U fuel with
  | nil =>
    cases fuel <;> simp [residualLimited,residualPruned,LimitResult.Valid]
  | cons row rows I =>
    cases fuel with
    | zero => simp [residualLimited,LimitResult.Valid]
    | succ fuel =>
      by_cases C : cut (row::rows) U=true
      · simp [residualLimited,residualPruned,C,LimitResult.Valid,Nat.le_succ]
      · simp only [residualLimited,if_neg C,residualPruned]
        let f := fun (a : Fin n × Finset (Fin n)) b =>
          (residualLimited cut rows (U\a.2) b).map (a.1::·)
        let g := fun a : Fin n × Finset (Fin n) =>
          let R := residualPruned cut rows (U\a.2)
          (R.1.map (a.1::·),R.2)
        have P := limitedScan_valid f g row fuel
          (fun a _ b => LimitResult.map_valid _ _ _ _ (I (U\a.2) b))
        exact ⟨P.1.trans (Nat.le_succ _),P.2⟩

theorem residualLimited_full {n : ℕ} (cut : ResidualCut n)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) (fuel : ℕ)
    (B : (residualPruned cut rows U).2≤fuel) :
    residualLimited cut rows U fuel =
      ⟨some (residualPruned cut rows U).1,fuel-(residualPruned cut rows U).2⟩ := by
  induction rows generalizing U fuel with
  | nil =>
    cases fuel with
    | zero => simp [residualPruned] at B
    | succ fuel => simp [residualLimited,residualPruned]
  | cons row rows I =>
    cases fuel with
    | zero =>
      have J := residualPruned_positive cut (row::rows) U
      omega
    | succ fuel =>
      by_cases C : cut (row::rows) U=true
      · simp [residualLimited,residualPruned,C]
      · simp only [residualPruned,if_neg C] at B
        simp only [residualLimited,if_neg C,residualPruned]
        let f := fun (c : Fin n × Finset (Fin n)) b =>
          (residualLimited cut rows (U\c.2) b).map (c.1::·)
        let g := fun c : Fin n × Finset (Fin n) =>
          let R := residualPruned cut rows (U\c.2)
          (R.1.map (c.1::·),R.2)
        have K : (measuredFirst g row).2≤fuel := by
          change 1+(measuredFirst g row).2≤fuel+1 at B
          omega
        have P := limitedScan_full f g row fuel (fun c _ b T => by
          change (residualPruned cut rows (U\c.2)).2≤b at T
          simpa [f,g,LimitResult.map] using congrArg (LimitResult.map (c.1::·)) (I _ _ T)) K
        rw [show limitedScan f row fuel=⟨some (measuredFirst g row).1,fuel-(measuredFirst g row).2⟩ from P]
        congr 1
        change fuel-(measuredFirst g row).2 = fuel+1-(1+(measuredFirst g row).2)
        omega

theorem residualLimited_conclusive {n : ℕ} (cut : ResidualCut n) (P : SafeCut cut)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) (fuel : ℕ)
    (answer : Option (List (Fin n)))
    (H : (residualLimited cut rows U fuel).answer=some answer) :
    answer=residualSearch rows U :=
  ((residualLimited_valid cut rows U fuel).2 answer H).trans (residualPruned_eq cut P rows U)

#print axioms limitedScan_valid
#print axioms residualLimited_conclusive
#print axioms residualLimited_full
end BurningVerified.Volume
