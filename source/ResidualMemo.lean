import ResidualPrune

namespace BurningVerified.Volume

/-- A key contains the actual remaining table and the actual residual
    vertices, not just the number of rows or number of residual vertices. -/
abbrev FailureCache (n : ℕ) := List (List (TaggedRow n) × Finset (Fin n))
def CacheOK {n : ℕ} (cache : FailureCache n) : Prop :=
  ∀ key∈cache,residualSearch key.1 key.2=none

theorem CacheOK.add {n : ℕ} (cache : FailureCache n) (P : CacheOK cache)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) (H : residualSearch rows U=none) :
    CacheOK ((rows,U)::cache) := by
  intro x E
  rcases List.mem_cons.mp E with A|B
  · subst x
    exact H
  · exact P x B

structure MemoResult (n : ℕ) (β : Type) where
  answer : Option β
  nodes : ℕ
  cache : FailureCache n

def memoScan {n : ℕ} {α β : Type} (f : α → FailureCache n → MemoResult n β) :
    List α → FailureCache n → MemoResult n β
  | [], C => ⟨none,0,C⟩
  | a::as,C =>
    let R := f a C
    match R.answer with
    | some _ => R
    | none =>
      let S := memoScan f as R.cache
      ⟨S.answer,R.nodes+S.nodes,S.cache⟩

theorem memoScan_compare {n : ℕ} {α β : Type} (f : α → FailureCache n → MemoResult n β)
    (g : α → Option β × ℕ) (xs : List α) (C : FailureCache n) (V : CacheOK C)
    (H : ∀ x∈xs,∀ D,CacheOK D →
      (f x D).answer=(g x).1 ∧ (f x D).nodes≤(g x).2 ∧ CacheOK (f x D).cache) :
    (memoScan f xs C).answer=(measuredFirst g xs).1 ∧
      (memoScan f xs C).nodes≤(measuredFirst g xs).2 ∧
      CacheOK (memoScan f xs C).cache := by
  induction xs generalizing C with
  | nil => exact ⟨rfl,le_rfl,V⟩
  | cons x xs I =>
    obtain ⟨A,B,G⟩ := H x (by simp) C V
    cases E : (g x).1 with
    | none =>
      have F : (f x C).answer=none := A.trans E
      obtain ⟨J,K,L⟩ := I (f x C).cache G (fun y Y => H y (by simp [Y]))
      simp only [memoScan,measuredFirst,E,F]
      exact ⟨J,Nat.add_le_add B K,L⟩
    | some b =>
      have F : (f x C).answer=some b := A.trans E
      simp only [memoScan,measuredFirst,E,F]
      exact ⟨True.intro,B,G⟩

theorem residualPruned_positive {n : ℕ} (cut : ResidualCut n)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    1≤(residualPruned cut rows U).2 := by
  cases rows <;> simp [residualPruned]
  split <;> omega

/-- Memoize only failures. No positive witness is inserted: identical
    first-success behaviour therefore remains directly checkable. -/
def residualMemo {n : ℕ} (cut : ResidualCut n) :
    List (TaggedRow n) → Finset (Fin n) → FailureCache n → MemoResult n (List (Fin n))
  | [],U,C => ⟨if U=∅ then some [] else none,1,C⟩
  | row::rows,U,C =>
    if (row::rows,U)∈C then ⟨none,1,C⟩
    else if cut (row::rows) U then ⟨none,1,(row::rows,U)::C⟩
    else
      let S := memoScan (fun c D =>
        let R := residualMemo cut rows (U\c.2) D
        ⟨R.answer.map (c.1::·),R.nodes,R.cache⟩) row C
      ⟨S.answer,1+S.nodes,if S.answer.isNone then (row::rows,U)::S.cache else S.cache⟩

theorem residualMemo_compare {n : ℕ} (cut : ResidualCut n) (H : SafeCut cut)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) (C : FailureCache n) (V : CacheOK C) :
    (residualMemo cut rows U C).answer=(residualPruned cut rows U).1 ∧
      (residualMemo cut rows U C).nodes≤(residualPruned cut rows U).2 ∧
      CacheOK (residualMemo cut rows U C).cache := by
  induction rows generalizing U C with
  | nil => exact ⟨rfl,le_rfl,V⟩
  | cons row rows I =>
    by_cases M : (row::rows,U)∈C
    · rw [residualMemo,if_pos M]
      exact ⟨((residualPruned_eq cut H _ _).trans (V _ M)).symm,
        residualPruned_positive _ _ _,V⟩
    · by_cases K : cut (row::rows) U=true
      · rw [residualMemo,if_neg M,if_pos K,residualPruned,if_pos K]
        exact ⟨rfl,le_rfl,CacheOK.add C V (row::rows) U (H _ _ K)⟩
      · rw [residualMemo,if_neg M,if_neg K,residualPruned,if_neg K]
        let f := fun (c : Fin n × Finset (Fin n)) D =>
          let R := residualMemo cut rows (U\c.2) D
          (⟨R.answer.map (c.1::·),R.nodes,R.cache⟩ : MemoResult n (List (Fin n)))
        let g := fun c : Fin n × Finset (Fin n) =>
          let R := residualPruned cut rows (U\c.2)
          (R.1.map (c.1::·),R.2)
        obtain ⟨A,B,T⟩ := memoScan_compare f g row C V (fun c _ D DOK => by
          obtain ⟨P,Q,T⟩ := I (U\c.2) D DOK
          exact ⟨congrArg (Option.map (c.1::·)) P,Q,T⟩)
        refine ⟨A,Nat.add_le_add_left B 1,?_⟩
        change CacheOK (if (memoScan f row C).answer.isNone
          then (row::rows,U)::(memoScan f row C).cache else (memoScan f row C).cache)
        cases E : (memoScan f row C).answer with
        | some xs => simpa [E] using T
        | none =>
          have J : (residualPruned cut (row::rows) U).1=none := by
            rw [residualPruned,if_neg K]
            exact A.symm.trans E
          have P : residualSearch (row::rows) U=none :=
            (residualPruned_eq cut H _ _).symm.trans J
          simpa [E] using CacheOK.add (memoScan f row C).cache T (row::rows) U P

theorem residualMemo_eq {n : ℕ} (cut : ResidualCut n) (H : SafeCut cut)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    (residualMemo cut rows U []).answer=residualSearch rows U :=
  (residualMemo_compare cut H rows U [] (by simp [CacheOK])).1.trans
    (residualPruned_eq cut H rows U)

#print axioms memoScan_compare
#print axioms residualMemo_compare
#print axioms residualMemo_eq
end BurningVerified.Volume
