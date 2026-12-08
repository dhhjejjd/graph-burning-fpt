import CappedWide

namespace BurningVerified.Volume

theorem limitedScan_unknown_zero {α β : Type} (f : α→ℕ→LimitResult β)
    (xs : List α) (fuel : ℕ)
    (H : ∀ a∈xs,∀ b,(f a b).answer=none → (f a b).remaining=0)
    (E : (limitedScan f xs fuel).answer=none) :
    (limitedScan f xs fuel).remaining=0 := by
  induction xs generalizing fuel with
  | nil => simp [limitedScan] at E
  | cons a xs I =>
    cases C : (f a fuel).answer with
    | none => simpa [limitedScan,C] using H a (by simp) fuel C
    | some q =>
      cases q with
      | some b => simp [limitedScan,C] at E
      | none =>
        have X : (limitedScan f xs (f a fuel).remaining).answer=none := by
          simpa [limitedScan,C] using E
        simpa [limitedScan,C] using I (f a fuel).remaining (fun y Y => H y (by simp [Y])) X

theorem residualLimited_unknown_zero {n : ℕ} (cut : ResidualCut n)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) (fuel : ℕ)
    (E : (residualLimited cut rows U fuel).answer=none) :
    (residualLimited cut rows U fuel).remaining=0 := by
  induction rows generalizing U fuel with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ k => simp [residualLimited] at E
  | cons row rows I =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      by_cases C : cut (row::rows) U=true
      · simp [residualLimited,C] at E
      · simp only [residualLimited,if_neg C] at E ⊢
        let f := fun (a : Fin n × Finset (Fin n)) b =>
          (residualLimited cut rows (U\a.2) b).map (a.1::·)
        exact limitedScan_unknown_zero f row fuel (fun a _ b P => by
          have Q : (residualLimited cut rows (U\a.2) b).answer=none := by
            cases X : (residualLimited cut rows (U\a.2) b).answer with
            | none => rfl
            | some x => simp [f,LimitResult.map,X] at P
          exact I _ _ Q) E

#print axioms residualLimited_unknown_zero
end BurningVerified.Volume

namespace BurningVerified.Named
open Volume HistoryEngine

theorem RawInput.limitedNames_unknown_zero (A : RawInput) (k fuel : ℕ)
    (w : Option (Fin A.names.size → ℕ)) (E : (A.limitedNames k fuel w).answer=none) :
    (A.limitedNames k fuel w).remaining=0 := by
  by_cases B : 0<A.names.size
  · simp only [RawInput.limitedNames,dif_pos B,LimitResult.map] at E ⊢
    have W : (residualLimited (availableCut w) (descendingRows (arcBool A.arcs) k)
        Finset.univ fuel).answer=none := by simpa using E
    exact residualLimited_unknown_zero _ _ _ _ W
  · simp [RawInput.limitedNames,B] at E

theorem chooseCappedSeed_unknown_full (A : RawInput) (fuel : ℕ)
    (E : (chooseCappedSeed A fuel).route=.abstained) :
    (chooseCappedSeed A fuel).seedNodes=fuel := by
  have B := ((chooseCappedSeed_abstains_iff A fuel).mp E).1
  simp only [chooseCappedSeed,if_pos B] at E ⊢
  cases H : (A.limitedNames 4 fuel none).answer with
  | none =>
    have Q := A.limitedNames_unknown_zero 4 fuel none H
    simp [Q]
  | some q => cases q <;> simp [H] at E

#print axioms chooseCappedSeed_unknown_full
end BurningVerified.Named
