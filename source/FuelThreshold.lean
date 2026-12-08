import LimitedRaw

namespace BurningVerified.Volume

theorem limitedScan_converse {α β : Type} (f : α→ℕ→LimitResult β) (g : α→Option β×ℕ)
    (xs : List α) (fuel : ℕ) (out : Option β)
    (H : ∀ a∈xs,∀ b q,(f a b).answer=some q →
      q=(g a).1 ∧ (g a).2≤b ∧ (f a b).remaining=b-(g a).2)
    (E : (limitedScan f xs fuel).answer=some out) :
    (measuredFirst g xs).2≤fuel ∧ (limitedScan f xs fuel).remaining=fuel-(measuredFirst g xs).2 := by
  induction xs generalizing fuel with
  | nil => simp [measuredFirst,limitedScan]
  | cons a as I =>
    cases C : (f a fuel).answer with
    | none => simp [limitedScan,C] at E
    | some q =>
      obtain ⟨J,K,L⟩ := H a (by simp) fuel q C
      cases q with
      | none =>
        have T : (limitedScan f as (f a fuel).remaining).answer=some out := by
          simpa [limitedScan,C] using E
        obtain ⟨A,B⟩ := I (f a fuel).remaining (fun x X => H x (by simp [X])) T
        simp only [measuredFirst,← J,limitedScan,C]
        omega
      | some x =>
        simp only [measuredFirst,← J,limitedScan,C]
        exact ⟨K,L⟩

theorem residualLimited_converse {n : ℕ} (cut : ResidualCut n)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) (fuel : ℕ)
    (out : Option (List (Fin n))) (E : (residualLimited cut rows U fuel).answer=some out) :
    (residualPruned cut rows U).2≤fuel ∧
      (residualLimited cut rows U fuel).remaining=fuel-(residualPruned cut rows U).2 := by
  induction rows generalizing U fuel out with
  | nil =>
    cases fuel with
    | zero => simp [residualLimited] at E
    | succ fuel => simp [residualLimited,residualPruned]
  | cons row rows I =>
    cases fuel with
    | zero => simp [residualLimited] at E
    | succ fuel =>
      by_cases C : cut (row::rows) U=true
      · simp [residualLimited,residualPruned,C]
      · simp only [residualLimited,if_neg C,residualPruned] at E ⊢
        let f := fun (a : Fin n × Finset (Fin n)) b =>
          (residualLimited cut rows (U\a.2) b).map (a.1::·)
        let g := fun a : Fin n × Finset (Fin n) =>
          let R := residualPruned cut rows (U\a.2)
          (R.1.map (a.1::·),R.2)
        have F : ∀ a∈row,∀ b q,(f a b).answer=some q →
            q=(g a).1 ∧ (g a).2≤b ∧ (f a b).remaining=b-(g a).2 := by
          intro a _ b q T
          cases D : (residualLimited cut rows (U\a.2) b).answer with
          | none => simp [f,LimitResult.map,D] at T
          | some x =>
            have ⟨A,B⟩ := I _ _ _ D
            have Ux := (residualLimited_valid cut rows (U\a.2) b).2 x D
            have Q : x.map (a.1::·)=q := Option.some.inj (by simpa only [f,LimitResult.map,D,Option.map_some] using T)
            exact ⟨Q.symm.trans (congrArg (Option.map (a.1::·)) Ux),A,B⟩
        have R := limitedScan_converse f g row fuel out F E
        change 1+(measuredFirst g row).2≤fuel+1 ∧
          (limitedScan f row fuel).remaining=fuel+1-(1+(measuredFirst g row).2)
        omega

theorem residualLimited_threshold {n : ℕ} (cut : ResidualCut n)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) (fuel : ℕ) :
    (residualLimited cut rows U fuel).answer.isSome=true ↔ (residualPruned cut rows U).2≤fuel := by
  constructor
  · intro H
    obtain ⟨x,X⟩ := Option.isSome_iff_exists.mp H
    exact (residualLimited_converse cut rows U fuel x X).1
  · intro B
    rw [residualLimited_full cut rows U fuel B]
    rfl

#print axioms residualLimited_threshold
end BurningVerified.Volume

namespace BurningVerified.Named
open Volume HistoryEngine

theorem RawInput.limitedNames_threshold (A : RawInput) (k fuel : ℕ)
    (w : Option (Fin A.names.size → ℕ)) :
    (A.limitedNames k fuel w).answer.isSome=true ↔ (A.prunedMeter k w).2≤fuel := by
  by_cases N : 0<A.names.size
  · simpa [RawInput.limitedNames,RawInput.prunedMeter,N,LimitResult.map,Option.isSome_map] using
      residualLimited_threshold (availableCut w) (descendingRows (arcBool A.arcs) k) Finset.univ fuel
  · simp [RawInput.limitedNames,RawInput.prunedMeter,N]

#print axioms RawInput.limitedNames_threshold
end BurningVerified.Named
