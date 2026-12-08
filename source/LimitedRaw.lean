import ResidualFuel
import PrunedRaw

namespace BurningVerified.Named
open Volume HistoryEngine

def RawInput.rawHistoryFromPlan (A : RawInput) (k : ℕ) (H : 0<A.names.size)
    (xs : List (Fin A.names.size)) : List String :=
  let edge := arcBool A.arcs
  let F := run (List.finRange A.names.size) edge k (listedPlan ⟨0,H⟩ xs)
  (schedule F).map (fun c => A.names[c])

def RawInput.limitedNames (A : RawInput) (k fuel : ℕ) (w : Option (Fin A.names.size → ℕ)) :
    LimitResult (List String) :=
  if H : 0<A.names.size then
    (residualLimited (availableCut w) (descendingRows (arcBool A.arcs) k) Finset.univ fuel).map
      (A.rawHistoryFromPlan k H)
  else ⟨some (some []),fuel⟩

theorem RawInput.limitedNames_valid (A : RawInput) (k fuel : ℕ)
    (w : Option (Fin A.names.size → ℕ)) :
    (A.limitedNames k fuel w).Valid (A.solveBounded k) fuel := by
  by_cases H : 0<A.names.size
  · simp only [RawInput.limitedNames,RawInput.solveBounded,dif_pos H]
    have E := residualPruned_eq _ (availableCut_safe w) (descendingRows (arcBool A.arcs) k) Finset.univ
    have Q := residualLimited_valid (availableCut w) (descendingRows (arcBool A.arcs) k) Finset.univ fuel
    rw [E] at Q
    exact LimitResult.map_valid _ _ _ _ Q
  · simp [RawInput.limitedNames,RawInput.solveBounded,H,LimitResult.Valid]

theorem RawInput.limitedNames_enough (A : RawInput) (k fuel : ℕ) (w : Option (Fin A.names.size → ℕ))
    (H : (A.prunedMeter k w).2≤fuel) :
    A.limitedNames k fuel w=⟨some (A.solveBounded k),fuel-(A.prunedMeter k w).2⟩ := by
  by_cases N : 0<A.names.size
  · simp only [RawInput.prunedMeter,if_pos N] at H
    simp only [RawInput.limitedNames,RawInput.solveBounded,RawInput.prunedMeter,if_pos N,dif_pos N]
    rw [residualLimited_full _ _ _ _ H,residualPruned_eq _ (availableCut_safe w)]
    rfl
  · simp [RawInput.limitedNames,RawInput.solveBounded,RawInput.prunedMeter,N]

theorem RawInput.limitedNames_checked (A : RawInput) (k fuel : ℕ) (w : Option (Fin A.names.size → ℕ))
    (xs : List String) (E : (A.limitedNames k fuel w).answer=some (some xs)) :
    (withBudget A k).checkNames xs=true :=
  A.solveBounded_checked k xs (((A.limitedNames_valid k fuel w).2 _ E).symm)

theorem RawInput.limitedNames_refuted (A : RawInput) (k fuel : ℕ) (w : Option (Fin A.names.size → ℕ))
    (E : (A.limitedNames k fuel w).answer=some none) :
    ¬burns A k :=
  (A.solveBounded_empty_iff k).mp (((A.limitedNames_valid k fuel w).2 _ E).symm)

#print axioms RawInput.limitedNames_valid
#print axioms RawInput.limitedNames_enough
#print axioms RawInput.limitedNames_checked
#print axioms RawInput.limitedNames_refuted
end BurningVerified.Named
