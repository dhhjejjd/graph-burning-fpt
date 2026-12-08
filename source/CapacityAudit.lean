import LinearSlotClauses

namespace BurningVerified.CapacityList
open Corridors

private theorem needs_radius_one (A : RSet 2) (good : 2≤mass A) : (1 : Fin 2)∈A := by
  by_contra H
  have sub : A ⊆ ({0} : RSet 2) := by
    intro r hr
    have N : r.val≠1 := fun e => H ((Fin.ext e : r=(1 : Fin 2)) ▸ hr)
    have Q := r.isLt
    exact Finset.mem_singleton.mpr (Fin.ext (by change r.val=0; omega))
  have W : mass A ≤ mass ({0} : RSet 2) := Finset.sum_le_sum_of_subset sub
  have Z : mass ({0} : RSet 2)=1 := by simp [mass,capacity]
  omega

/-- Falsifies an unconditional total-capacity shortcut. The two weights
    1 and 3 cannot each service a separate demand of 2. -/
theorem total_without_cutoff_is_false :
    ([2,2] : List ℕ).sum ≤ freeMass (∅ : RSet 2) ∧ ¬ Fit (∅ : RSet 2) [2,2] := by
  constructor
  · simp [freeMass,mass]
  · intro fit
    cases fit with
    | cons avoid enough tail =>
      cases tail with
      | cons avoid' enough' _ =>
        have a := needs_radius_one _ enough
        have b := needs_radius_one _ enough'
        exact (Finset.disjoint_left.mp avoid') b (Finset.mem_union_right _ a)

/-- No positive demand can be met with zero budget; the empty allocation
    remains legal for any number of zero demands. -/
theorem zero_budget_iff (S : RSet 0) (ds : List ℕ) : Fit S ds ↔ ds.sum=0 := by
  constructor
  · intro A
    have := A.budget
    simp [freeMass] at this
    exact this
  · intro h
    induction ds generalizing S with
    | nil => exact .nil _
    | cons d ds ih =>
      simp only [List.sum_cons] at h
      have z : d=0 := by omega
      refine .cons (by simp : Disjoint (∅ : RSet 0) S) (by simp [z,mass]) (ih _ (by omega))

#print axioms total_without_cutoff_is_false
#print axioms zero_budget_iff
end BurningVerified.CapacityList
