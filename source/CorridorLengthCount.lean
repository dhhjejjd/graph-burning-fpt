import CorridorCounts
import Mathlib.Algebra.BigOperators.Fin

namespace BurningVerified.DartCorridors.Marking
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : V → V → Prop} [DecidableRel E]
variable (M : Marking E) (sym : Std.Symm E)

/-- No unit edge is lost or duplicated in the weighted description:
    the sum of lengths counts exactly half the original directed edges. -/
theorem sum_lengths [Fintype (M.Chain sym)] (ir : ∀ v, ¬E v v)
    (cover : M.CoversComponents) :
    2 * (∑ a : M.Chain sym, M.len sym a.val) = Fintype.card (Dart E) := by
  classical
  have d := Fintype.card_congr (M.dartEquivCovered sym cover)
  change Fintype.card (Σ a : M.StartDart, Fin (M.len sym a)) = Fintype.card (Dart E) at d
  rw [Fintype.card_sigma] at d
  simp only [Fintype.card_fin] at d
  have o := (M.orientations sym ir).sum_comp (M.len sym)
  rw [Fintype.sum_sum_type] at o
  change (∑ a : M.Chain sym, M.len sym a.val) +
    (∑ a : M.Chain sym, M.len sym (M.opposite sym a.val)) = ∑ a : M.StartDart, M.len sym a at o
  simp only [M.opposite_len sym] at o
  omega

#print axioms sum_lengths
end BurningVerified.DartCorridors.Marking
