import ExecutableIntegerProjection
import ExecutableSlice

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

/-- Compute the rational endpoints once. Outer none means rational
infeasibility. Inner none means no integer objective level. -/
def integerProjectionDecision {d : ℕ} (base : List Row) (u : QVec d) :
    Option (Option (ℤ × ℤ)) :=
  (findActiveRange base u).map fun (lo,hi) =>
    integerSlice (qdotN u lo.x) (qdotN u hi.x)

theorem projectionDecision_none_iff {d : ℕ} {base : List Row} (u : QVec d)
    (W : wellScoped d base) (B : BoundedRelaxation ⟨d,base⟩) :
    integerProjectionDecision base u=none ↔ ¬∃ x : QVec d, System (extendRat x) base := by
  rw [integerProjectionDecision, Option.map_eq_none_iff]
  exact findActiveRange_none_iff u W B

/-- On a nonempty relaxation, the negative outcome rules out an integer
objective even before requiring the other coordinates to be integer. -/
theorem projectionDecision_some_none_iff {d : ℕ} {base : List Row} (u : QVec d)
    (W : wellScoped d base) (B : BoundedRelaxation ⟨d,base⟩) :
    integerProjectionDecision base u=some none ↔
      (∃ x : QVec d, System (extendRat x) base) ∧
      ¬∃ (z : ℤ) (x : QVec d), System (extendRat x) base ∧ qdotN u x=(z:ℚ) := by
  cases E : findActiveRange base u with
  | none =>
    have n := (findActiveRange_none_iff u W B).mp E
    simp [integerProjectionDecision,E,n]
  | some lr =>
    obtain ⟨lo,hi⟩ := lr
    have f : ∃ x : QVec d, System (extendRat x) base := by
      by_contra n
      have e := (findActiveRange_none_iff u W B).mpr n
      rw [e] at E
      contradiction
    simpa [integerProjectionDecision,E,f] using projection_no_integer_iff u W B lo hi E

theorem projectionDecision_interval {d : ℕ} {base : List Row} (u : QVec d)
    (W : wellScoped d base) (B : BoundedRelaxation ⟨d,base⟩)
    {l r : ℤ} (D : integerProjectionDecision base u=some (some (l,r))) (z : ℤ) :
    (∃ x : QVec d, findActiveSlice base u (z:ℚ)=some x) ↔ l≤z ∧ z≤r := by
  cases E : findActiveRange base u with
  | none => simp [integerProjectionDecision,E] at D
  | some lr =>
    obtain ⟨lo,hi⟩ := lr
    have J : integerSlice (qdotN u lo.x) (qdotN u hi.x)=some (l,r) := by
      simpa [integerProjectionDecision,E] using D
    rw [← projection_lifts_integer u W B lo hi E l r J z]
    constructor
    · rintro ⟨x,X⟩
      exact ⟨x,findActiveSlice_sound u W B (z:ℚ) x X⟩
    · intro h
      cases X : findActiveSlice base u (z:ℚ) with
      | none => exact False.elim ((findActiveSlice_none_iff u W B (z:ℚ)).mp X h)
      | some x => exact ⟨x,rfl⟩

end BurningVerified.Symbolic.Refute.Transport
#print axioms BurningVerified.Symbolic.Refute.Transport.projectionDecision_none_iff
#print axioms BurningVerified.Symbolic.Refute.Transport.projectionDecision_some_none_iff
#print axioms BurningVerified.Symbolic.Refute.Transport.projectionDecision_interval
