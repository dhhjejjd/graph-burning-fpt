import ExecutableRange
import IntegerSliceSplit

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

/-- A scalar integer lies in the computed range exactly when it has a
rational lift satisfying the original rows. No other coordinates are
claimed to be integer. -/
theorem projection_lifts_integer {d : ℕ} {base : List Row} (u : QVec d)
    (W : wellScoped d base) (B : BoundedRelaxation ⟨d,base⟩)
    (lo hi : ActiveUse d) (E : findActiveRange base u=some (lo,hi))
    (l r : ℤ) (J : integerSlice (qdotN u lo.x) (qdotN u hi.x)=some (l,r))
    (z : ℤ) :
    (∃ x : QVec d, System (extendRat x) base ∧ qdotN u x=(z:ℚ)) ↔
      l ≤ z ∧ z ≤ r := by
  exact (findActiveRange_interval u W B lo hi E (z:ℚ)).trans
    ((integerSlice_exact _ _ l r J).2.2 z)

theorem projection_no_integer_iff {d : ℕ} {base : List Row} (u : QVec d)
    (W : wellScoped d base) (B : BoundedRelaxation ⟨d,base⟩)
    (lo hi : ActiveUse d) (E : findActiveRange base u=some (lo,hi)) :
    integerSlice (qdotN u lo.x) (qdotN u hi.x)=none ↔
      ¬ ∃ (z : ℤ) (x : QVec d), System (extendRat x) base ∧ qdotN u x=(z:ℚ) := by
  rw [integerSlice_none_iff]
  constructor
  · intro h
    rintro ⟨z,x,hx⟩
    exact h ⟨z,(findActiveRange_interval u W B lo hi E (z:ℚ)).mp ⟨x,hx⟩⟩
  · intro h
    rintro ⟨z,hz⟩
    obtain ⟨x,hx⟩ := (findActiveRange_interval u W B lo hi E (z:ℚ)).mpr hz
    exact h ⟨z,x,hx⟩

end BurningVerified.Symbolic.Refute.Transport
#print axioms BurningVerified.Symbolic.Refute.Transport.projection_lifts_integer
#print axioms BurningVerified.Symbolic.Refute.Transport.projection_no_integer_iff
