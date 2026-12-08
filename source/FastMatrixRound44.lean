import FastMatrixRound43
import FourierSmoke
import FourierOrderedField
import FourierProducer
import IntegerPrimitive

open BurningVerified.Named BurningVerified.Symbolic.Refute
#print axioms fastOptimizeBin_certified
#print axioms checkFastOptText_sound
#print axioms Fourier.rationalDecide_exact
#print axioms Fourier.rational_no_iff_close
#print axioms Fourier.OrderedField.field_iff_rational
#print axioms Fourier.exactEquationProof_checked
#print axioms Lattice.sliceEquiv
#print axioms Lattice.compose_form
#print axioms Lattice.form_range_iff
#print axioms Lattice.primitiveNormal_primitive
#print axioms Fourier.completeProducer_exact
#print axioms Fourier.completeProducer_sound

namespace BurningVerified.Symbolic.FastMatrix
variable {h c m : ℕ} {G : Corridors (Fin h) (Fin c)}

/-- The generic scope premise is discharged by the actual graph compiler. -/
theorem boxProducer_exact {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : System G) :
    (∃ p, Refute.Fourier.completeProducer (boxMatrix m s)=some p) ↔
      ¬Refute.Fourier.OrderedField.Feasible K (boxMatrix m s).rows := by
  rw [Refute.Fourier.completeProducer_exact _ (boxMatrix_scoped s),
    Refute.Fourier.OrderedField.field_iff_rational _ (boxMatrix_scoped s)]
#print axioms boxProducer_exact
end BurningVerified.Symbolic.FastMatrix
