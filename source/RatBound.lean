import WeakEncode
open scoped BigOperators
set_option maxHeartbeats 5400000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def boundDen {d : ℕ} (u : QVec d) (b : ℚ) : ℕ := vectorDen u*b.den

def boundIntRow {d : ℕ} (u : QVec d) (b : ℚ) : Row :=
  ⟨denseTerms (fun i=>Planar.scaleQ (boundDen u b) (u i)),Planar.scaleQ (boundDen u b) b⟩

theorem boundDen_pos {d : ℕ} (u : QVec d) (b : ℚ) : 0<boundDen u b :=
  Nat.mul_pos (vectorDen_pos u) b.den_pos

theorem boundInt_coeff {d : ℕ} (u : QVec d) (b : ℚ) (i : Fin d) :
    (coeffOf d (boundIntRow u b).terms i:ℚ)=(boundDen u b:ℚ)*u i := by
  unfold boundIntRow
  dsimp only
  rw [coeff_dense]
  apply Planar.scaleQ_exact
  unfold boundDen vectorDen
  exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (dvd_mul_right _ _)

theorem boundInt_rhs {d : ℕ} (u : QVec d) (b : ℚ) :
    ((boundIntRow u b).rhs:ℚ)=(boundDen u b:ℚ)*b := by
  apply Planar.scaleQ_exact
  exact dvd_mul_left _ _

theorem rationalBoundUse_exists {d : ℕ} (base : List Row) (u : QVec d) (b : ℚ)
    (W : wellScoped d base)
    (F : ∃ x : QVec d,System (extendRat x) base)
    (K : ∀ x : QVec d,System (extendRat x) base → qdotN u x≤b) :
    ∃ C : BoundUse,checkBoundUse base u b C=true := by
  let t := boundIntRow u b
  let m := boundDen u b
  have M : 0<m := boundDen_pos u b
  have K' (x : QVec d) (X : System (extendRat x) base) : rationalRow t x≤t.rhs := by
    change (∑ i,(coeffOf d t.terms i:ℚ)*x i)≤(t.rhs:ℚ)
    simp only [t,boundInt_coeff,boundInt_rhs,mul_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (K x X) (by positivity)
  obtain ⟨C,E⟩ := integerBoundUse_exists base t W F K'
  refine ⟨⟨C.factor*m,C.rows⟩,?_⟩
  cases D : combine base C.rows with
  | none => simp [checkBoundUse,D] at E
  | some r =>
    simp only [checkBoundUse,D,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at E ⊢
    obtain ⟨⟨⟨P,S⟩,A⟩,B⟩ := E
    refine ⟨⟨⟨Nat.mul_pos P M,S⟩,?_⟩,?_⟩
    · intro j J
      have H := A j J
      rw [boundInt_coeff] at H
      push_cast
      simpa only [mul_assoc,m] using H
    · rw [boundInt_rhs] at B
      push_cast
      simpa only [mul_assoc,m] using B

#print axioms rationalBoundUse_exists
end BurningVerified.Symbolic.Refute.Transport
