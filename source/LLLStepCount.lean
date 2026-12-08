import LLLTotal3
set_option maxHeartbeats 1500000
namespace BurningVerified.Symbolic.Refute.Spatial

theorem logCube_upper (p : ℕ) (P : 0<p) :
    logCube p < 3*(p.log2+1) := by
  have N := (Nat.log2_eq_iff P.ne').mp (rfl : p.log2=p.log2)
  have E := Nat.pow_lt_pow_left N.2 (show (3:ℕ)≠0 by decide)
  rw [← Nat.pow_mul, Nat.mul_comm (p.log2+1) 3] at E
  exact (Nat.log2_lt ((pow_pos P 3).ne')).mpr E

theorem lllBudget_logarithmic (T : Tet) (D : T.det≠0) :
    lllBudget T≤6*((potentialNat T identity3).log2+1) := by
  have N := potentialNat_pos T identity3 D identity3_unimodular
  have Count := logCube_upper (potentialNat T identity3) N
  unfold lllBudget phaseRank
  simp only [Bool.false_eq_true,if_false]
  omega

#print axioms lllBudget_logarithmic
end BurningVerified.Symbolic.Refute.Spatial
