import RationalBox
set_option maxHeartbeats 1800000
namespace BurningVerified.Symbolic.Refute.Planar

/-- Integral coefficients in a Gram-reduced plane have minimum
    nonzero squared length equal to the first diagonal entry. -/
theorem reduced_shortest (A C D : ℚ) (ha : 0<A) (hd : A≤D) (hc : |2*C|≤A)
    (m n : ℤ) (nz : m≠0 ∨ n≠0) :
    A≤A*(m:ℚ)^2+2*C*(m:ℚ)*(n:ℚ)+D*(n:ℚ)^2 := by
  have abs_int_unit (z : ℤ) (Z : z≠0) : (1:ℚ)≤|(z:ℚ)| := by
    rcases lt_or_gt_of_ne Z with L|L
    · have H : (z:ℚ)≤ -1 := by exact_mod_cast (show z≤ -1 by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have H : (1:ℚ)≤z := by exact_mod_cast (show 1≤z by omega)
      rwa [abs_of_nonneg (by linarith)]
  have sq_int_unit (z : ℤ) (Z : z≠0) : (1:ℚ)≤(z:ℚ)^2 := by
    rw [← sq_abs]
    exact (by nlinarith only [abs_int_unit z Z,sq_nonneg (|(z:ℚ)|-1)] :
      (1:ℚ)≤|(z:ℚ)|^2)
  by_cases M : m=0
  · have N : n≠0 := nz.resolve_left (not_not_intro M)
    subst m
    simp only [Int.cast_zero,mul_zero,zero_mul]
    have H := mul_le_mul_of_nonneg_left (sq_int_unit n N) (ha.le.trans hd)
    nlinarith only [H,hd]
  by_cases N : n=0
  · subst n
    simpa using mul_le_mul_of_nonneg_left (sq_int_unit m M) ha.le
  let x : ℚ := (m:ℚ)
  let y : ℚ := (n:ℚ)
  have X : 1≤x^2 := sq_int_unit m M
  have Y : 1≤y^2 := sq_int_unit n N
  have B : 2*|x*y|≤x^2+y^2 := by
    rw [abs_mul,← sq_abs x,← sq_abs y]
    nlinarith only [sq_nonneg (|x|-|y|)]
  have H0 : -(A*|x*y|)≤(2*C)*(x*y) := by
    have G := neg_le_neg (mul_le_mul_of_nonneg_right hc (abs_nonneg (x*y)))
    exact G.trans (by rw [← abs_mul]; exact neg_abs_le _)
  have H1 : A*(2*|x*y|)≤A*(x^2+y^2) := mul_le_mul_of_nonneg_left B ha.le
  have H2 : A≤A*x^2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left X ha.le
  have H3 : A≤A*y^2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left Y ha.le
  have H4 := mul_le_mul_of_nonneg_right hd (sq_nonneg y)
  change A≤A*x^2+2*C*x*y+D*y^2
  nlinarith only [H0,H1,H2,H3,H4]

/-- The squared determinant of a reduced basis is at least three quarters
    of the product of its squared column lengths. -/
theorem gram_det_lower (A C D e : ℚ) (ha : 0<A) (hd : A≤D)
    (hc : |2*C|≤A) (he : e^2=A*D-C^2) :
    3*A*D≤4*e^2 := by
  have H := (sq_le_sq₀ (abs_nonneg (2*C)) ha.le).mpr hc
  rw [sq_abs] at H
  have G := mul_le_mul_of_nonneg_left hd ha.le
  nlinarith only [H,G,he]

#print axioms reduced_shortest
#print axioms gram_det_lower
end BurningVerified.Symbolic.Refute.Planar
