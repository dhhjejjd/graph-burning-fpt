import SpatialDual
set_option maxHeartbeats 1600000
namespace BurningVerified.Symbolic.Refute.ReducedScan

theorem normalized_error (x g q c r : ℚ) (G : 0<g) (C : 0<c)
    (Q : g/c≤q) (E : x^2*q<r*g) : x^2<r*c := by
  have M := mul_le_mul_of_nonneg_left Q (sq_nonneg x)
  rw [← mul_div_assoc] at M
  have H := (div_le_iff₀ C).mp M
  have J := mul_lt_mul_of_pos_right E C
  apply (mul_lt_mul_iff_right₀ G).mp
  nlinarith only [H.trans_lt J]

theorem abs_lt_sq (x r : ℚ) (R : 0<r) (H : x^2<r^2) : |x|<r := by
  by_contra! E
  have H' := mul_le_mul E E R.le (abs_nonneg x)
  rw [← sq,← sq,sq_abs] at H'
  exact (not_lt_of_ge H') H

theorem mixed_le (a b c d : ℚ) (A : |a|≤c) (B : |b|≤d) (C : 0≤c) :
    |a*b|≤c*d := by
  rw [abs_mul]
  exact mul_le_mul A B (abs_nonneg _) C

theorem sub_case (a b C K : ℚ) (B : |b|≤K) (D : |a+b|<C) : |a|<C+K := by
  have T := abs_add_le (a+b) (-b)
  rw [show a+b+-b=a by ring,abs_neg] at T
  linarith only [T,B,D]

theorem scan3_bound (z₁ z₂ z₃ : ℤ) (m₁₂ m₁₃ m₂₃ : ℚ)
    (A : |m₁₂|≤1/2) (B : |m₁₃|≤1/2) (C : |m₂₃|≤1/2)
    (X : ((z₁:ℚ)+m₁₂*z₂+m₁₃*z₃)^2<36)
    (Y : ((z₂:ℚ)+m₂₃*z₃)^2<72) (Z : (z₃:ℚ)^2<144) :
    |z₁|≤17 ∧ |z₂|≤13 ∧ |z₃|≤11 := by
  have Z0 := abs_lt_sq (z₃:ℚ) 12 (by norm_num) (by norm_num; exact Z)
  have ZI : |z₃| < (12:ℤ) := by exact_mod_cast Z0
  have ZI' : |z₃|≤(11:ℤ) := by omega
  have Z3 : |(z₃:ℚ)|≤11 := by exact_mod_cast ZI'
  have Y0 := abs_lt_sq ((z₂:ℚ)+m₂₃*z₃) (17/2) (by norm_num) (by norm_num; linarith only [Y])
  have M3 (m : ℚ) (H : |m|≤1/2) : |m*(z₃:ℚ)|≤11/2 := by
    linarith only [mixed_le m z₃ (1/2) 11 H Z3 (by norm_num)]
  have Y2 : |(z₂:ℚ)|<14 := by
    have J := sub_case _ _ _ _ (M3 _ C) Y0
    norm_num at J
    exact J
  have YI : |z₂| < (14:ℤ) := by exact_mod_cast Y2
  have YI' : |z₂|≤(13:ℤ) := by omega
  have Z2 : |(z₂:ℚ)|≤13 := by exact_mod_cast YI'
  have X0 := abs_lt_sq ((z₁:ℚ)+m₁₂*z₂+m₁₃*z₃) 6 (by norm_num) (by norm_num; exact X)
  have M2 : |m₁₂*(z₂:ℚ)|≤13/2 := by
    linarith only [mixed_le m₁₂ z₂ (1/2) 13 A Z2 (by norm_num)]
  have X1 : |m₁₂*(z₂:ℚ)+m₁₃*z₃|≤12 := by
    have T := (abs_add_le (m₁₂*(z₂:ℚ)) (m₁₃*(z₃:ℚ))).trans (add_le_add M2 (M3 _ B))
    norm_num at T
    exact T
  have X2 : |(z₁:ℚ)|<18 := by
    rw [add_assoc] at X0
    have T := sub_case _ _ _ _ X1 X0
    norm_num at T
    exact T
  have XI : |z₁| < (18:ℤ) := by exact_mod_cast X2
  exact ⟨by omega,YI',ZI'⟩

theorem scan2_bound (z₁ z₂ : ℤ) (m₁₂ : ℚ)
    (A : |m₁₂|≤1/2) (X : ((z₁:ℚ)+m₁₂*z₂)^2<16) (Y : (z₂:ℚ)^2<32) :
    |z₁|≤6 ∧ |z₂|≤5 := by
  have Y0 := abs_lt_sq (z₂:ℚ) 6 (by norm_num) (by norm_num; linarith only [Y])
  have YI : |z₂| < (6:ℤ) := by exact_mod_cast Y0
  have YI' : |z₂|≤(5:ℤ) := by omega
  have Z2 : |(z₂:ℚ)|≤5 := by exact_mod_cast YI'
  have M2 : |m₁₂*(z₂:ℚ)|≤5/2 := by
    linarith only [mixed_le m₁₂ z₂ (1/2) 5 A Z2 (by norm_num)]
  have X0 := abs_lt_sq ((z₁:ℚ)+m₁₂*z₂) 4 (by norm_num) (by norm_num; exact X)
  have X2 : |(z₁:ℚ)|<7 := by linarith only [sub_case _ _ _ _ M2 X0]
  have XI : |z₁| < (7:ℤ) := by exact_mod_cast X2
  exact ⟨by omega,YI'⟩

#print axioms scan3_bound
#print axioms scan2_bound
end BurningVerified.Symbolic.Refute.ReducedScan
