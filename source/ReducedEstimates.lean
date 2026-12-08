import ReducedMetric
set_option maxHeartbeats 2200000
namespace BurningVerified.Symbolic.Refute.ReducedScan

theorem square_le_of_abs (x w : ℚ) (X : |x|≤w) : x^2≤w^2 := by
  have H := mul_le_mul X X (abs_nonneg x) ((abs_nonneg x).trans X)
  rw [← sq,← sq,sq_abs] at H
  exact H

theorem simplexSq3 (a b c w : ℚ) (A : |a|≤w) (B : |b|≤w) (C : |c|≤w) :
    a^2+b^2+c^2≤3*w^2 := by
  linarith only [square_le_of_abs a w A,square_le_of_abs b w B,square_le_of_abs c w C]

theorem simplexSq2 (a b w : ℚ) (A : |a|≤w) (B : |b|≤w) :
    a^2+b^2≤2*w^2 := by
  linarith only [square_le_of_abs a w A,square_le_of_abs b w B]

theorem boxSq3 (a b c w : ℚ) (W : 0≤w) (H : w≤2*(|a|+|b|+|c|)) :
    w^2≤12*(a^2+b^2+c^2) := by
  have J := square_le_of_abs w _ (by simpa only [abs_of_nonneg W] using H)
  have K : (|a|+|b|+|c|)^2≤3*(|a|^2+|b|^2+|c|^2) := by
    nlinarith only [sq_nonneg (|a|-|b|),sq_nonneg (|b|-|c|),sq_nonneg (|c|-|a|)]
  rw [sq_abs,sq_abs,sq_abs] at K
  nlinarith only [J,K]

theorem boxSq2 (a b w : ℚ) (W : 0≤w) (H : w≤2*(|a|+|b|)) :
    w^2≤8*(a^2+b^2) := by
  have J := square_le_of_abs w _ (by simpa only [abs_of_nonneg W] using H)
  have K : (|a|+|b|)^2≤2*(|a|^2+|b|^2) := by nlinarith only [sq_nonneg (|a|-|b|)]
  rw [sq_abs,sq_abs] at K
  nlinarith only [J,K]

#print axioms simplexSq3
#print axioms boxSq3
end BurningVerified.Symbolic.Refute.ReducedScan
