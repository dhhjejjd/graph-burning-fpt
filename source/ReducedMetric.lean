import ReducedScanBounds
set_option maxHeartbeats 1800000
namespace BurningVerified.Symbolic.Refute.ReducedScan

structure Metric3 where
  g₁ : ℚ
  g₂ : ℚ
  g₃ : ℚ
  m₁₂ : ℚ
  m₁₃ : ℚ
  m₂₃ : ℚ

def Metric3.Reduced (m : Metric3) : Prop :=
  0<m.g₁ ∧ m.g₁/2≤m.g₂ ∧ m.g₁/4≤m.g₃ ∧
    |m.m₁₂|≤1/2 ∧ |m.m₁₃|≤1/2 ∧ |m.m₂₃|≤1/2

def Metric3.energy (m : Metric3) (a b c : ℤ) : ℚ :=
  ((a:ℚ)+m.m₁₂*b+m.m₁₃*c)^2*m.g₁+((b:ℚ)+m.m₂₃*c)^2*m.g₂+(c:ℚ)^2*m.g₃

theorem Metric3.energy_scan (m : Metric3) (M : m.Reduced) (a b c : ℤ)
    (D : m.energy a b c<36*m.g₁) : |a|≤17 ∧ |b|≤13 ∧ |c|≤11 := by
  obtain ⟨G,H,J,A,B,C⟩ := M
  set p := ((a:ℚ)+m.m₁₂*b+m.m₁₃*c) with Ep
  set q := ((b:ℚ)+m.m₂₃*c) with Eq
  have T : p^2*m.g₁+q^2*m.g₂+(c:ℚ)^2*m.g₃<36*m.g₁ := D
  have P := mul_nonneg (sq_nonneg p) G.le
  have Q := mul_nonneg (sq_nonneg q) (show 0≤m.g₂ by linarith only [G,H])
  have R := mul_nonneg (sq_nonneg (c:ℚ)) (show 0≤m.g₃ by linarith only [G,J])
  have U : p^2<36 := (mul_lt_mul_iff_right₀ G).mp (by linarith only [T,Q,R])
  have V : q^2<72 := by
    have E : q^2*m.g₂<36*m.g₁ := by linarith only [T,P,R]
    linarith only [normalized_error q m.g₁ m.g₂ 2 36 G (by norm_num) H E]
  have W : (c:ℚ)^2<144 := by
    have E : (c:ℚ)^2*m.g₃<36*m.g₁ := by linarith only [T,P,Q]
    linarith only [normalized_error c m.g₁ m.g₃ 4 36 G (by norm_num) J E]
  exact scan3_bound _ _ _ _ _ _ A B C U V W

theorem sq_lt_of_nonneg (x y : ℚ) (X : 0≤x) (D : x<y) : x^2<y^2 := by
  have H := mul_pos (sub_pos.mpr D) (show 0<y+x by linarith only [X,D])
  nlinarith only [H]

/-- Any improving direction lies in the absolute fixed coefficient box, under
    the exact geometric bounds E (inner simplex) and F (outer box). -/
theorem Metric3.improvement_scan (m : Metric3) (M : m.Reduced) (a b c : ℤ)
    (w w₀ : ℚ) (K : 0≤w) (D : w<w₀)
    (E : m.energy a b c≤3*w^2) (F : w₀^2≤12*m.g₁) :
    |a|≤17 ∧ |b|≤13 ∧ |c|≤11 :=
  m.energy_scan M a b c (by linarith only [E,F,sq_lt_of_nonneg w w₀ K D])

structure Metric2 where
  g₁ : ℚ
  g₂ : ℚ
  m₁₂ : ℚ

def Metric2.Reduced (m : Metric2) : Prop := 0<m.g₁ ∧ m.g₁/2≤m.g₂ ∧ |m.m₁₂|≤1/2

def Metric2.energy (m : Metric2) (a b : ℤ) : ℚ :=
  ((a:ℚ)+m.m₁₂*b)^2*m.g₁+(b:ℚ)^2*m.g₂

theorem Metric2.energy_scan (m : Metric2) (M : m.Reduced) (a b : ℤ)
    (D : m.energy a b<16*m.g₁) : |a|≤6 ∧ |b|≤5 := by
  obtain ⟨G,H,A⟩ := M
  set p := ((a:ℚ)+m.m₁₂*b) with Ep
  have T : p^2*m.g₁+(b:ℚ)^2*m.g₂<16*m.g₁ := D
  have P := mul_nonneg (sq_nonneg p) G.le
  have Q := mul_nonneg (sq_nonneg (b:ℚ)) (show 0≤m.g₂ by linarith only [G,H])
  have U : p^2<16 := (mul_lt_mul_iff_right₀ G).mp (by linarith only [T,Q])
  have V : (b:ℚ)^2<32 := by
    have E : (b:ℚ)^2*m.g₂<16*m.g₁ := by linarith only [T,P]
    linarith only [normalized_error b m.g₁ m.g₂ 2 16 G (by norm_num) H E]
  exact scan2_bound _ _ _ A U V

theorem Metric2.improvement_scan (m : Metric2) (M : m.Reduced) (a b : ℤ)
    (w w₀ : ℚ) (K : 0≤w) (D : w<w₀)
    (E : m.energy a b≤2*w^2) (F : w₀^2≤8*m.g₁) :
    |a|≤6 ∧ |b|≤5 :=
  m.energy_scan M a b (by linarith only [E,F,sq_lt_of_nonneg w w₀ K D])

#print axioms Metric3.improvement_scan
#print axioms Metric2.improvement_scan
end BurningVerified.Symbolic.Refute.ReducedScan
