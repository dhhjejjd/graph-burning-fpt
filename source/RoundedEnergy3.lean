import RationalGram3
import ReducedEstimates
set_option maxHeartbeats 2400000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan

def inverseTransposed (m : Metric3) (e : Q3) : Q3 :=
  let y := e.2.1-m.m₁₂*e.1
  (e.1,y,e.2.2-m.m₁₃*e.1-m.m₂₃*y)

def inverseEnergy (m : Metric3) (e : Q3) : ℚ :=
  let y := inverseTransposed m e
  y.1^2/m.g₁+y.2.1^2/m.g₂+y.2.2^2/m.g₃

theorem inverseTransposed_bounds (m : Metric3) (M : m.Reduced) (e : Q3)
    (H : |e.1|≤1/2 ∧ |e.2.1|≤1/2 ∧ |e.2.2|≤1/2) :
    let y := inverseTransposed m e
    |y.1|≤1/2 ∧ |y.2.1|≤3/4 ∧ |y.2.2|≤9/8 := by
  obtain ⟨_,_,_,A,B,C⟩ := M
  obtain ⟨P,Q,R⟩ := H
  let y := e.2.1-m.m₁₂*e.1
  have K : |m.m₁₂*e.1|≤1/4 := by linarith only [mixed_le m.m₁₂ e.1 (1/2) (1/2) A P (by norm_num)]
  have Y : |y|≤3/4 := by linarith only [abs_sub e.2.1 (m.m₁₂*e.1),Q,K]
  have T : |m.m₁₃*e.1|≤1/4 := by linarith only [mixed_le m.m₁₃ e.1 (1/2) (1/2) B P (by norm_num)]
  have U : |m.m₂₃*y|≤3/8 := by linarith only [mixed_le m.m₂₃ y (1/2) (3/4) C Y (by norm_num)]
  have E : |e.2.2-m.m₁₃*e.1 - m.m₂₃*y|≤9/8 := by
    linarith only [abs_sub (e.2.2-m.m₁₃*e.1) (m.m₂₃*y),abs_sub e.2.2 (m.m₁₃*e.1),R,T,U]
  exact ⟨P,Y,E⟩

theorem divide_energy_le (x g h r q : ℚ) (G : 0<g) (R : 0<r) (H : g/r≤h)
    (Q : |x|≤q) : x^2/h≤r*q^2/g := by
  have H0 : 0<h := (div_pos G R).trans_le H
  have D : g≤h*r := (div_le_iff₀ R).mp H
  have T := mul_le_mul_of_nonneg_right D (sq_nonneg q)
  have U : x^2*g≤q^2*g := mul_le_mul_of_nonneg_right (square_le_of_abs x q Q) G.le
  apply (div_le_iff₀ H0).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ G).mpr
  nlinarith only [T,U]

theorem inverseEnergy_le (m : Metric3) (M : m.Reduced) (e : Q3)
    (H : |e.1|≤1/2 ∧ |e.2.1|≤1/2 ∧ |e.2.2|≤1/2) :
    inverseEnergy m e≤103/(16*m.g₁) := by
  obtain ⟨P,Q,R⟩ := inverseTransposed_bounds m M e H
  obtain ⟨G,D,E,_,_,_⟩ := M
  let y := inverseTransposed m e
  have A := divide_energy_le y.1 m.g₁ m.g₁ 1 (1/2) G (by norm_num) (by simp) P
  have B := divide_energy_le y.2.1 m.g₁ m.g₂ 2 (3/4) G (by norm_num) D Q
  have C := divide_energy_le y.2.2 m.g₁ m.g₃ 4 (9/8) G (by norm_num) E R
  change y.1^2/m.g₁+y.2.1^2/m.g₂+y.2.2^2/m.g₃≤_
  calc
    _ ≤ 1*(1/2:ℚ)^2/m.g₁+2*(3/4:ℚ)^2/m.g₁+4*(9/8:ℚ)^2/m.g₁ :=
      add_le_add (add_le_add A B) C
    _ = _ := by
      rw [← add_div,← add_div,← div_div]
      norm_num

theorem inverseEnergy_small (m : Metric3) (M : m.Reduced) (e : Q3)
    (H : |e.1|≤1/2 ∧ |e.2.1|≤1/2 ∧ |e.2.2|≤1/2) (K : 2575≤16*m.g₁) :
    inverseEnergy m e≤(1/5:ℚ)^2 := by
  have G : 0<m.g₁ := M.1
  refine (inverseEnergy_le m M e H).trans ?_
  apply (div_le_iff₀ (show 0<16*m.g₁ by positivity)).mpr
  nlinarith only [K]

theorem smallEnergy_simplex (x : Q3) (H : sqQ3 x≤(1/5:ℚ)^2) :
    0≤1/5+x.1 ∧ 0≤1/5+x.2.1 ∧ 0≤1/5+x.2.2 ∧
      (1/5+x.1)+(1/5+x.2.1)+(1/5+x.2.2)≤1 := by
  unfold sqQ3 at H
  have coord (z : ℚ) (Z : z^2≤(1/5:ℚ)^2) : 0≤(1/5:ℚ)+z := by
    by_contra! N
    have F := sq_lt_of_nonneg (1/5) (-z) (by norm_num) (by linarith only [N])
    nlinarith only [F,Z]
  have A := coord x.1 (by linarith only [H,sq_nonneg x.2.1,sq_nonneg x.2.2])
  have B := coord x.2.1 (by linarith only [H,sq_nonneg x.1,sq_nonneg x.2.2])
  have C := coord x.2.2 (by linarith only [H,sq_nonneg x.1,sq_nonneg x.2.1])
  have E : (x.1+x.2.1+x.2.2)^2≤3*(x.1^2+x.2.1^2+x.2.2^2) := by
    nlinarith only [sq_nonneg (x.1-x.2.1),sq_nonneg (x.1-x.2.2),sq_nonneg (x.2.1-x.2.2)]
  refine ⟨A,B,C,?_⟩
  by_contra! N
  have S := sq_lt_of_nonneg (2/5) (x.1+x.2.1+x.2.2) (by norm_num) (by linarith only [N])
  linarith only [S,E,H]

#print axioms inverseEnergy_le
#print axioms smallEnergy_simplex
end BurningVerified.Symbolic.Refute.Spatial
