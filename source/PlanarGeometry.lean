import PlanarReduced
import WindowWidth
set_option maxHeartbeats 3000000

namespace BurningVerified.Symbolic.Refute.Planar

theorem smallGram_width_lt (A w : ℚ) (H : 3*A<64) (W : w^2≤8*A) :
    w<14 := by
  by_contra! C
  have X := sq_le_sq₀ (show (0:ℚ)≤14 by norm_num) (show 0≤w by linarith)
  have T := X.mpr C
  linarith only [H,W,T]

theorem reducedWidth_bound (A D w z : ℚ) (A0 : 0≤w) (D0 : 0≤z)
    (W : w^2≤8*A) (D' : A≤D) (Z : D≤2*z^2) : w≤4*z := by
  apply (sq_le_sq₀ A0 (by positivity)).mp
  nlinarith only [W,D',Z]

theorem boxWidth_sq (a b l u : ℚ) (L : -( |a|+|b|)≤l)
    (U : u≤|a|+|b|) (D : l≤u) : (u-l)^2≤8*(a^2+b^2) := by
  have Y : 0≤2*(|a|+|b|) := by positivity
  have X := (sq_le_sq₀ (sub_nonneg.mpr D) Y).mpr
    (show u-l≤2*(|a|+|b|) by linarith only [L,U])
  have E := sq_nonneg (|a|-|b|)
  rw [← sq_abs a,← sq_abs b]
  nlinarith only [X,E]

theorem simplexWidth_sq (a b l u : ℚ)
    (L0 : l≤0) (U0 : 0≤u) (L1 : l≤a) (U1 : a≤u) (L2 : l≤b) (U2 : b≤u) :
    a^2+b^2≤2*(u-l)^2 := by
  have D : 0≤u-l := by linarith only [L0,U0]
  have X : |a|≤u-l := abs_le.mpr ⟨by linarith only [L1,U0],by linarith only [U1,L0]⟩
  have Y : |b|≤u-l := abs_le.mpr ⟨by linarith only [L2,U0],by linarith only [U2,L0]⟩
  have T := (sq_le_sq₀ (abs_nonneg a) D).mpr X
  have R := (sq_le_sq₀ (abs_nonneg b) D).mpr Y
  rw [sq_abs] at T R
  linarith only [T,R]

theorem gramCover_components (A C D e : ℚ) (A0 : 0<A) (L : A≤D)
    (T : |2*C|≤A) (E : e^2=A*D-C^2) (W : 64≤3*A) :
    0<e^2 ∧ D/e^2≤1/16 ∧ A/e^2≤1/16 := by
  have P := gram_det_lower A C D e A0 L T E
  have D0 : 0<D := A0.trans_le L
  have K := mul_le_mul_of_nonneg_right W D0.le
  have Z : 0<e^2 := by
    have Q := mul_pos A0 D0
    nlinarith only [Q,P]
  refine ⟨Z,?_,?_⟩
  · apply (div_le_iff₀ Z).mpr
    nlinarith only [P,K]
  · exact (div_le_div_of_nonneg_right L Z.le).trans
      ((div_le_iff₀ Z).mpr (by nlinarith only [P,K]))

theorem component_of_small_sq (x y : ℚ) (B : x^2+y^2≤1/16) :
    |x|≤1/4 ∧ |y|≤1/4 := by
  constructor
  · apply (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0:ℚ)≤1/4)).mp
    rw [sq_abs]; nlinarith only [B,sq_nonneg y]
  · apply (sq_le_sq₀ (abs_nonneg y) (by norm_num : (0:ℚ)≤1/4)).mp
    rw [sq_abs]; nlinarith only [B,sq_nonneg x]

theorem rounded_coeff_error (x : ℚ) :
    |((x+1/2).floor:ℚ)-x|≤1/2 := by
  obtain ⟨L,U⟩ := Fourier.floorR_sandwich (x+1/2)
  exact abs_le.mpr ⟨by linarith only [U],by linarith only [L]⟩

theorem small_dual_rounding_simplex (x₁ x₂ y₁ y₂ r₁ r₂ : ℚ)
    (X : x₁^2+x₂^2≤1/16) (Y : y₁^2+y₂^2≤1/16)
    (R : |r₁|≤1/2) (S : |r₂|≤1/2) :
    let s := 1/4+r₁*x₁+r₂*y₁
    let t := 1/4+r₁*x₂+r₂*y₂
    0≤s ∧ 0≤t ∧ s+t≤1 := by
  obtain ⟨A,B⟩ := component_of_small_sq x₁ x₂ X
  obtain ⟨C,D⟩ := component_of_small_sq y₁ y₂ Y
  have P (x y : ℚ) (H : |x|≤1/4) (J : |y|≤1/4) :
      |r₁*x+r₂*y|≤1/4 := by
    have E := mul_le_mul R H (abs_nonneg x) (by norm_num : (0:ℚ)≤1/2)
    have F := mul_le_mul S J (abs_nonneg y) (by norm_num : (0:ℚ)≤1/2)
    calc
      _ ≤ |r₁*x|+|r₂*y| := abs_add_le _ _
      _ ≤ 1/4 := by rw [abs_mul,abs_mul]; linarith only [E,F]
  obtain ⟨L,U⟩ := abs_le.mp (P x₁ y₁ A C)
  obtain ⟨M,V⟩ := abs_le.mp (P x₂ y₂ B D)
  exact ⟨by linarith only [L],by linarith only [M],by linarith only [U,V]⟩

#print axioms reducedWidth_bound
#print axioms gramCover_components
#print axioms small_dual_rounding_simplex
end BurningVerified.Symbolic.Refute.Planar
