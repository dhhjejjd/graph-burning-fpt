import NearestPlane3
import LLLSizeBounds
set_option maxHeartbeats 2700000
namespace BurningVerified.Symbolic.Refute.Planar
open ReducedScan

theorem dot_commQ2 (a b : Q2) : dotQ a b=dotQ b a := by unfold dotQ; ring

def orthSecondQ (a b : Q2) (m : ℚ) : Q2 := (b.1-m*a.1,b.2-m*a.2)

theorem dot_orth₂ (a b w : Q2) (m : ℚ) :
    dotQ (orthSecondQ a b m) w=dotQ b w-m*dotQ a w := by
  unfold orthSecondQ dotQ
  ring

theorem orth_energy₂ (a b w : Q2) (D : dotQ a b=0)
    (A : 0<sqQ a) (B : 0<sqQ b) :
    sqQ w=(dotQ a w)^2/sqQ a+(dotQ b w)^2/sqQ b := by
  have I : sqQ w*(sqQ a*sqQ b)-(dotQ a w)^2*sqQ b-(dotQ b w)^2*sqQ a =
      sqQ w*(dotQ a b)^2-2*(dotQ a w)*(dotQ b w)*dotQ a b := by
    unfold sqQ dotQ
    ring
  rw [D] at I
  have J : sqQ w*(sqQ a*sqQ b)=(dotQ a w)^2*sqQ b+(dotQ b w)^2*sqQ a := by
    linarith only [I]
  apply (mul_left_cancel₀ (mul_ne_zero A.ne' B.ne'))
  rw [mul_add]
  have F (x y z : ℚ) (Y : y≠0) : (y*z)*(x/y)=x*z := by
    rw [show y*z*(x/y)=(x/y*y)*z by ring,div_mul_cancel₀ _ Y]
  rw [F _ _ _ A.ne',mul_comm (sqQ a) (sqQ b),F _ _ _ B.ne']
  nlinarith only [J]

theorem gauss_orth_bound (a b : Q2) (A : 0<sqQ a) (B : sqQ a≤sqQ b) (H : |2*dotQ a b|≤sqQ a) :
    let m := dotQ a b/sqQ a
    let q := orthSecondQ a b m
    dotQ a q=0 ∧ 3*sqQ a/4≤sqQ q := by
  let m := dotQ a b/sqQ a
  let q := orthSecondQ a b m
  have J : m*sqQ a=dotQ a b := div_mul_cancel₀ _ A.ne'
  have E : |dotQ a b|≤sqQ a/2 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℚ)≤2)] at H
    linarith only [H]
  obtain ⟨L,U⟩ := abs_le.mp E
  have M : |m|≤1/2 := abs_le.mpr ⟨(le_div_iff₀ A).mpr (by linarith only [L]),
    (div_le_iff₀ A).mpr (by linarith only [U])⟩
  have Q : sqQ q=sqQ b-2*m*dotQ a b+m^2*sqQ a := by
    unfold q sqQ orthSecondQ dotQ
    ring
  have N : sqQ q=sqQ b-m^2*sqQ a := by
    rw [← J] at Q
    nlinarith only [Q]
  have P := mul_le_mul_of_nonneg_right (Spatial.halfSquare m M) A.le
  refine ⟨?_,by linarith only [N,P,B]⟩
  change dotQ a q=0
  rw [dot_commQ2 a q]
  change dotQ (orthSecondQ a b m) a=0
  rw [dot_orth₂,dot_commQ2 b a]
  have T : dotQ a a=sqQ a := by unfold dotQ sqQ; ring
  rw [T,J,sub_self]

theorem gauss_rounding_energy (a b w : Q2) (A : 0<sqQ a) (B : sqQ a≤sqQ b)
    (H : |2*dotQ a b|≤sqQ a)
    (E₁ : |dotQ a w|≤1/2)
    (E₂ : |dotQ b w-(dotQ a b/sqQ a)*dotQ a w|≤1/2) :
    sqQ w≤7/(12*sqQ a) := by
  let q := orthSecondQ a b (dotQ a b/sqQ a)
  obtain ⟨Q,S⟩ := gauss_orth_bound a b A B H
  change 3*sqQ a/4≤sqQ q at S
  have Pos : 0<sqQ q := by linarith only [A,S]
  have T : sqQ a/(4/3:ℚ)≤sqQ q := by
    rw [show sqQ a/(4/3:ℚ)=3*sqQ a/4 by ring]
    exact S
  have X : |dotQ q w|≤1/2 := by unfold q; rwa [dot_orth₂]
  have L := Spatial.divide_energy_le (dotQ a w) (sqQ a) (sqQ a) 1 (1/2) A (by norm_num) (by simp) E₁
  have R := Spatial.divide_energy_le (dotQ q w) (sqQ a) (sqQ q) (4/3) (1/2) A (by norm_num) T X
  rw [orth_energy₂ a q w Q A Pos]
  calc
    _ ≤ 1*(1/2:ℚ)^2/sqQ a+(4/3:ℚ)*(1/2)^2/sqQ a := add_le_add L R
    _ = _ := by rw [← add_div,← div_div]; norm_num

theorem gauss_small_error (a w : Q2) (A : 0<sqQ a) (H : sqQ w≤7/(12*sqQ a)) (G : 343≤48*sqQ a) :
    sqQ w≤(2/7:ℚ)^2 := by
  refine H.trans ?_
  apply (div_le_iff₀ (show 0<12*sqQ a by positivity)).mpr
  nlinarith only [G]

theorem planarAdjusted_simplex (w : Q2) (R : sqQ w≤(2/7:ℚ)^2) :
    0≤2/7+w.1 ∧ 0≤2/7+w.2 ∧ (2/7+w.1)+(2/7+w.2)≤1 := by
  unfold sqQ at R
  have H (x : ℚ) (X : x^2≤(2/7:ℚ)^2) : 0≤(2/7:ℚ)+x := by
    by_contra! E
    have F := sq_lt_of_nonneg (2/7) (-x) (by norm_num) (by linarith only [E])
    nlinarith only [F,X]
  refine ⟨H _ (by linarith only [R,sq_nonneg w.2]),H _ (by linarith only [R,sq_nonneg w.1]),?_⟩
  by_contra! E
  have P := sq_lt_of_nonneg (3/7) (w.1+w.2) (by norm_num) (by linarith only [E])
  have T : (w.1+w.2)^2≤2*(w.1^2+w.2^2) := by nlinarith only [sq_nonneg (w.1-w.2)]
  linarith only [P,T,R]

#print axioms gauss_rounding_energy
#print axioms planarAdjusted_simplex
end BurningVerified.Symbolic.Refute.Planar
