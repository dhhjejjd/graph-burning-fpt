import ReducedGaussBound
import PlanarCover
set_option maxHeartbeats 2200000
namespace BurningVerified.Symbolic.Refute.ReducedScan
open Planar

def frameMetric (s : Frame) : Metric2 :=
  let g : ℚ := (sqZ s.p:ℚ)
  let d : ℚ := (dotZ s.p s.q:ℚ)
  ⟨g,(sqZ s.q:ℚ)-d^2/g,d/g⟩

theorem frameMetric_reduced (s : Frame) (R : s.Reduced) : (frameMetric s).GaussReduced := by
  obtain ⟨A,B,C⟩ := R
  let g : ℚ := (sqZ s.p:ℚ)
  let n : ℚ := (sqZ s.q:ℚ)
  let d : ℚ := (dotZ s.p s.q:ℚ)
  have G : 0<g := by dsimp [g]; exact_mod_cast A
  have N : g≤n := by dsimp [g,n]; exact_mod_cast B
  have H : |2*d|≤g := by dsimp [g,d]; exact_mod_cast C
  have Lack : |d|≤g/2 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℚ)≤2)] at H
    linarith only [H]
  have K := square_le_of_abs d (g/2) Lack
  have E : d^2/g≤g/4 := by
    apply (div_le_iff₀ G).mpr
    nlinarith only [K]
  change 0<g ∧ 3*g/4≤n-d^2/g ∧ |d/g|≤1/2
  refine ⟨G,by linarith only [N,E],?_⟩
  obtain ⟨I,J⟩ := abs_le.mp Lack
  exact abs_le.mpr ⟨(le_div_iff₀ G).mpr (by linarith only [I]),
    (div_le_iff₀ G).mpr (by linarith only [J])⟩

theorem frameMetric_energy (s : Frame) (R : s.Reduced) (z : Z2) :
    (frameMetric s).energy z.1 z.2=(sqZ (zcomb s.p s.q z):ℚ) := by
  let g : ℚ := (sqZ s.p:ℚ)
  let n : ℚ := (sqZ s.q:ℚ)
  let d : ℚ := (dotZ s.p s.q:ℚ)
  have G : 0<g := by dsimp [g]; exact_mod_cast R.1
  let u := d/g
  have U : u*g=d := div_mul_cancel₀ _ G.ne'
  have S : d^2/g=d*u := by rw [pow_two,mul_div_assoc]
  change ((z.1:ℚ)+u*z.2)^2*g+(z.2:ℚ)^2*(n-d^2/g)=_
  calc
    _ = (z.1:ℚ)^2*g+2*(z.1:ℚ)*z.2*(u*g)+(z.2:ℚ)^2*n+
          (z.2:ℚ)^2*u*(u*g-d) := by rw [S]; ring
    _ = (sqZ (zcomb s.p s.q z):ℚ) := by
      rw [U,sub_self,mul_zero,add_zero]
      unfold g n d sqZ dotZ zcomb
      push_cast
      ring

#print axioms frameMetric_reduced
#print axioms frameMetric_energy
end BurningVerified.Symbolic.Refute.ReducedScan
