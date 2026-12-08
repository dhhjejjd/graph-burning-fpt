import PlanarAdjustedModel
import PlanarExactDirection
import PlanarFull
set_option maxHeartbeats 3500000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

theorem adjusted_small_width (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩)
    (H : 0<(bestTriangle base).resolving)
    (K : 48*sqZ (metricFrame (bestTriangle base)).p < 343*((metricScale (bestTriangle base):ℤ)^2)) :
    planarWidth (verticesOf base) (bestNormal base)<8 := by
  let T := bestTriangle base
  let S := metricFrame T
  let t : ℚ := (metricScale T:ℚ)^2
  have D := tri_det_nz (verticesOf base) H
  have P : 0<t := pow_pos (by exact_mod_cast denom4_pos (transposeCol₁ T) (transposeCol₂ T)) _
  have J : 48*(sqZ S.p:ℚ)<343*t := by
    have E : ((48*sqZ S.p:ℤ):ℚ)<((343*((metricScale T:ℤ)^2):ℤ):ℚ) := by exact_mod_cast K
    simpa only [t,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using E
  have E : (sqZ S.p:ℚ)=t*sqQ (transposeQ T S.u) := (metric_gram T D).1
  rw [E] at J
  have Eq : (48:ℚ)*sqQ (transposeQ T S.u)<343 := (mul_lt_mul_iff_of_pos_left P).mp
    (show t*(48*sqQ (transposeQ T S.u))<t*343 by linarith only [J])
  have K := tri_outer_bound base W B H S.u
  have U : planarWidth (verticesOf base) S.u<8 := by
    by_contra! N
    have E' := ReducedScan.square_le_of_abs 8 (planarWidth (verticesOf base) S.u) (by norm_num; exact N)
    linarith only [K,Eq,E']
  have V : S.u≠(0,0) := by
    have F := (frameValid T D).1.2.2
    change |detZ S.u S.v|=1 at F
    intro Y
    rw [Y] at F
    simp [detZ] at F
  exact ((bestNormal_exact base W B).2 S.u V).trans_lt U

theorem adjusted_large_original (base : List Row) (W : wellScoped 2 base)
    (H : 0<(bestTriangle base).resolving)
    (K : 343*((metricScale (bestTriangle base):ℤ)^2)≤48*sqZ (metricFrame (bestTriangle base)).p) :
    check ⟨2,base⟩ [ (adjustedPlanarModel (bestTriangle base)).1,
      (adjustedPlanarModel (bestTriangle base)).2 ]=true := by
  let T := bestTriangle base
  let z := adjustedPlanarModel T
  let xs := [z.1,z.2]
  have D := tri_det_nz (verticesOf base) H
  obtain ⟨P,Q,R,_⟩ := maxTriangle_valid (verticesOf base) H
  have F := adjusted_large_model (base.map rowData) T
    (vertex_admissible _ _ P) (vertex_admissible _ _ Q) (vertex_admissible _ _ R) D K
  exact point_model_check base W z F

#print axioms adjusted_small_width
#print axioms adjusted_large_original
end BurningVerified.Symbolic.Refute.Planar
