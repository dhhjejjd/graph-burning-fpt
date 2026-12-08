import ShearWidth2
set_option maxHeartbeats 3300000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport ReducedScan _root_.BurningVerified.Symbolic.Refute.Lattice

def shearEnergyHigh (T : Tri) : Prop :=
  7*((metricScale (shearedTri T):ℤ)^2)≤sqZ (metricFrame (shearedTri T)).p
instance (T : Tri) : Decidable (shearEnergyHigh T) := inferInstanceAs (Decidable (_≤_ : Prop))

def shearNormal (base : List Row) : Z2 :=
  if 0<(bestTriangle base).resolving then (metricFrame (shearedTri (bestTriangle base))).u
  else bestNormal base

theorem shearNormal_primitive (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) : divisor (vectorAt (shearNormal base))=1 := by
  unfold shearNormal
  split
  · rename_i H
    have D : triDet (bestTriangle base)≠0 := tri_det_nz _ H
    have U : triDet (shearedTri (bestTriangle base))≠0 := by
      rw [sheared_tri_det]
      exact mul_ne_zero (by norm_num) D
    exact gauss_normal_primitive _ _ (metric_det_ne _ U)
  · exact (bestNormal_exact base W B).1

theorem shear_small_width (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩)
    (H : ¬(0<(bestTriangle base).resolving ∧ shearEnergyHigh (bestTriangle base))) :
    planarWidth (verticesOf base) (shearNormal base)<6 := by
  let T := bestTriangle base
  let U := shearedTri T
  by_cases G : 0<T.resolving
  · have D : triDet T≠0 := tri_det_nz _ G
    have D₁ : triDet U≠0 := by dsimp [U]; rw [sheared_tri_det]; exact mul_ne_zero (by norm_num) D
    let S := metricFrame U
    let t : ℚ := (metricScale U:ℚ)^2
    have T0 : 0<t := pow_pos (by exact_mod_cast denom4_pos (transposeCol₁ U) (transposeCol₂ U)) _
    have N : sqZ S.p<7*((metricScale U:ℤ)^2) := lt_of_not_ge (fun J=>H ⟨G,J⟩)
    have N' : (sqZ S.p:ℚ)<7*t := by
      have J : (sqZ S.p:ℚ)<((7*((metricScale U:ℤ)^2):ℤ):ℚ) := by exact_mod_cast N
      simpa only [t,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using J
    rw [(metric_gram U D₁).1] at N'
    have K : sqQ (transposeQ U S.u)<7 := by
      apply (mul_lt_mul_iff_of_pos_left T0).mp
      rw [mul_comm t 7]
      exact N'
    have Q := skew_outer_bound base W B G S.u
    have R : shearNormal base=S.u := by unfold shearNormal; exact if_pos G
    rw [R]
    by_contra! Z
    have E := square_le_of_abs 6 _ (by norm_num; exact Z)
    change (planarWidth (verticesOf base) S.u)^2≤(65/16:ℚ)*sqQ (transposeQ U S.u) at Q
    linarith only [Q,K,E]
  · obtain ⟨z,_,Z,Q⟩ := bestRaw_flat base G
    have R : shearNormal base=bestNormal base := by unfold shearNormal; exact if_neg G
    rw [R]
    have E := (bestNormal_exact base W B).2 _ Z
    linarith only [E,Q]

theorem shear_large_original (base : List Row) (W : wellScoped 2 base)
    (H : 0<(bestTriangle base).resolving) (K : shearEnergyHigh (bestTriangle base)) :
    check ⟨2,base⟩ [ (shearedPlanarModel (bestTriangle base)).1,
      (shearedPlanarModel (bestTriangle base)).2 ]=true := by
  let T := bestTriangle base
  let z := shearedPlanarModel T
  have D := tri_det_nz (verticesOf base) H
  obtain ⟨P,Q,R,_⟩ := maxTriangle_valid (verticesOf base) H
  have F := shear_large_model (base.map rowData) T
    (vertex_admissible _ _ P) (vertex_admissible _ _ Q) (vertex_admissible _ _ R) D K
  exact point_model_check base W z F

#print axioms shear_small_width
#print axioms shear_large_original
end BurningVerified.Symbolic.Refute.Planar
