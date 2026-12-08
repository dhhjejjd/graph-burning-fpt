import ShearChart2
set_option maxHeartbeats 4200000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def shearCenter (T : Tri) : Q2 := triPoint T (1/3) (1/3)

def shearedPlanarModel (T : Tri) : Z2 :=
  let U := shearedTri T
  let S := metricFrame U
  let a := transposeQ U S.u
  let b := transposeQ U S.v
  let μ := dotQ a b/sqQ a
  let x := shearCenter T
  let u := rounded (linZQ S.u x)
  let v := rounded (linZQ S.v x+μ*((u:ℚ)-linZQ S.u x))
  untranspose S.u S.v u v

theorem coords_shear_center (T : Tri) (D : triDet T≠0) :
    coordinates T (shearCenter T)=(1/3,1/3) := by
  apply Prod.ext
  · change detQ (subQ (shearCenter T) T.first) (triVector2 T)/triDet T = 1/3
    apply (div_eq_iff D).mpr
    unfold shearCenter triPoint triDet detQ moveQ subQ
    ring
  · change detQ (triVector1 T) (subQ (shearCenter T) T.first)/triDet T = 1/3
    apply (div_eq_iff D).mpr
    unfold shearCenter triPoint triDet detQ moveQ subQ
    ring

theorem shear_diff (p q : Q2) : subQ (shearChart p) (shearChart q)=shearChart (subQ p q) := by
  apply Prod.ext <;> simp [subQ,shearChart] <;> ring

theorem shear_large_model (rows : List QRow) (T : Tri)
    (P : Feas rows T.first) (Q : Feas rows T.second) (R : Feas rows T.third)
    (D : triDet T≠0)
    (H : 7*((metricScale (shearedTri T):ℤ)^2)≤sqZ (metricFrame (shearedTri T)).p) :
    Feas rows (quotVec (shearedPlanarModel T)) := by
  let U := shearedTri T
  let S := metricFrame U
  let a := transposeQ U S.u
  let b := transposeQ U S.v
  let μ := dotQ a b/sqQ a
  let z := quotVec (shearedPlanarModel T)
  let w := subQ (coordinates U z) (coordinates U (shearCenter T))
  let x := shearCenter T
  let u := rounded (linZQ S.u x)
  let v := rounded (linZQ S.v x+μ*((u:ℚ)-linZQ S.u x))
  let t : ℚ := (metricScale U:ℚ)^2
  have D₁ : triDet U≠0 := by dsimp [U]; rw [sheared_tri_det]; exact mul_ne_zero (by norm_num) D
  have T0 : 0<t := pow_pos (by exact_mod_cast denom4_pos (transposeCol₁ U) (transposeCol₂ U)) _
  have HH' : (7:ℚ)*t≤(sqZ S.p:ℚ) := by
    have Y : ((7*((metricScale U:ℤ)^2):ℤ):ℚ)≤(sqZ S.p:ℚ) := by exact_mod_cast H
    simpa only [t,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using Y
  have ⟨E,_,_,_⟩ := metric_gram U D₁
  change (sqZ S.p:ℚ)=t*sqQ a at E
  rw [E] at HH'
  have HH : (7:ℚ)≤sqQ a := (mul_le_mul_iff_of_pos_left T0).mp
    (show t*7≤t*sqQ a by linarith only [HH'])
  obtain ⟨A,L,M,_⟩ := metric_reduced U D₁
  have DD : |detZ S.u S.v|=1 := (gauss_reduced _ _ (metric_det_ne U D₁)).1.2.2
  obtain ⟨I,J⟩ := untranspose_identity S.u S.v DD u v
  have eval (c : Z2) : dotQ (transposeQ U c) w=linZQ c z-linZQ c x := by
    rw [metric_width_form U c z D₁,metric_width_form U c x D₁]
    unfold w subQ dotQ
    change dotQ _ (subQ (coordinates U z) (coordinates U x)) = _
    unfold subQ dotQ
    ring
  have A' : linZQ S.u z=(u:ℚ) := by
    have K := congrArg (fun j : ℤ=>(j:ℚ)) I
    change linZQ S.u (quotVec (untranspose S.u S.v u v))=(u:ℚ)
    simp only [dotZ,Int.cast_add,Int.cast_mul] at K
    exact K
  have B' : linZQ S.v z=(v:ℚ) := by
    have K := congrArg (fun j : ℤ=>(j:ℚ)) J
    change linZQ S.v (quotVec (untranspose S.u S.v u v))=(v:ℚ)
    simp only [dotZ,Int.cast_add,Int.cast_mul] at K
    exact K
  have V1 : dotQ a w=(u:ℚ)-linZQ S.u x := (eval S.u).trans (by rw [A'])
  have V2 : dotQ b w=(v:ℚ)-linZQ S.v x := (eval S.v).trans (by rw [B'])
  have X : |dotQ a w|≤1/2 := by rw [V1]; exact rounded_coeff_error _
  have Y : |dotQ b w-μ*dotQ a w|≤1/2 := by
    rw [V1,V2]
    have K : (v:ℚ)-linZQ S.v x-μ*((u:ℚ)-linZQ S.u x)=
        (v:ℚ)-(linZQ S.v x+μ*((u:ℚ)-linZQ S.u x)) := by ring
    rw [K]
    exact rounded_coeff_error _
  have F : sqQ w≤1/12 := by
    refine (gauss_rounding_energy a b w A L M X Y).trans ?_
    apply (div_le_iff₀ (show 0<12*sqQ a by positivity)).mpr
    linarith only [HH]
  have R' : unshearChart w=subQ (coordinates T z) (1/3,1/3) := by
    unfold w U
    rw [shear_coordinates _ _ D,shear_coordinates _ _ D,shear_diff,shear_roundtrip,coords_shear_center _ D]
  obtain ⟨K1,K2,K3⟩ := shear_centroid_ball w F
  rw [R'] at K1 K2 K3
  have T1 : (1/3:ℚ)+(subQ (coordinates T z) (1/3,1/3)).1=(coordinates T z).1 := by unfold subQ; ring
  have T2 : (1/3:ℚ)+(subQ (coordinates T z) (1/3,1/3)).2=(coordinates T z).2 := by unfold subQ; ring
  rw [T1] at K1 K3
  rw [T2] at K2 K3
  change Feas rows z
  rw [← coordinates_roundtrip T z D]
  exact triangle_contains rows T _ _ P Q R K1 K2 K3

#print axioms shear_large_model
end BurningVerified.Symbolic.Refute.Planar
