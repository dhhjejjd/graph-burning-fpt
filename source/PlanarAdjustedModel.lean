import PlanarNearestPlane
import PlanarCover
set_option maxHeartbeats 4200000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def adjustedCenter (T : Tri) : Q2 := triPoint T (2/7) (2/7)

def adjustedPlanarModel (T : Tri) : Z2 :=
  let S := metricFrame T
  let a := transposeQ T S.u
  let b := transposeQ T S.v
  let μ := dotQ a b/sqQ a
  let x := adjustedCenter T
  let u := rounded (linZQ S.u x)
  let v := rounded (linZQ S.v x+μ*((u:ℚ)-linZQ S.u x))
  untranspose S.u S.v u v

theorem linAdjustedCenter (T : Tri) (z : Z2) :
    linZQ z (adjustedCenter T)=linZQ z T.first+dotQ (transposeQ T z) (2/7,2/7) := by
  unfold adjustedCenter triPoint transposeQ moveQ dotQ linZQ
  ring

theorem adjusted_large_model (rows : List QRow) (T : Tri)
    (P : Feas rows T.first) (Q : Feas rows T.second) (R : Feas rows T.third)
    (D : triDet T≠0)
    (H : 343*((metricScale T:ℤ)^2)≤48*sqZ (metricFrame T).p) :
    Feas rows (quotVec (adjustedPlanarModel T)) := by
  let S := metricFrame T
  let a := transposeQ T S.u
  let b := transposeQ T S.v
  let μ := dotQ a b/sqQ a
  let z := quotVec (adjustedPlanarModel T)
  let w := subQ (coordinates T z) (2/7,2/7)
  let x := adjustedCenter T
  let u := rounded (linZQ S.u x)
  let v := rounded (linZQ S.v x+μ*((u:ℚ)-linZQ S.u x))
  let t : ℚ := (metricScale T:ℚ)^2
  have T0 : 0<t := pow_pos (by exact_mod_cast denom4_pos (transposeCol₁ T) (transposeCol₂ T)) _
  have HH' : (343:ℚ)*t≤48*(sqZ S.p:ℚ) := by
    have Y : ((343*((metricScale T:ℤ)^2):ℤ):ℚ)≤((48*sqZ S.p:ℤ):ℚ) := by exact_mod_cast H
    simpa only [t,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using Y
  have ⟨E,_,_,_⟩ := metric_gram T D
  change (sqZ S.p:ℚ)=t*sqQ a at E
  rw [E] at HH'
  have HH : (343:ℚ)≤48*sqQ a := (mul_le_mul_iff_of_pos_left T0).mp
    (show t*343≤t*(48*sqQ a) by linarith only [HH'])
  obtain ⟨A,L,M,_⟩ := metric_reduced T D
  have DD : |detZ S.u S.v|=1 := (gauss_reduced _ _ (metric_det_ne T D)).1.2.2
  obtain ⟨I,J⟩ := untranspose_identity S.u S.v DD u v
  have eval (c : Z2) : dotQ (transposeQ T c) w=linZQ c z-linZQ c x := by
    rw [metric_width_form T c z D,show x=adjustedCenter T from rfl,linAdjustedCenter]
    unfold w subQ dotQ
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
  have F := gauss_small_error a w A (gauss_rounding_energy a b w A L M X Y) HH
  obtain ⟨K1,K2,K3⟩ := planarAdjusted_simplex w F
  have T1 : (2/7:ℚ)+w.1=(coordinates T z).1 := by unfold w subQ; ring
  have T2 : (2/7:ℚ)+w.2=(coordinates T z).2 := by unfold w subQ; ring
  rw [T1] at K1 K3
  rw [T2] at K2 K3
  change Feas rows z
  rw [← coordinates_roundtrip T z D]
  exact triangle_contains rows T _ _ P Q R K1 K2 K3

#print axioms adjusted_large_model
end BurningVerified.Symbolic.Refute.Planar
