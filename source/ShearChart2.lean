import ShearSimplex2
set_option maxHeartbeats 3000000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport ReducedScan _root_.BurningVerified.Symbolic.Refute.Lattice

def shearedTri (T : Tri) : Tri :=
  mkTri T.first T.second (triPoint T (-4/7) (8/7))

theorem shear_tri_vector₁ (T : Tri) : triVector1 (shearedTri T)=triVector1 T := rfl

theorem shear_tri_vector₂ (T : Tri) :
    triVector2 (shearedTri T)=
      ((-4/7)*(triVector1 T).1+(8/7)*(triVector2 T).1,
       (-4/7)*(triVector1 T).2+(8/7)*(triVector2 T).2) := by
  apply Prod.ext <;> simp [shearedTri,mkTri,triPoint,moveQ,triVector1,triVector2,subQ] <;> ring

theorem sheared_tri_det (T : Tri) : triDet (shearedTri T)=(8/7)*triDet T := by
  unfold triDet
  rw [shear_tri_vector₁,shear_tri_vector₂]
  simp [detQ]
  ring

theorem shear_coordinates (T : Tri) (x : Q2) (D : triDet T≠0) :
    coordinates (shearedTri T) x=shearChart (coordinates T x) := by
  have F : (shearedTri T).first=T.first := rfl
  unfold coordinates
  rw [sheared_tri_det,F,shear_tri_vector₁,shear_tri_vector₂]
  let a := triVector1 T
  let b := triVector2 T
  let y := subQ x T.first
  let d := triDet T
  have c : d≠0 := D
  have R : (8/7:ℚ)*d≠0 := mul_ne_zero (by norm_num) c
  have E : detQ y ((-4/7)*a.1+(8/7)*b.1,(-4/7)*a.2+(8/7)*b.2)=
      (8/7)*detQ y b+(4/7)*detQ a y := by unfold detQ; ring
  apply Prod.ext
  · change detQ y ((-4/7)*a.1+(8/7)*b.1,(-4/7)*a.2+(8/7)*b.2)/((8/7)*d)=
      detQ y b/d+(detQ a y/d)/2
    apply (div_eq_iff R).mpr
    rw [E,add_mul]
    have A := div_mul_cancel₀ (detQ y b) c
    have B := div_mul_cancel₀ (detQ a y) c
    calc
      _ = (8/7)*((detQ y b/d)*d)+(4/7)*((detQ a y/d)*d) := by rw [A,B]
      _ = _ := by ring
  · change detQ a y/((8/7)*d)=7*(detQ a y/d)/8
    apply (div_eq_iff R).mpr
    calc
      _ = (detQ a y/d)*d := (div_mul_cancel₀ _ c).symm
      _ = _ := by ring

theorem vertex_nonnegative_sum (ps : List Q2) (x : Q2)
    (P : x∈ps) (H : 0<(maxTriangle ps).resolving) :
    let u := coordinates (maxTriangle ps) x
    0≤u.1+u.2 := by
  let T := maxTriangle ps
  obtain ⟨_,Q,R,E⟩ := maxTriangle_valid ps H
  have B := (maxTriangle_bounds ps x T.second T.third P Q R).trans_eq E
  have D : triDet T≠0 := tri_det_nz ps H
  let a := triVector1 T
  let b := triVector2 T
  let y := subQ x T.first
  have F : detQ (subQ T.second x) (subQ T.third x)=triDet T-detQ y b-detQ a y := by
    unfold triDet y b a triVector1 triVector2 subQ detQ
    ring
  rw [F] at B
  have B' : |(triDet T-detQ y b-detQ a y)/triDet T|≤1 := by
    apply (mul_le_mul_iff_of_pos_right (abs_pos.mpr D)).mp
    rw [← abs_mul,div_mul_cancel₀ _ D,one_mul]
    exact B
  have K : (triDet T-detQ y b-detQ a y)/triDet T =
      1-(detQ y b/triDet T+detQ a y/triDet T) := by rw [sub_div,sub_div,div_self D]; ring
  rw [K] at B'
  have U := (abs_le.mp B').2
  change 0≤detQ y b/triDet T+detQ a y/triDet T
  linarith

#print axioms shear_coordinates
#print axioms vertex_nonnegative_sum
end BurningVerified.Symbolic.Refute.Planar
