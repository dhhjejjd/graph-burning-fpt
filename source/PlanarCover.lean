import PlanarMetric
set_option maxHeartbeats 3800000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def quotVec (v : Z2) : Q2 := (v.1,v.2)
def dualFirst (a b : Q2) : Q2 := (b.2/detQ a b, -b.1/detQ a b)
def dualSecond (a b : Q2) : Q2 := (-a.2/detQ a b, a.1/detQ a b)

theorem sqDualFirst (a b : Q2) : sqQ (dualFirst a b)=sqQ b/(detQ a b)^2 := by
  simp only [sqQ,dualFirst,div_pow,neg_sq,add_div]
  ring

theorem sqDualSecond (a b : Q2) : sqQ (dualSecond a b)=sqQ a/(detQ a b)^2 := by
  simp only [sqQ,dualSecond,div_pow,neg_sq,add_div]
  ring

theorem gram_detQ (a b : Q2) : (detQ a b)^2=sqQ a*sqQ b-(dotQ a b)^2 := by
  unfold detQ sqQ dotQ; ring

theorem dual_reconstruct (a b z : Q2) (D : detQ a b≠0) :
    z.1=dotQ a z*(dualFirst a b).1+dotQ b z*(dualSecond a b).1 ∧
      z.2=dotQ a z*(dualFirst a b).2+dotQ b z*(dualSecond a b).2 := by
  have H1 : dotQ a z*b.2+dotQ b z*(-a.2)=z.1*detQ a b := by
    unfold detQ dotQ; ring
  have H2 : dotQ a z*(-b.1)+dotQ b z*a.1=z.2*detQ a b := by
    unfold detQ dotQ; ring
  constructor
  · change z.1=dotQ a z*(b.2/detQ a b)+dotQ b z*(-a.2/detQ a b)
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,H1,mul_div_cancel_right₀ _ D]
  · change z.2=dotQ a z*(-b.1/detQ a b)+dotQ b z*(a.1/detQ a b)
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,H2,mul_div_cancel_right₀ _ D]

theorem scaled_frame (T : Tri) (D : triDet T≠0) :
    let S := metricFrame T
    let a := transposeQ T S.u
    let b := transposeQ T S.v
    (S.p.1:ℚ)=(metricScale T:ℚ)*a.1 ∧ (S.p.2:ℚ)=(metricScale T:ℚ)*a.2 ∧
      (S.q.1:ℚ)=(metricScale T:ℚ)*b.1 ∧ (S.q.2:ℚ)=(metricScale T:ℚ)*b.2 := by
  let S := metricFrame T
  obtain ⟨⟨P,Q,_⟩,_⟩ := gauss_reduced (metricCol₁ T) (metricCol₂ T) (metric_det_ne T D)
  change S.p=zcomb (metricCol₁ T) (metricCol₂ T) S.u at P
  change S.q=zcomb (metricCol₁ T) (metricCol₂ T) S.v at Q
  exact ⟨P.symm ▸ (scaled_vec_metric T S.u).1,P.symm ▸ (scaled_vec_metric T S.u).2,
    Q.symm ▸ (scaled_vec_metric T S.v).1,Q.symm ▸ (scaled_vec_metric T S.v).2⟩

theorem metric_gram (T : Tri) (D : triDet T≠0) :
    let S := metricFrame T
    let a := transposeQ T S.u
    let b := transposeQ T S.v
    (sqZ S.p:ℚ)=(metricScale T:ℚ)^2*sqQ a ∧
      (sqZ S.q:ℚ)=(metricScale T:ℚ)^2*sqQ b ∧
      (dotZ S.p S.q:ℚ)=(metricScale T:ℚ)^2*dotQ a b ∧
      (detZ S.p S.q:ℚ)=(metricScale T:ℚ)^2*detQ a b := by
  obtain ⟨A,B,C,E⟩ := scaled_frame T D
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [sqZ,dotZ,sqQ,dotQ,detZ,detQ] <;> push_cast
  · rw [A,B]; ring
  · rw [C,E]; ring
  · rw [A,B,C,E]; ring
  · rw [A,B,C,E]; ring

theorem metric_reduced (T : Tri) (D : triDet T≠0) :
    let S := metricFrame T
    let a := transposeQ T S.u
    let b := transposeQ T S.v
    0<sqQ a ∧ sqQ a≤sqQ b ∧ |2*dotQ a b|≤sqQ a ∧ detQ a b≠0 := by
  let S := metricFrame T
  let a := transposeQ T S.u
  let b := transposeQ T S.v
  let x : ℚ := (metricScale T:ℚ)^2
  have P : 0<(metricScale T:ℚ) := by exact_mod_cast denom4_pos (transposeCol₁ T) (transposeCol₂ T)
  have X : 0<x := pow_pos P _
  have ⟨A,B,C,E⟩ := metric_gram T D
  change (sqZ S.p:ℚ)=x*sqQ a at A
  change (sqZ S.q:ℚ)=x*sqQ b at B
  change (dotZ S.p S.q:ℚ)=x*dotQ a b at C
  change (detZ S.p S.q:ℚ)=x*detQ a b at E
  obtain ⟨V,G⟩ := gauss_reduced (metricCol₁ T) (metricCol₂ T) (metric_det_ne T D)
  have N := valid_det_ne (metricCol₁ T) (metricCol₂ T) S V (metric_det_ne T D)
  have H1 : (0:ℚ)<sqZ S.p := by exact_mod_cast G.1
  have H2 : (sqZ S.p:ℚ)≤(sqZ S.q:ℚ) := by exact_mod_cast G.2.1
  have H3 : |2*(dotZ S.p S.q:ℚ)|≤(sqZ S.p:ℚ) := by exact_mod_cast G.2.2
  rw [A] at H1
  rw [A,B] at H2
  rw [A,C,← mul_assoc,mul_comm (2:ℚ) x,mul_assoc,abs_mul,abs_of_pos X] at H3
  have A0 : 0<sqQ a := (mul_lt_mul_iff_of_pos_left X).mp (by simpa only [mul_zero] using H1)
  refine ⟨A0,(mul_le_mul_iff_of_pos_left X).mp H2,
    (mul_le_mul_iff_of_pos_left X).mp H3,?_⟩
  intro F
  rw [F,mul_zero] at E
  exact N (by exact_mod_cast E)

theorem untranspose_identity (a b : Z2) (D : |detZ a b|=1) (x y : ℤ) :
    dotZ a (untranspose a b x y)=x ∧ dotZ b (untranspose a b x y)=y := by
  let u : Z2 := (a.1,b.1)
  let v : Z2 := (a.2,b.2)
  have E : detZ u v=detZ a b := by unfold u v detZ; ring
  have F : zcomb u v (basisCoords u v (x,y))=(x,y) := basis_roundtrip u v _ (by rwa [E])
  have Q : untranspose a b x y=basisCoords u v (x,y) := by
    have J (k : ℤ) : k/detZ a b=detZ a b*k := by
      rcases determinant_sign a b D with S|S
      · simp [S]
      · simp [S,Int.ediv_neg]
    unfold untranspose basisCoords
    dsimp only
    rw [E,J,J]
    apply Prod.ext <;> (simp only [u,v,detZ]; ring)
  rw [Q]
  exact ⟨congrArg Prod.fst F,congrArg Prod.snd F⟩

def centerQ (T : Tri) : Q2 :=
  (T.first.1+((triVector1 T).1+(triVector2 T).1)/4,
    T.first.2+((triVector1 T).2+(triVector2 T).2)/4)

def bigModel (T : Tri) : Z2 :=
  let s := metricFrame T
  untranspose s.u s.v (rounded (linZQ s.u (centerQ T))) (rounded (linZQ s.v (centerQ T)))

theorem dot_transpose_center (T : Tri) (z : Z2) :
    linZQ z (centerQ T)=linZQ z T.first+dotQ (transposeQ T z) (1/4,1/4) := by
  unfold centerQ dotQ transposeQ
  simp only [linZQ]
  ring

theorem large_basis_point (rows : List QRow) (T : Tri)
    (P : Feas rows T.first) (Q : Feas rows T.second) (R : Feas rows T.third)
    (D : triDet T≠0)
    (H : 64*((metricScale T:ℤ)^2)≤3*sqZ (metricFrame T).p) :
    Feas rows (quotVec (bigModel T)) := by
  let S := metricFrame T
  let a := transposeQ T S.u
  let b := transposeQ T S.v
  let z := quotVec (bigModel T)
  let w := subQ (coordinates T z) (1/4,1/4)
  let t : ℚ := (metricScale T:ℚ)^2
  have T0 : 0<t := pow_pos (by exact_mod_cast denom4_pos (transposeCol₁ T) (transposeCol₂ T)) _
  have HW : 64*t≤3*(sqZ S.p:ℚ) := by
    have Y : ((64*((metricScale T:ℤ)^2):ℤ):ℚ)≤((3*sqZ S.p:ℤ):ℚ) := by exact_mod_cast H
    simpa only [t,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using Y
  have ⟨E,_,_,_⟩ := metric_gram T D
  change (sqZ S.p:ℚ)=t*sqQ a at E
  rw [E] at HW
  have HH : (64:ℚ)≤3*sqQ a := (mul_le_mul_iff_of_pos_left T0).mp
    (show t*64≤t*(3*sqQ a) by linarith)
  obtain ⟨A,L,M,N⟩ := metric_reduced T D
  obtain ⟨_,DA,DB⟩ := gramCover_components (sqQ a) (dotQ a b) (sqQ b) (detQ a b)
    A L M (gram_detQ a b) HH
  have D1 : sqQ (dualFirst a b)≤1/16 := (sqDualFirst a b) ▸ DA
  have D2 : sqQ (dualSecond a b)≤1/16 := (sqDualSecond a b) ▸ DB
  have DD : |detZ S.u S.v|=1 :=
    (gauss_reduced (metricCol₁ T) (metricCol₂ T) (metric_det_ne T D)).1.2.2
  obtain ⟨H1,H2⟩ := untranspose_identity S.u S.v DD
    (rounded (linZQ S.u (centerQ T))) (rounded (linZQ S.v (centerQ T)))
  have J (c : Z2) (F : dotZ c (bigModel T)=rounded (linZQ c (centerQ T))) :
      |dotQ (transposeQ T c) w|≤1/2 := by
    have K : linZQ c z=(rounded (linZQ c (centerQ T)):ℚ) := by
      have Z := congrArg (fun i : ℤ=>(i:ℚ)) F
      simp only [dotZ,Int.cast_add,Int.cast_mul] at Z
      exact Z
    rw [metric_width_form T c z D] at K
    have W := rounded_coeff_error (linZQ c (centerQ T))
    change |(rounded (linZQ c (centerQ T)):ℚ)-linZQ c (centerQ T)|≤1/2 at W
    rw [← K,dot_transpose_center] at W
    have Q : dotQ (transposeQ T c) w =
        (linZQ c T.first+dotQ (transposeQ T c) (coordinates T z))-
          (linZQ c T.first+dotQ (transposeQ T c) (1/4,1/4)) := by
      unfold w subQ dotQ
      ring
    rwa [Q]
  obtain ⟨W1,W2⟩ := dual_reconstruct a b w N
  have U := small_dual_rounding_simplex (dualFirst a b).1 (dualFirst a b).2
    (dualSecond a b).1 (dualSecond a b).2 (dotQ a w) (dotQ b w) D1 D2 (J S.u H1) (J S.v H2)
  dsimp only at U
  have R1 : 1/4+w.1=1/4+dotQ a w*(dualFirst a b).1+dotQ b w*(dualSecond a b).1 := by rw [W1]; ring
  have R2 : 1/4+w.2=1/4+dotQ a w*(dualFirst a b).2+dotQ b w*(dualSecond a b).2 := by rw [W2]; ring
  rw [← R1,← R2] at U
  have T1 : 1/4+w.1=(coordinates T z).1 := by unfold w subQ; ring
  have T2 : 1/4+w.2=(coordinates T z).2 := by unfold w subQ; ring
  rw [T1,T2] at U
  change Feas rows z
  rw [← coordinates_roundtrip T z D]
  exact triangle_contains rows T _ _ P Q R U.1 U.2.1 U.2.2

#print axioms metric_reduced
#print axioms large_basis_point
end BurningVerified.Symbolic.Refute.Planar
