import PlanarVertexWidth
set_option maxHeartbeats 3200000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport ReducedScan

def bestTriangle (base : List Row) := maxTriangle (verticesOf base)

def scanDir (T : Tri) (z : Z2) : Z2 :=
  zcomb (metricFrame T).u (metricFrame T).v z

def scanScore (ps : List Q2) (T : Tri) (z : Z2) : ℚ :=
  (metricScale T:ℚ)*planarWidth ps (scanDir T z)

def scanBest (ps : List Q2) (T : Tri) : Z2 := scanDir T (pickGauss (scanScore ps T))

theorem tri_det_nz (ps : List Q2) (H : 0<(maxTriangle ps).resolving) :
    triDet (maxTriangle ps)≠0 := by
  have E := (maxTriangle_valid ps H).2.2.2
  change (maxTriangle ps).resolving=|triDet (maxTriangle ps)| at E
  exact abs_pos.mp (E ▸ H)

theorem frameValid (T : Tri) (D : triDet T≠0) :
    (metricFrame T).Valid (metricCol₁ T) (metricCol₂ T) ∧ (metricFrame T).Reduced :=
  gauss_reduced _ _ (metric_det_ne T D)

theorem metric_energy_scanDir (T : Tri) (D : triDet T≠0) (z : Z2) :
    (frameMetric (metricFrame T)).energy z.1 z.2 =
      (metricScale T:ℚ)^2*sqQ (transposeQ T (scanDir T z)) := by
  let s := metricFrame T
  obtain ⟨⟨U,V,_⟩,R⟩ := frameValid T D
  rw [frameMetric_energy _ R z]
  change (sqZ (zcomb s.p s.q z):ℚ)=_
  rw [U,V,comb_twice]
  exact scaled_norm_metric T (scanDir T z)

theorem tri_inner_bound (ps : List Q2) (H : 0<(maxTriangle ps).resolving) (a : Z2) :
    sqQ (transposeQ (maxTriangle ps) a)≤2*(planarWidth ps a)^2 := by
  let T := maxTriangle ps
  obtain ⟨P,Q,R,_⟩ := maxTriangle_valid ps H
  have E1 : (transposeQ T a).1=linZQ a T.second-linZQ a T.first := by
    unfold transposeQ triVector1 subQ linZQ
    ring
  have E2 : (transposeQ T a).2=linZQ a T.third-linZQ a T.first := by
    unfold transposeQ triVector2 subQ linZQ
    ring
  unfold sqQ
  change (transposeQ T a).1^2+(transposeQ T a).2^2≤_
  rw [E1,E2]
  exact simplexSq2 _ _ _ (width_bounded_values ps a _ _ Q P) (width_bounded_values ps a _ _ R P)

theorem tri_outer_bound (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) (H : 0<(bestTriangle base).resolving) (a : Z2) :
    (planarWidth (verticesOf base) a)^2≤8*sqQ (transposeQ (bestTriangle base) a) := by
  let ps := verticesOf base
  let T := bestTriangle base
  let t := transposeQ T a
  have N : triDet T≠0 := tri_det_nz ps H
  have NZ : ps≠[] := fun E=>by
    have X := (maxTriangle_valid ps H).1
    simp [E] at X
  obtain ⟨p,P,q,Q,S⟩ := width_attained ps NZ a
  have aux (x : Q2) (X : x∈ps) : |linZQ a x-linZQ a T.first|≤|t.1|+|t.2| := by
    have Encl := triangle_enclosure _ (bounded_points base W B) x (vertex_admissible _ _ X) H
    have K := lin_squarebox t _ Encl.1 Encl.2
    rw [metric_width_form T a x N,add_sub_cancel_left]
    exact K
  have L := aux p P
  have U := aux q Q
  have D : planarWidth ps a≤2*(|t.1|+|t.2|) := by
    linarith only [S,(abs_le.mp L).1,(abs_le.mp U).2]
  exact boxSq2 t.1 t.2 _ (width_nonneg ps a) D

theorem scanDir_to_orig (T : Tri) (D : triDet T≠0) (a : Z2) :
    ∃ z,scanDir T z=a ∧ (a≠(0,0) → z≠(0,0)) := by
  let s := metricFrame T
  have N := (frameValid T D).1.2.2
  change |detZ s.u s.v|=1 at N
  let z := basisCoords s.u s.v a
  have X := basis_roundtrip s.u s.v a N
  change zcomb s.u s.v z=a at X
  exact ⟨z,X,fun A Q=>A (by rw [← X,Q]; simp [zcomb])⟩

theorem scanDir_nz (T : Tri) (D : triDet T≠0) (z : Z2) (Z : z≠(0,0)) :
    scanDir T z≠(0,0) := by
  let s := metricFrame T
  have N := (frameValid T D).1.2.2
  change |detZ s.u s.v|=1 at N
  have J : detZ s.u s.v≠0 := by intro P; simp [P] at N
  intro E
  have P : detZ (scanDir T z) s.v=detZ s.u s.v*z.1 := by
    unfold scanDir zcomb detZ
    ring
  have Q : detZ s.u (scanDir T z)=detZ s.u s.v*z.2 := by
    unfold scanDir zcomb detZ
    ring
  rw [E] at P Q
  simp only [detZ,zero_mul,mul_zero,sub_self] at P Q
  exact Z (Prod.ext ((mul_eq_zero.mp P.symm).resolve_left J) ((mul_eq_zero.mp Q.symm).resolve_left J))

theorem scanBest_exact (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) (H : 0<(bestTriangle base).resolving) :
    let c := scanBest (verticesOf base) (bestTriangle base)
    c≠(0,0) ∧ ∀ a : Z2,a≠(0,0) →
      planarWidth (verticesOf base) c≤planarWidth (verticesOf base) a := by
  let ps := verticesOf base
  let T := bestTriangle base
  let s := metricFrame T
  let w := scanScore ps T
  let m := frameMetric s
  let D : ℚ := metricScale T
  have Tnz : triDet T≠0 := tri_det_nz ps H
  have DP : 0<D := by
    dsimp only [D,metricScale]
    exact_mod_cast denom4_pos (transposeCol₁ T) (transposeCol₂ T)
  have R : m.GaussReduced := frameMetric_reduced s (frameValid T Tnz).2
  have In (z : Z2) : m.energy z.1 z.2≤2*(w z)^2 := by
    change (frameMetric (metricFrame T)).energy z.1 z.2≤_
    rw [metric_energy_scanDir T Tnz]
    have E := mul_le_mul_of_nonneg_left (tri_inner_bound ps H (scanDir T z)) (sq_nonneg D)
    change D^2 * _ ≤ _ 
    unfold w scanScore
    change _≤2*(D*planarWidth ps (scanDir T z))^2
    rw [mul_pow]
    change D^2 * sqQ (transposeQ T (scanDir T z))≤D^2*(2*(planarWidth ps (scanDir T z))^2) at E
    linarith only [E]
  have Out : (w (1,0))^2≤8*m.g₁ := by
    have E : scanDir T (1,0)=s.u := by simp [scanDir,zcomb,s]
    have G : (sqZ s.p:ℚ)=D^2*sqQ (transposeQ T s.u) := (metric_gram T Tnz).1
    have Q := mul_le_mul_of_nonneg_left (tri_outer_bound base W B H s.u) (sq_nonneg D)
    change (D*planarWidth ps (scanDir T (1,0)))^2≤8*(sqZ s.p:ℚ)
    rw [E,G,mul_pow]
    simpa only [mul_left_comm] using Q
  have NN (z : Z2) : 0≤w z := mul_nonneg DP.le (width_nonneg ps (scanDir T z))
  obtain ⟨Z,C⟩ := pickGauss_exact m R w NN In Out
  refine ⟨scanDir_nz T Tnz _ Z,?_⟩
  intro a A
  obtain ⟨z,J,K⟩ := scanDir_to_orig T Tnz a
  have L := C z (K A)
  change D*planarWidth ps (scanDir T (pickGauss w))≤D*planarWidth ps (scanDir T z) at L
  rw [J] at L
  exact (mul_le_mul_iff_of_pos_left DP).mp L

#print axioms scanBest_exact
end BurningVerified.Symbolic.Refute.Planar
