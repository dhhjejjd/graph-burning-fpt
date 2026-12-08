import PlanarCover
set_option maxHeartbeats 2700000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

theorem lin_vectorAt (a : Z2) (v : ℕ→ℚ) :
    lin v (denseTerms (vectorAt a))=linZQ a (v 0,v 1) := by
  have H : denseTerms (vectorAt a)=[(0,a.1),(1,a.2)] := rfl
  simp [H,lin,linZQ]

theorem fea_val (rows : List Row) (v : ℕ→ℚ) (W : wellScoped 2 rows) (V : System v rows) :
    Feas (rows.map rowData) (v 0,v 1) := by
  apply (input_point rows W _).mpr
  intro r R
  have H := V r R
  unfold Holds at H ⊢
  rw [lin_two _ (W r R)] at H ⊢
  simpa [pointVal] using H

theorem lin_squarebox (c z : Q2) (P : |z.1|≤1) (Q : |z.2|≤1) :
    |dotQ c z|≤|c.1|+|c.2| := by
  unfold dotQ
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_left P (abs_nonneg c.1))
    (by simpa using mul_le_mul_of_nonneg_left Q (abs_nonneg c.2))

theorem gauss_window_at_most_14 (rows : List Row)
    (W : wellScoped 2 rows) (F : RationalFeasible rows) (B : BoundedRelaxation ⟨2,rows⟩)
    (H : 0<(maxTriangle (vertices (rows.map rowData))).resolving)
    (S : 3*sqZ (metricFrame (maxTriangle (vertices (rows.map rowData)))).p<
      64*((metricScale (maxTriangle (vertices (rows.map rowData))):ℤ)^2)) :
    let T := maxTriangle (vertices (rows.map rowData))
    let c := vectorAt (metricFrame T).u
    ∃ lo hi,(normalBand rows c).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤14 := by
  let T := maxTriangle (vertices (rows.map rowData))
  let u := (metricFrame T).u
  let c := vectorAt u
  let z := transposeQ T u
  let Y := normalBand rows c
  have N : triDet T≠0 := by
    have E := (maxTriangle_valid (vertices (rows.map rowData)) H).2.2.2
    change T.resolving=|triDet T| at E
    have P : 0<T.resolving := H
    rw [E] at P
    exact abs_pos.mp P
  let t : ℚ := (metricScale T:ℚ)^2
  have T0 : 0<t := pow_pos (by exact_mod_cast denom4_pos (transposeCol₁ T) (transposeCol₂ T)) _
  have H0 : 3*(sqZ (metricFrame T).p:ℚ)<64*t := by
    have C : ((3*sqZ (metricFrame T).p:ℤ):ℚ)<((64*((metricScale T:ℤ)^2):ℤ):ℚ) := by exact_mod_cast S
    simpa only [t,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using C
  have H1 := (metric_gram T N).1
  change (sqZ (metricFrame T).p:ℚ)=t*sqQ z at H1
  rw [H1] at H0
  have H2 : 3*sqQ z<64 := (mul_lt_mul_iff_of_pos_left T0).mp
    (show t*(3*sqQ z)<t*64 by linarith)
  obtain ⟨l,h,L,U,A⟩ := normalBand_bounds c rows W F B
  have E : Y.empty=false := normalBand_nonempty c rows W F
  have enclose (p : ℕ→ℚ) (P : System p rows) :
      |lin p (denseTerms c)-linZQ u T.first|≤|z.1|+|z.2| := by
    have R := triangle_enclosure (rows.map rowData) (bounded_points rows W B) (p 0,p 1)
      (fea_val rows p W P) H
    have K := lin_squarebox z _ R.1 R.2
    rw [lin_vectorAt,metric_width_form T u (p 0,p 1) N]
    change |linZQ u T.first+dotQ z (coordinates T (p 0,p 1))-linZQ u T.first|≤_
    rwa [add_sub_cancel_left]
  have reach (q : ℚ) (V : l≤q) (Z : q≤h) :
      ∃ p,System p rows ∧ lin p (denseTerms c)=q := by
    apply (directionBand_exact ⟨2,rows⟩ (denseTerms c) W (dense_scope c) q).mp
    change Y.Contains q
    change Y.lower=some l at L
    change Y.upper=some h at U
    simp [RationalBand.Contains,Y.consistent E,L,U,V,Z]
  obtain ⟨p,P,Pl⟩ := reach l le_rfl A
  obtain ⟨q,Q,Qh⟩ := reach h A le_rfl
  have K := enclose p P
  have M := enclose q Q
  rw [Pl] at K
  rw [Qh] at M
  have W' : (h-l)^2≤8*sqQ z := by
    have X := boxWidth_sq z.1 z.2 (l-linZQ u T.first) (h-linZQ u T.first)
      (abs_le.mp K).1 (abs_le.mp M).2 (by linarith)
    simpa [sqQ,show h-linZQ u T.first-(l-linZQ u T.first)=h-l by ring] using X
  have small := smallGram_width_lt (sqQ z) (h-l) H2 W'
  have Z : (h-l).floor<14 := by
    have D := (floorR_sandwich (h-l)).1.trans_lt small
    exact_mod_cast D
  refine ⟨ceilR l,h.floor,(Y.finiteLevels_spec _ _).mpr ⟨l,h,L,U,rfl,rfl⟩,?_⟩
  have J := count_le_width l h A
  omega

#print axioms gauss_window_at_most_14
end BurningVerified.Symbolic.Refute.Planar
