import PlanarDegenerate
set_option maxHeartbeats 3000000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport

theorem gauss_transpose_min (T : Tri) (D : triDet T≠0) (z : Z2) (Z : z≠(0,0)) :
    sqQ (transposeQ T (metricFrame T).u)≤sqQ (transposeQ T z) := by
  have G := gauss_shortest_original (metricCol₁ T) (metricCol₂ T) z (metric_det_ne T D) Z
  have K : (sqZ (metricFrame T).p:ℚ)≤(sqZ (zcomb (metricCol₁ T) (metricCol₂ T) z):ℚ) := by
    exact_mod_cast G
  rw [(metric_gram T D).1,scaled_norm_metric] at K
  have P : 0<(metricScale T:ℚ) := by exact_mod_cast denom4_pos (transposeCol₁ T) (transposeCol₂ T)
  exact (mul_le_mul_iff_of_pos_left (pow_pos P _)).mp K

/-- Compare actual widths: l,u are attained primary bounds, while L,U
    may be any valid bounds for the comparison direction. -/
theorem planar_width_factor_four (rows : List QRow) (B : QBound rows)
    (H : 0<(maxTriangle (vertices rows)).resolving) (alt : Z2) (NZ : alt≠(0,0))
    (x y : Q2) (X : Feas rows x) (Y : Feas rows y)
    (L U : ℚ) (K : ∀ p,Feas rows p→L≤linZQ alt p ∧ linZQ alt p≤U) :
    let T := maxTriangle (vertices rows)
    let c := (metricFrame T).u
    linZQ c y-linZQ c x≤4*(U-L) := by
  let T := maxTriangle (vertices rows)
  let c := (metricFrame T).u
  let s := transposeQ T c
  let t := transposeQ T alt
  let l := linZQ c x
  let u := linZQ c y
  obtain ⟨V0,V1,V2,E⟩ := maxTriangle_valid (vertices rows) H
  have D : triDet T≠0 := by
    have T0 : 0<T.resolving := H
    change T.resolving=|triDet T| at E
    rw [E] at T0
    exact abs_pos.mp T0
  have Q0 := K T.first (vertex_admissible _ _ V0)
  have Q1 := K T.second (vertex_admissible _ _ V1)
  have Qthird := K T.third (vertex_admissible _ _ V2)
  have W0 : 0≤U-L := by linarith only [Q0.1,Q0.2]
  by_cases A : u-l≤0
  · exact A.trans (mul_nonneg (by norm_num) W0)
  have A' : l≤u := by linarith
  have J (p : Q2) (P : Feas rows p) :
      |linZQ c p-linZQ c T.first|≤|s.1|+|s.2| := by
    have V := triangle_enclosure rows B p P H
    have G := lin_squarebox s _ V.1 V.2
    rw [metric_width_form T c p D]
    change |linZQ c T.first+dotQ s (coordinates T p)-linZQ c T.first|≤_
    rwa [add_sub_cancel_left]
  have E0 := (abs_le.mp (J x X)).1
  have E1 := (abs_le.mp (J y Y)).2
  have W : (u-l)^2≤8*sqQ s := by
    have C := boxWidth_sq s.1 s.2 (l-linZQ c T.first) (u-linZQ c T.first) E0 E1 (by linarith)
    simpa [sqQ,show u-linZQ c T.first-(l-linZQ c T.first)=u-l by ring] using C
  have T1 : t.1=linZQ alt T.second-linZQ alt T.first := by
    unfold t transposeQ triVector1 linZQ subQ
    ring
  have T2 : t.2=linZQ alt T.third-linZQ alt T.first := by
    unfold t transposeQ triVector2 linZQ subQ
    ring
  have Bound : sqQ t≤2*(U-L)^2 :=
    simplexWidth_sq t.1 t.2 (L-linZQ alt T.first) (U-linZQ alt T.first)
      (by linarith only [Q0.1]) (by linarith only [Q0.2])
      (by rw [T1]; linarith only [Q1.1]) (by rw [T1]; linarith only [Q1.2])
      (by rw [T2]; linarith only [Qthird.1]) (by rw [T2]; linarith only [Qthird.2])
    |> fun M => by simpa [sqQ,show U-linZQ alt T.first-(L-linZQ alt T.first)=U-L by ring] using M
  exact reducedWidth_bound (sqQ s) (sqQ t) (u-l) (U-L)
    (sub_nonneg.mpr A') W0 W (gauss_transpose_min T D alt NZ) Bound

/-- Total result on every well-scoped bounded two-column system, with
    independent integer-model checking or a pure split/Farkas proof. -/
theorem solve_planar_end_to_end (A : Numbered) (D : A.width=2)
    (W : wellScoped A.width A.rows) (B : BoundedRelaxation A) :
    ∃ r,solvePlanar A=some r ∧ match r with
    | .inl xs => check A xs=true
    | .inr p => checkNumbered A p=true ∧ purePlanarTree p=true ∧
        (proofShape p).leaves≤30 ∧ (proofShape p).nodes≤59 ∧ ¬∃ xs,check A xs=true := by
  rcases A with ⟨w,base⟩
  change w=2 at D
  subst w
  obtain ⟨r,R⟩ := solve_planar_total base W B
  refine ⟨r,R,?_⟩
  cases r with
  | inl xs => exact solvePlanar_checked _ _ R
  | inr p =>
    obtain ⟨P,L,N⟩ := solvePlanar_budget _ _ R
    exact ⟨solvePlanar_checked _ _ R,P,L,N,solvePlanar_refutes _ _ R⟩

#print axioms planar_width_factor_four
#print axioms solve_planar_end_to_end
end BurningVerified.Symbolic.Refute.Planar
