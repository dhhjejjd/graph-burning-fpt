import PlanarSmallWidth
import PlanarModels
set_option maxHeartbeats 4000000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

theorem oneSliceModel_sound (base : List Row) (a : Fin 2→ℤ)
    (k : ℤ) (xs : List ℤ) (H : oneSliceModel a base k=some xs) :
    check ⟨2,base⟩ xs=true := by
  let C := childSystem a k (activeRows a k base)
  cases E : (scalarBand 0 C.rows).finiteLevels with
  | none => simp [oneSliceModel,show childSystem a k (activeRows a k base)=C from rfl,E] at H
  | some lu =>
    obtain ⟨lo,hi⟩ := lu
    have Q : (if !(scalarBand 0 C.rows).empty && decide (lo≤hi) && check C [lo] then
        if check ⟨2,base⟩ (recoverModel a k [lo]) then some (recoverModel a k [lo]) else none
      else none)=some xs := by
      simpa only [oneSliceModel,show childSystem a k (activeRows a k base)=C from rfl,E,
        Bind.bind,Option.bind,Prod.fst,Prod.snd] using H
    split at Q
    · split at Q
      · rename_i G
        cases Q
        exact G
      · contradiction
    · contradiction

theorem sliceModels_sound (base : List Row) (a : Fin 2→ℤ)
    (xs : List ℤ) (H : sliceModels a base=some xs) : check ⟨2,base⟩ xs=true := by
  cases E : (normalBand base a).finiteLevels with
  | none => simp [sliceModels,E] at H
  | some k =>
    obtain ⟨lo,hi⟩ := k
    have Q : (if windowCount lo hi≤14 then (List.range (windowCount lo hi)).findSome?
        (fun i : ℕ=>oneSliceModel a base (lo+(i:ℤ))) else none)=some xs := by
      simpa only [sliceModels,E,Bind.bind,Option.bind,Prod.fst,Prod.snd] using H
    split at Q
    · obtain ⟨_,i,_,_,K,_⟩ := List.findSome?_eq_some_iff.mp Q
      exact oneSliceModel_sound _ _ _ _ K
    · contradiction

theorem point_model_check (base : List Row) (W : wellScoped 2 base) (z : Z2)
    (H : Feas (base.map rowData) (quotVec z)) : check ⟨2,base⟩ [z.1,z.2]=true := by
  have V := (input_point base W _).mp H
  refine (check_iff _ _).mpr ⟨rfl,?_⟩
  intro r R
  have E := V r R
  unfold Holds at E
  have q (i : ℕ) (I : i<2) : (modelVal [z.1,z.2] i:ℚ)=pointVal (quotVec z) i := by
    have H : i=0 ∨ i=1 := by omega
    rcases H with rfl|rfl <;> rfl
  have C : lin (fun i=>(modelVal [z.1,z.2] i:ℚ)) r.terms=
      lin (pointVal (quotVec z)) r.terms := by
    rw [lin_two _ (W r R),lin_two _ (W r R),q 0 (by decide),q 1 (by decide)]
  rw [← C,Transport.lin_int] at E
  exact_mod_cast E

theorem root_empty_total (base : List Row) (W : wellScoped 2 base)
    (H : ¬RationalFeasible base) :
    ∃ r,solvePlanar ⟨2,base⟩=some r := by
  let A : Numbered := ⟨2,base⟩
  obtain ⟨p,P⟩ := (completeProducer_exact A W).mpr H
  have S := completeProducer_sound A W p P
  obtain ⟨u,rfl⟩ := producer_is_close _ _ P
  refine ⟨.inr (.close u),?_⟩
  simp [solvePlanar,proposeCandidate,show scopeCheck 2 base=true from (scoped_exact _ _).mpr W,
    show completeProducer ⟨2,base⟩=some (.close u) from P,tagChecked,show
      checkNumbered ⟨2,base⟩ (.close u)=true from S,budgetOkay,purePlanarTree,proofShape,Shape.leaves,Shape.nodes]

theorem axis_finite (base : List Row) (W : wellScoped 2 base) (F : RationalFeasible base)
    (B : BoundedRelaxation ⟨2,base⟩) (i : Fin 2) :
    ∃ l u,(normalBand base (axisAt i)).finiteLevels=some (l,u) :=
  bounded_finiteLevels ⟨2,base⟩ (denseTerms (axisAt i)) B W (dense_scope _)
    (normalBand_nonempty (axisAt i) base W F)

theorem solve_planar_of_choice (base : List Row) (W : wellScoped 2 base)
    (F : RationalFeasible base) (B : BoundedRelaxation ⟨2,base⟩)
    (c : Z2) (m : Option (List ℤ))
    (C : chooseFromPolygon (vertices (base.map rowData))=some (c,m))
    (H : (∃ xs,m=some xs ∧ check ⟨2,base⟩ xs=true) ∨
      (divisor (vectorAt c)=1 ∧ ∃ lo hi,(normalBand base (vectorAt c)).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤14)) :
    ∃ r,solvePlanar ⟨2,base⟩=some r := by
  let A : Numbered := ⟨2,base⟩
  let a := vectorAt c
  have Base : completeProducer A=none := by
    cases E : completeProducer A with
    | none => rfl
    | some p => exact (((completeProducer_exact A W).mp ⟨p,E⟩) F).elim
  obtain ⟨l0,h0,E0⟩ := axis_finite base W F B 0
  obtain ⟨l1,h1,E1⟩ := axis_finite base W F B 1
  have PR : proposeCandidate base=
      (match (m.filter (fun xs=>check A xs)).orElse (fun _=>sliceModels a base) with
      | some xs => some (.inl xs)
      | none => (planarWithDirection a base).map .inr) := by
    simp [proposeCandidate,show completeProducer ⟨2,base⟩=none from Base,E0,E1,C,a,A]
    rfl
  have accept (r : Answer) (R : proposeCandidate base=some r)
      (K : tagChecked A r=true) (L : budgetOkay r=true) : solvePlanar A=some r := by
    simp [solvePlanar,A,show scopeCheck 2 base=true from (scoped_exact _ _).mpr W,R,K,L]
  rcases H with ⟨xs,rfl,X⟩|⟨P,lo,hi,E,Cap⟩
  · have X' : check A xs=true := X
    exact ⟨.inl xs,accept _ (by rw [PR,Option.filter_some,if_pos X',Option.orElse_some]) X' rfl⟩
  · cases M : m.filter (fun xs=>check A xs) with
    | some xs =>
      have X : check A xs=true := (Option.filter_eq_some_iff.mp M).2
      exact ⟨.inl xs,accept _ (by simp [PR,M]) X rfl⟩
    | none =>
      cases J : sliceModels a base with
      | some xs =>
        exact ⟨.inl xs,accept _ (by simp [PR,M,J]) (sliceModels_sound base a xs J) rfl⟩
      | none =>
        have N : ¬∃ xs,check A xs=true := by
          rintro ⟨xs,X⟩
          obtain ⟨ys,Y⟩ := sliceModels_complete base W B a P lo hi E Cap xs X
          simp [J] at Y
        obtain ⟨p,H⟩ := planarWithDirection_complete a base W P B N (.inr ⟨lo,hi,E,Cap⟩)
        obtain ⟨K,L,U⟩ := planarWithDirection_certified a base p H
        have V := planarWithDirection_pure a base p H
        exact ⟨.inr p,accept _ (by simp [PR,M,J,H]) K (by simp [budgetOkay,V,L,U])⟩

theorem triangleProposal_eq (T : Tri) :
    triangleProposal T=((metricFrame T).u,if 64*((metricScale T:ℤ)^2)≤3*sqZ (metricFrame T).p
      then some [(bigModel T).1,(bigModel T).2] else none) := rfl

theorem choose_triangle (ps : List Q2) (H : 0<(maxTriangle ps).resolving) :
    chooseFromPolygon ps=some (triangleProposal (maxTriangle ps)) := by
  cases ps with
  | nil => simp [maxTriangle,triangles,emptyTri] at H
  | cons p tail =>
    cases tail with
    | nil => simp [maxTriangle,triangles,emptyTri,mkTri,chooseTri,detQ,subQ] at H
    | cons q tail => simp [chooseFromPolygon,H]

/-- All bounded, feasible rational systems with a positive-area vertex
    triangle produce either a checked model or a pure proof of size ≤59. -/
theorem solve_planar_full_dimension (base : List Row) (W : wellScoped 2 base)
    (F : RationalFeasible base) (B : BoundedRelaxation ⟨2,base⟩)
    (H : 0<(maxTriangle (vertices (base.map rowData))).resolving) :
    ∃ r,solvePlanar ⟨2,base⟩=some r := by
  let T := maxTriangle (vertices (base.map rowData))
  let c := (metricFrame T).u
  obtain ⟨A0,A1,A2,E⟩ := maxTriangle_valid (vertices (base.map rowData)) H
  have D : triDet T≠0 := by
    have E' : T.resolving=|triDet T| := E
    have F' : 0<T.resolving := H
    rw [E'] at F'
    exact abs_pos.mp F'
  have CH := choose_triangle (vertices (base.map rowData)) H
  rw [triangleProposal_eq] at CH
  by_cases J : 64*((metricScale T:ℤ)^2)≤3*sqZ (metricFrame T).p
  · rw [if_pos J] at CH
    have X := large_basis_point (base.map rowData) T
      (vertex_admissible _ _ A0) (vertex_admissible _ _ A1) (vertex_admissible _ _ A2) D J
    exact solve_planar_of_choice base W F B c _ CH
      (.inl ⟨_,rfl,point_model_check base W _ X⟩)
  · rw [if_neg J] at CH
    exact solve_planar_of_choice base W F B c _ CH
      (.inr ⟨gauss_normal_primitive _ _ (metric_det_ne T D),
        gauss_window_at_most_14 base W F B H (lt_of_not_ge J)⟩)

#print axioms solve_planar_full_dimension
end BurningVerified.Symbolic.Refute.Planar
