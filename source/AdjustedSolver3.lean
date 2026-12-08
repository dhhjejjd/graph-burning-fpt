import NearestPlane3
import PreferNative3
set_option maxHeartbeats 4000000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport ReducedScan _root_.BurningVerified.Symbolic.Refute.Lattice

def adjustedFrom (base : List Row) (U : Basis3) : Option Planar.Answer :=
  let T := bestTet (vertices (base.map rowData))
  let m := (measuredGram T U).metric
  if scopeCheck 3 base && decide (0<T.score) && basisCheck U && metricCheck3 m then
    if 175≤4*m.g₁ then
      some (.inl (tripleList (roundedAdjusted3 T U)))
    else solveSpatial (primitiveNormal (vector3 U.u)) 23 base
  else none

theorem adjustedFrom_checked (base : List Row) (U : Basis3) (r : Planar.Answer)
    (H : adjustedFrom base U=some r) :
    SliceOkay ⟨3,base⟩ 692 1383 r := by
  unfold adjustedFrom at H
  dsimp only at H
  split at H
  · rename_i G
    simp only [Bool.and_eq_true,decide_eq_true_eq,basisCheck_spec,metricCheck3_spec] at G
    obtain ⟨⟨⟨S,P⟩,V⟩,R⟩ := G
    split at H
    · rename_i K
      have J := Option.some.inj H
      rw [← J]
      exact tetra_adjusted_model base ((scoped_exact _ _).mp S) U V _ rfl P R K
    · exact solveSpatial_checked _ 23 base r H
  · contradiction

theorem primitiveFirst_short23 (base : List Row) (U : Basis3)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩)
    (V : U.Unimodular) (P : 0<(bestTet (vertices (base.map rowData))).score)
    (K : (4:ℚ)*(measuredGram (bestTet (vertices (base.map rowData))) U).metric.g₁<175) :
    divisor (primitiveNormal (vector3 U.u))=1 ∧ HasShort base (primitiveNormal (vector3 U.u)) 23 := by
  let rs := base.map rowData
  let ps := vertices rs
  let T := bestTet ps
  let a := vector3 U.u
  let c := primitiveNormal a
  let w := spatialWidth ps (castQ a)
  have A : U.u≠(0,0,0) := by
    have G := (basis3_nonzero_iff U V (1,0,0)).mpr (by decide)
    simpa [Basis3.linear,zsum3] using G
  have N : ∃ i,a i≠0 := (castQ_nz _).mp (by
    change castQ (vector3 U.u)≠_
    rw [cast_vector3]
    exact fun Q=>A (rat3_zero_reflect U.u Q))
  have J : w^2≤12*(measuredGram T U).metric.g₁ := by
    change (spatialWidth ps (castQ (vector3 U.u)))^2≤12*sqQ3 (transposeT T (rat3 U.u))
    rw [cast_vector3]
    exact tet_outer_bound rs (bounded_points base W B) _ P
  have Small : w<23 := by
    by_contra! F
    have Q := square_le_of_abs 23 w (by norm_num; exact F)
    change (4:ℚ)*(measuredGram T U).metric.g₁<175 at K
    linarith only [Q,J,K]
  have S : spatialWidth ps (castQ c)<23 := (normal_width_le ps a N).trans_lt Small
  have V' := bestTet_vertices ps P
  have F : RationalFeasible base := by
    let y := T.p₀
    have F1 : Feas rs y := vertex_admissible _ _ V'.1
    have F2 : Feas rs (pack (pointVal y)) := (pack_pointVal y).symm ▸ F1
    exact ⟨pointVal y,(pack_exact base W _).mp F2⟩
  exact ⟨primitiveNormal_primitive _ N,(width_hasShort_iff base W B F c 23).mp (by simpa using S)⟩

/-- This branch needs a checked reduced basis, not either external
    sharp flatness theorem. Greater energy gives an actual integer model;
    smaller energy gives a short exact slicing direction. -/
theorem adjustedFrom_total (base : List Row) (U : Basis3)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩)
    (V : U.Unimodular) (P : 0<(bestTet (vertices (base.map rowData))).score)
    (R : (measuredGram (bestTet (vertices (base.map rowData))) U).metric.Reduced) :
    ∃ r,adjustedFrom base U=some r ∧ SliceOkay ⟨3,base⟩ 692 1383 r := by
  let T := bestTet (vertices (base.map rowData))
  let m := (measuredGram T U).metric
  have Test : (scopeCheck 3 base && decide (0<T.score) && basisCheck U && metricCheck3 m) = true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq,basisCheck_spec,metricCheck3_spec]
    exact ⟨⟨⟨(scoped_exact _ _).mpr W,P⟩,V⟩,R⟩
  by_cases G : 175≤4*m.g₁
  · let r : Planar.Answer := .inl (tripleList (roundedAdjusted3 T U))
    have E : adjustedFrom base U=some r := by unfold adjustedFrom; dsimp only; rw [if_pos Test,if_pos G]
    exact ⟨r,E,adjustedFrom_checked base U r E⟩
  · let a := primitiveNormal (vector3 U.u)
    obtain ⟨A,l,u,L,U',J,K⟩ := primitiveFirst_short23 base U W B V P (lt_of_not_ge G)
    have F : (normalBand base a).finiteLevels=some (ceilR l,u.floor) :=
      ((normalBand base a).finiteLevels_spec _ _).mpr ⟨l,u,L,U',rfl,rfl⟩
    obtain ⟨r,Q,_⟩ := solveSpatial_total a 23 base W A B (.inr ⟨_,_,F,levels_lt_width l u J 23 K⟩)
    have E : adjustedFrom base U=some r := by
      unfold adjustedFrom
      dsimp only
      rw [if_pos Test,if_neg G]
      exact Q
    exact ⟨r,E,adjustedFrom_checked base U r E⟩

def adjustedAuto (fuel : ℕ) (base : List Row) : Option Planar.Answer :=
  if scopeCheck 3 base then
    match completeProducer ⟨3,base⟩ with
    | some p => some (.inr p)
    | none => do
      let U ← lllPropose (bestTet (vertices (base.map rowData))) fuel false identity3
      adjustedFrom base U
  else none

theorem adjustedAuto_checked (fuel : ℕ) (base : List Row) (r : Planar.Answer)
    (H : adjustedAuto fuel base=some r) :
    SliceOkay ⟨3,base⟩ 692 1383 r := by
  unfold adjustedAuto at H
  split at H
  · rename_i Sc
    have W := (scoped_exact _ _).mp Sc
    cases E : completeProducer ⟨3,base⟩ with
    | some p =>
      have J : Sum.inr p=r := by simpa [E] using H
      subst r
      have V := completeProducer_sound _ W p E
      obtain ⟨u,rfl⟩ := producer_is_close _ _ E
      exact ⟨V,rfl,by simp [proofShape,Shape.leaves],by simp [proofShape,Shape.nodes]⟩
    | none =>
      rw [E] at H
      obtain ⟨U,_,D⟩ := Option.bind_eq_some_iff.mp H
      exact adjustedFrom_checked base U r D
  · contradiction

def adjustedAll3 (fuel : ℕ) (base : List Row) : Option Planar.Answer :=
  if (bestTet (vertices (base.map rowData))).score=0 then affineSolve base
  else adjustedAuto fuel base

theorem adjustedAll3_checked (fuel : ℕ) (base : List Row) (r : Planar.Answer)
    (H : adjustedAll3 fuel base=some r) :
    SliceOkay ⟨3,base⟩ 692 1383 r := by
  unfold adjustedAll3 at H
  split at H
  · cases r with
    | inl xs => exact affineSolve_checked base (.inl xs) H
    | inr p =>
      obtain ⟨A,B,L,N⟩ := affineSolve_checked base (.inr p) H
      exact ⟨A,B,by omega,by omega⟩
  · exact adjustedAuto_checked fuel base r H

theorem adjustedAll3_total (fuel : ℕ) (base : List Row)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩)
    (H : 0<(bestTet (vertices (base.map rowData))).score → ReductionReady fuel base) :
    ∃ r,adjustedAll3 fuel base=some r ∧ SliceOkay ⟨3,base⟩ 692 1383 r := by
  let T := bestTet (vertices (base.map rowData))
  by_cases D : T.score=0
  · obtain ⟨r,R,Q⟩ := affineSolve_total base W B D
    have E : adjustedAll3 fuel base=some r := by
      simp [adjustedAll3,show (bestTet (vertices (base.map rowData))).score=0 from D,R]
    exact ⟨r,E,adjustedAll3_checked fuel base r E⟩
  · have P : 0<T.score := lt_of_le_of_ne (abs_nonneg T.det) (fun Q=>D Q.symm)
    obtain ⟨U,Q,V,R⟩ := H P
    obtain ⟨r,E,_⟩ := adjustedFrom_total base U W B V P R
    have D' : ¬(bestTet (vertices (base.map rowData))).score=0 := D
    have F : ∃ r,adjustedAll3 fuel base=some r := by
      cases Z : completeProducer ⟨3,base⟩ with
      | some p => exact ⟨.inr p,by simp [adjustedAll3,D',adjustedAuto,(scoped_exact _ _).mpr W,Z]⟩
      | none => exact ⟨r,by simp [adjustedAll3,D',adjustedAuto,(scoped_exact _ _).mpr W,Z,Q,E]⟩
    obtain ⟨r,F⟩ := F
    exact ⟨r,F,adjustedAll3_checked fuel base r F⟩

def adjustedNative (base : List Row) : Option Planar.Answer :=
  adjustedAll3 (recommendedFuel base) base

theorem adjustedNative_total (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) :
    ∃ r,adjustedNative base=some r ∧ SliceOkay ⟨3,base⟩ 692 1383 r :=
  adjustedAll3_total (recommendedFuel base) base W B (recommendedFuel_suffices base)

theorem adjustedNative_checked (base : List Row) (r : Planar.Answer)
    (H : adjustedNative base=some r) : SliceOkay ⟨3,base⟩ 692 1383 r :=
  adjustedAll3_checked _ _ _ H

theorem adjustedNative_refutes (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (H : ¬∃ xs, Symbolic.check ⟨3,base⟩ xs=true) :
    ∃ p,adjustedNative base=some (.inr p) ∧ SliceOkay ⟨3,base⟩ 692 1383 (.inr p) := by
  obtain ⟨r,R,Q⟩ := adjustedNative_total base W B
  cases r with
  | inl xs => exact (H ⟨xs,Q⟩).elim
  | inr p => exact ⟨p,R,Q⟩

#print axioms adjustedNative_total
#print axioms adjustedNative_refutes
end BurningVerified.Symbolic.Refute.Spatial
