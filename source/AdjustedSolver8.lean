import AdjustedSolver3
import SpatialWindow8
import NearestPlane3
import PreferNative3
set_option maxHeartbeats 4000000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport ReducedScan _root_.BurningVerified.Symbolic.Refute.Lattice

def adjustedFrom8 (base : List Row) (U : Basis3) : Option Planar.Answer :=
  let T := bestTet (vertices (base.map rowData))
  let m := (measuredGram T U).metric
  if scopeCheck 3 base && decide (0<T.score) && basisCheck U && metricCheck3 m then
    if 175≤4*m.g₁ then
      some (.inl (tripleList (roundedAdjusted3 T U)))
    else solveSpatial8 (primitiveNormal (vector3 U.u)) 23 base
  else none

theorem adjustedFrom8_checked (base : List Row) (U : Basis3) (r : Planar.Answer)
    (H : adjustedFrom8 base U=some r) :
    SliceOkay ⟨3,base⟩ 416 831 r := by
  unfold adjustedFrom8 at H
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
    · exact solveSpatial8_checked _ 23 base r H
  · contradiction

/-- This branch needs a checked reduced basis, not either external
    sharp flatness theorem. Greater energy gives an actual integer model;
    smaller energy gives a short exact slicing direction. -/
theorem adjustedFrom8_total (base : List Row) (U : Basis3)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩)
    (V : U.Unimodular) (P : 0<(bestTet (vertices (base.map rowData))).score)
    (R : (measuredGram (bestTet (vertices (base.map rowData))) U).metric.Reduced) :
    ∃ r,adjustedFrom8 base U=some r ∧ SliceOkay ⟨3,base⟩ 416 831 r := by
  let T := bestTet (vertices (base.map rowData))
  let m := (measuredGram T U).metric
  have Test : (scopeCheck 3 base && decide (0<T.score) && basisCheck U && metricCheck3 m) = true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq,basisCheck_spec,metricCheck3_spec]
    exact ⟨⟨⟨(scoped_exact _ _).mpr W,P⟩,V⟩,R⟩
  by_cases G : 175≤4*m.g₁
  · let r : Planar.Answer := .inl (tripleList (roundedAdjusted3 T U))
    have E : adjustedFrom8 base U=some r := by unfold adjustedFrom8; dsimp only; rw [if_pos Test,if_pos G]
    exact ⟨r,E,adjustedFrom8_checked base U r E⟩
  · let a := primitiveNormal (vector3 U.u)
    obtain ⟨A,l,u,L,U',J,K⟩ := primitiveFirst_short23 base U W B V P (lt_of_not_ge G)
    have F : (normalBand base a).finiteLevels=some (ceilR l,u.floor) :=
      ((normalBand base a).finiteLevels_spec _ _).mpr ⟨l,u,L,U',rfl,rfl⟩
    obtain ⟨r,Q,_⟩ := solveSpatial8_total a 23 base W A B (.inr ⟨_,_,F,levels_lt_width l u J 23 K⟩)
    have E : adjustedFrom8 base U=some r := by
      unfold adjustedFrom8
      dsimp only
      rw [if_pos Test,if_neg G]
      exact Q
    exact ⟨r,E,adjustedFrom8_checked base U r E⟩

def adjustedAuto8 (fuel : ℕ) (base : List Row) : Option Planar.Answer :=
  if scopeCheck 3 base then
    match completeProducer ⟨3,base⟩ with
    | some p => some (.inr p)
    | none => do
      let U ← lllPropose (bestTet (vertices (base.map rowData))) fuel false identity3
      adjustedFrom8 base U
  else none

theorem adjustedAuto8_checked (fuel : ℕ) (base : List Row) (r : Planar.Answer)
    (H : adjustedAuto8 fuel base=some r) :
    SliceOkay ⟨3,base⟩ 416 831 r := by
  unfold adjustedAuto8 at H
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
      exact adjustedFrom8_checked base U r D
  · contradiction

def adjustedAll38 (fuel : ℕ) (base : List Row) : Option Planar.Answer :=
  if (bestTet (vertices (base.map rowData))).score=0 then affineSolve base
  else adjustedAuto8 fuel base

theorem adjustedAll38_checked (fuel : ℕ) (base : List Row) (r : Planar.Answer)
    (H : adjustedAll38 fuel base=some r) :
    SliceOkay ⟨3,base⟩ 416 831 r := by
  unfold adjustedAll38 at H
  split at H
  · cases r with
    | inl xs => exact affineSolve_checked base (.inl xs) H
    | inr p =>
      obtain ⟨A,B,L,N⟩ := affineSolve_checked base (.inr p) H
      exact ⟨A,B,by omega,by omega⟩
  · exact adjustedAuto8_checked fuel base r H

theorem adjustedAll38_total (fuel : ℕ) (base : List Row)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩)
    (H : 0<(bestTet (vertices (base.map rowData))).score → ReductionReady fuel base) :
    ∃ r,adjustedAll38 fuel base=some r ∧ SliceOkay ⟨3,base⟩ 416 831 r := by
  let T := bestTet (vertices (base.map rowData))
  by_cases D : T.score=0
  · obtain ⟨r,R,Q⟩ := affineSolve_total base W B D
    have E : adjustedAll38 fuel base=some r := by
      simp [adjustedAll38,show (bestTet (vertices (base.map rowData))).score=0 from D,R]
    exact ⟨r,E,adjustedAll38_checked fuel base r E⟩
  · have P : 0<T.score := lt_of_le_of_ne (abs_nonneg T.det) (fun Q=>D Q.symm)
    obtain ⟨U,Q,V,R⟩ := H P
    obtain ⟨r,E,_⟩ := adjustedFrom8_total base U W B V P R
    have D' : ¬(bestTet (vertices (base.map rowData))).score=0 := D
    have F : ∃ r,adjustedAll38 fuel base=some r := by
      cases Z : completeProducer ⟨3,base⟩ with
      | some p => exact ⟨.inr p,by simp [adjustedAll38,D',adjustedAuto8,(scoped_exact _ _).mpr W,Z]⟩
      | none => exact ⟨r,by simp [adjustedAll38,D',adjustedAuto8,(scoped_exact _ _).mpr W,Z,Q,E]⟩
    obtain ⟨r,F⟩ := F
    exact ⟨r,F,adjustedAll38_checked fuel base r F⟩

def adjustedNative8 (base : List Row) : Option Planar.Answer :=
  adjustedAll38 (recommendedFuel base) base

theorem adjustedNative8_total (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) :
    ∃ r,adjustedNative8 base=some r ∧ SliceOkay ⟨3,base⟩ 416 831 r :=
  adjustedAll38_total (recommendedFuel base) base W B (recommendedFuel_suffices base)

theorem adjustedNative8_checked (base : List Row) (r : Planar.Answer)
    (H : adjustedNative8 base=some r) : SliceOkay ⟨3,base⟩ 416 831 r :=
  adjustedAll38_checked _ _ _ H

theorem adjustedNative8_refutes (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (H : ¬∃ xs, Symbolic.check ⟨3,base⟩ xs=true) :
    ∃ p,adjustedNative8 base=some (.inr p) ∧ SliceOkay ⟨3,base⟩ 416 831 (.inr p) := by
  obtain ⟨r,R,Q⟩ := adjustedNative8_total base W B
  cases r with
  | inl xs => exact (H ⟨xs,Q⟩).elim
  | inr p => exact ⟨p,R,Q⟩

#print axioms adjustedNative8_total
#print axioms adjustedNative8_refutes
end BurningVerified.Symbolic.Refute.Spatial
