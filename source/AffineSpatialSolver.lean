import SpatialRank
set_option maxHeartbeats 2800000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def affineSolve (base : List Row) : Option Planar.Answer :=
  if scopeCheck 3 base then
    match completeProducer ⟨3,base⟩ with
    | some p => some (.inr p)
    | none => do
      let a ← affineDirection base
      solveSpatial a 1 base
  else none

theorem affineSolve_checked (base : List Row) (r : Planar.Answer)
    (H : affineSolve base=some r) : SliceOkay ⟨3,base⟩ 32 63 r := by
  unfold affineSolve at H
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
      obtain ⟨a,_,D⟩ := Option.bind_eq_some_iff.mp H
      exact solveSpatial_checked a 1 base r D
  · contradiction

theorem affineSolve_total (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (Z : (bestTet (vertices (base.map rowData))).score=0) :
    ∃ r,affineSolve base=some r ∧ SliceOkay ⟨3,base⟩ 32 63 r := by
  cases E : completeProducer ⟨3,base⟩ with
  | some p =>
    have X : affineSolve base=some (.inr p) := by simp [affineSolve,(scoped_exact _ _).mpr W,E]
    exact ⟨_,X,affineSolve_checked base _ X⟩
  | none =>
    have F : RationalFeasible base := by
      by_contra N
      obtain ⟨p,P⟩ := (completeProducer_exact ⟨3,base⟩ W).mpr N
      simp [E] at P
    obtain ⟨a,A⟩ := affineDirection_total base Z
    obtain ⟨Pr,C⟩ := affineDirection_sound base a A
    obtain ⟨l,u,L,U,J,X⟩ := spatialWidth_band base W B F a
    have Y : u=l := sub_eq_zero.mp (X.symm.trans C)
    subst u
    have D : (normalBand base a).finiteLevels=some (ceilR l,l.floor) :=
      ((normalBand base a).finiteLevels_spec _ _).mpr ⟨l,l,L,U,rfl,rfl⟩
    obtain ⟨r,R,Q⟩ := solveSpatial_total a 1 base W Pr B (.inr ⟨_,_,D,constant_window_le_one l⟩)
    exact ⟨r,by simp [affineSolve,(scoped_exact _ _).mpr W,E,A,R],Q⟩

/-- No geometric sharp flatness premise appears here. Only a successful native
    reduction remains to be proved in the full-rank case. -/
def elementaryAll3 (fuel : ℕ) (base : List Row) : Option Planar.Answer :=
  if (bestTet (vertices (base.map rowData))).score=0 then affineSolve base
  else elementaryAuto fuel base

theorem elementaryAll3_checked (fuel : ℕ) (base : List Row) (r : Planar.Answer)
    (H : elementaryAll3 fuel base=some r) :
    SliceOkay ⟨3,base⟩ 1322 2643 r := by
  unfold elementaryAll3 at H
  split at H
  · cases r with
    | inl xs => exact affineSolve_checked base (.inl xs) H
    | inr p =>
      obtain ⟨A,B,L,N⟩ := affineSolve_checked base (.inr p) H
      exact ⟨A,B,by omega,by omega⟩
  · exact elementaryAuto_checked fuel base r H

def ReductionReady (fuel : ℕ) (base : List Row) : Prop :=
  let T := bestTet (vertices (base.map rowData))
  ∃ U,lllPropose T fuel false identity3=some U ∧ U.Unimodular ∧ (measuredGram T U).metric.Reduced

theorem elementaryAll3_total (fuel : ℕ) (base : List Row)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩)
    (H : 0<(bestTet (vertices (base.map rowData))).score → ReductionReady fuel base) :
    ∃ r,elementaryAll3 fuel base=some r ∧ SliceOkay ⟨3,base⟩ 1322 2643 r := by
  let T := bestTet (vertices (base.map rowData))
  by_cases D : T.score=0
  · obtain ⟨r,R,Q⟩ := affineSolve_total base W B D
    have E : elementaryAll3 fuel base=some r := by
      simp [elementaryAll3,show (bestTet (vertices (base.map rowData))).score=0 from D,R]
    exact ⟨r,E,elementaryAll3_checked fuel base r E⟩
  · have P : 0<T.score := lt_of_le_of_ne (abs_nonneg T.det) (fun Q=>D Q.symm)
    obtain ⟨U,Q,V,R⟩ := H P
    obtain ⟨r,E,_⟩ := elementaryFrom_total base U W B V P R
    have D' : ¬(bestTet (vertices (base.map rowData))).score=0 := D
    have F : ∃ r,elementaryAll3 fuel base=some r := by
      cases Z : completeProducer ⟨3,base⟩ with
      | some p => exact ⟨.inr p,by simp [elementaryAll3,D',elementaryAuto,(scoped_exact _ _).mpr W,Z]⟩
      | none => exact ⟨r,by simp [elementaryAll3,D',elementaryAuto,(scoped_exact _ _).mpr W,Z,Q,E]⟩
    obtain ⟨r,F⟩ := F
    exact ⟨r,F,elementaryAll3_checked fuel base r F⟩

#print axioms elementaryAll3_total
#print axioms affineSolve_total
#print axioms elementaryAll3_checked
end BurningVerified.Symbolic.Refute.Spatial
