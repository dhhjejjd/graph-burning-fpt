import SpatialWindow
import PlanarFallback
set_option maxHeartbeats 2500000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

def solveSpatialAuto (cap : ℕ) (base : List Row) : Option Planar.Answer :=
  if scopeCheck 3 base then
    match completeProducer ⟨3,base⟩ with
    | some p => some (.inr p)
    | none => solveSpatial (adaptive 2 base) cap base
  else none

theorem solveSpatialAuto_checked (cap : ℕ) (base : List Row) (r : Planar.Answer)
    (H : solveSpatialAuto cap base=some r) :
    SliceOkay ⟨3,base⟩ (30*cap+2) (60*cap+3) r := by
  unfold solveSpatialAuto at H
  split at H
  · rename_i S
    cases E : completeProducer ⟨3,base⟩ with
    | none => exact solveSpatial_checked (adaptive 2 base) cap base r (by simpa [E] using H)
    | some p =>
      have J : Sum.inr p=r := by simpa [E] using H
      subst r
      have V := completeProducer_sound ⟨3,base⟩ ((scoped_exact _ _).mp S) p E
      obtain ⟨u,rfl⟩ := producer_is_close _ _ E
      refine ⟨V,rfl,?_,?_⟩ <;> simp only [proofShape,Shape.nodes,Shape.leaves] <;> omega
  · contradiction

theorem solveSpatialAuto_total (cap : ℕ) (base : List Row)
    (W : wellScoped 3 base) (G : BoundedRelaxation ⟨3,base⟩)
    (H : ¬RationalFeasible base ∨
      ∃ c∈firstAxis 2 base::candidates 2 base,∃ lo hi,
        (normalBand base c).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤cap) :
    ∃ r,solveSpatialAuto cap base=some r ∧
      SliceOkay ⟨3,base⟩ (30*cap+2) (60*cap+3) r := by
  let A : Numbered := ⟨3,base⟩
  cases E : completeProducer A with
  | some p =>
    have R : solveSpatialAuto cap base=some (.inr p) := by
      simp [solveSpatialAuto,(scoped_exact _ _).mpr W,show completeProducer ⟨3,base⟩=some p from E]
    exact ⟨_,R,solveSpatialAuto_checked cap base _ R⟩
  | none =>
    have F : RationalFeasible base := by
      by_contra D
      obtain ⟨p,P⟩ := (completeProducer_exact A W).mpr D
      simp [E] at P
    obtain ⟨c,C,lo,hi,Y,K⟩ := H.resolve_left (not_not_intro F)
    let d := adaptive 2 base
    obtain ⟨l,u,L,U,_⟩ := normalBand_bounds c base W F G
    have Q : (normalBand base c).finiteLevels=some (ceilR l,u.floor) :=
      ((normalBand base c).finiteLevels_spec _ _).mpr ⟨l,u,L,U,rfl,rfl⟩
    have Q' : (lo,hi)=(ceilR l,u.floor) := Option.some.inj (Y.symm.trans Q)
    have D : normalScore base c=some (windowCount lo hi,u-l) := by
      change bandScore (normalBand base c)=_
      rw [bandScore_bounded _ l u (normalBand_nonempty c base W F) L U]
      cases Q'
      rfl
    obtain ⟨l',u',L',U',_⟩ := normalBand_bounds d base W F G
    have D' : normalScore base d=some (windowCount (ceilR l') u'.floor,u'-l') :=
      bandScore_bounded _ l' u' (normalBand_nonempty d base W F) L' U'
    have S := adaptive_optimal 2 base c C
    change scoreLE (normalScore base d) (normalScore base c)=true at S
    rw [D,D'] at S
    simp only [scoreLE,decide_eq_true_eq] at S
    have V : windowCount (ceilR l') u'.floor≤cap := by
      rcases S with S|⟨S,T⟩ <;> omega
    have Qd : (normalBand base d).finiteLevels=some (ceilR l',u'.floor) :=
      ((normalBand base d).finiteLevels_spec _ _).mpr ⟨l',u',L',U',rfl,rfl⟩
    obtain ⟨r,R,T⟩ := solveSpatial_total d cap base W (adaptive_primitive 2 base) G (.inr ⟨_,_,Qd,V⟩)
    exact ⟨r,by simp [solveSpatialAuto,(scoped_exact _ _).mpr W,
      show completeProducer ⟨3,base⟩=none from E,show solveSpatial (adaptive 2 base) cap base=some r from R],T⟩

/-- The conditional trivariate optimization is safe to install even on
    an input family with no guaranteed narrow direction. -/
def spatialFirst (A : Numbered) : Option Proof :=
  if A.width=3 then
    match solveSpatialAuto 14 A.rows with
    | some (.inr p) => some p
    | some (.inl _) => none
    | none => Planar.planarFirst A
  else Planar.planarFirst A

theorem spatialFirst_sound (A : Numbered) (p : Proof) (H : spatialFirst A=some p) :
    checkNumbered A p=true := by
  unfold spatialFirst at H
  split at H
  · rename_i W
    cases E : solveSpatialAuto 14 A.rows with
    | none => exact Planar.planarFirst_sound _ _ (by simpa [E] using H)
    | some q =>
      cases q with
      | inl xs => simp [E] at H
      | inr r =>
        have T : r=p := by simpa [E] using H
        subst p
        have K := (solveSpatialAuto_checked 14 A.rows (.inr r) E).1
        have J : (⟨3,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
        exact J ▸ K
  · exact Planar.planarFirst_sound A p H

theorem spatialFirst_exact (A : Numbered) (W : wellScoped A.width A.rows)
    (G : BoundedRelaxation A) :
    (∃ p,spatialFirst A=some p) ↔ ¬∃ xs,check A xs=true := by
  constructor
  · rintro ⟨p,P⟩
    exact checkNumbered_sound A p (spatialFirst_sound A p P)
  · intro H
    by_cases D : A.width=3
    · cases E : solveSpatialAuto 14 A.rows with
      | none =>
        obtain ⟨p,P⟩ := (Planar.planarFirst_exact A W G).mpr H
        exact ⟨p,by simp [spatialFirst,D,E,P]⟩
      | some r =>
        cases r with
        | inl xs =>
          have K : check ⟨3,A.rows⟩ xs=true := solveSpatialAuto_checked 14 A.rows (.inl xs) E
          have J : (⟨3,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
          exact (H ⟨xs,J ▸ K⟩).elim
        | inr p => exact ⟨p,by simp [spatialFirst,D,E]⟩
    · obtain ⟨p,P⟩ := (Planar.planarFirst_exact A W G).mpr H
      exact ⟨p,by simp [spatialFirst,D,P]⟩

#print axioms solveSpatialAuto_total
#print axioms spatialFirst_exact
end BurningVerified.Symbolic.Refute.Transport
