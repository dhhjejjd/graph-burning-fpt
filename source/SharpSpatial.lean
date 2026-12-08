import SharpSpatialSlice
import AxisBounds
import WidthFallback
set_option maxHeartbeats 2700000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def solve67 (base : List Row) : Option Proof :=
  if scopeCheck 3 base then
    match completeProducer ⟨3,base⟩ with
    | some p => some p
    | none => do
      let a ← findSpatial base 4
      let (lo,hi) ← (normalBand base a).finiteLevels
      let s := windowCount lo hi
      if s≤4 then sharpWindow a base lo s else none
  else none

theorem solve67_checked (base : List Row) (p : Proof) (H : solve67 base=some p) :
    SliceOkay ⟨3,base⟩ 34 67 (.inr p) := by
  unfold solve67 at H
  split at H
  · rename_i S
    have W := (scoped_exact _ _).mp S
    cases E : completeProducer ⟨3,base⟩ with
    | some q =>
      have J : q=p := by simpa [E] using H
      subst p
      have V := completeProducer_sound _ W q E
      obtain ⟨u,rfl⟩ := producer_is_close _ _ E
      refine ⟨V,rfl,?_,?_⟩ <;> simp [proofShape,Shape.nodes,Shape.leaves]
    | none =>
      rw [E] at H
      obtain ⟨a,_,A⟩ := Option.bind_eq_some_iff.mp H
      obtain ⟨⟨lo,hi⟩,_,R⟩ := Option.bind_eq_some_iff.mp A
      dsimp only at R
      split at R
      · rename_i K
        have ⟨C,P,L,N⟩ := sharpWindow_checked a base lo (windowCount lo hi) W p R
        exact ⟨C,P,by omega,by omega⟩
      · contradiction
  · contradiction

/-- Fully executable 67-node result. Geometric existence enters separately
    at the root and at the nonempty infeasible planar slices. -/
theorem solve67_total (C : AllPlaneShort) (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩)
    (N : ¬∃ xs,Symbolic.check ⟨3,base⟩ xs=true)
    (Short : RationalFeasible base → ∃ a : Fin 3→ℤ,divisor a=1 ∧ HasShort base a 4) :
    ∃ p,solve67 base=some p ∧ SliceOkay ⟨3,base⟩ 34 67 (.inr p) := by
  cases E : completeProducer ⟨3,base⟩ with
  | some p =>
    have R : solve67 base=some p := by simp [solve67,(scoped_exact _ _).mpr W,E]
    exact ⟨p,R,solve67_checked base p R⟩
  | none =>
    have F : RationalFeasible base := by
      by_contra D
      obtain ⟨p,P⟩ := (completeProducer_exact ⟨3,base⟩ W).mpr D
      rw [E] at P
      contradiction
    obtain ⟨a,A⟩ := (findSpatial_exact base W B F 4 (by decide)).mpr (Short F)
    obtain ⟨P,l,u,L,U,T,S⟩ := findSpatial_sound base W B F 4 a A
    have V : (normalBand base a).finiteLevels=some (ceilR l,u.floor) :=
      ((normalBand base a).finiteLevels_spec _ _).mpr ⟨l,u,L,U,rfl,rfl⟩
    have NE := normalBand_nonempty a base W F
    have Gap := (normalBand base a).gap_count _ _ V NE
    have K := levels_lt_width l u T 4 S
    obtain ⟨X,Y⟩ := band_tails a base (ceilR l) u.floor W (by omega) V
    obtain ⟨p,R⟩ := sharpWindow_total C a P base (ceilR l) _ W B N X Y
    have H : solve67 base=some p := by simp [solve67,(scoped_exact _ _).mpr W,E,A,V,K,R]
    exact ⟨p,H,solve67_checked base p H⟩

def sharpCandidate (A : Numbered) : Option Proof :=
  if A.width=3 then solve67 A.rows
  else if A.width=2 then sharpPlane A.rows else none

theorem sharpCandidate_sound (A : Numbered) (p : Proof) (H : sharpCandidate A=some p) :
    checkNumbered A p=true := by
  unfold sharpCandidate at H
  split at H
  · rename_i W
    have J : (⟨3,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
    exact J ▸ (solve67_checked A.rows p H).1
  · split at H
    · rename_i W
      have J : (⟨2,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
      exact J ▸ (sharpPlane_checked A.rows p H).1
    · contradiction

def sharpFirst (A : Numbered) : Option Proof :=
  (sharpCandidate A).orElse (fun _=>widthFirst A)

theorem sharpFirst_sound (A : Numbered) (p : Proof) (H : sharpFirst A=some p) :
    checkNumbered A p=true := by
  cases E : sharpCandidate A with
  | none => exact widthFirst_sound _ _ (by simpa [sharpFirst,E] using H)
  | some q =>
    have K : q=p := by simpa [sharpFirst,E] using H
    subst p
    exact sharpCandidate_sound _ _ E

theorem sharpFirst_exact (A : Numbered) (W : wellScoped A.width A.rows)
    (G : BoundedRelaxation A) :
    (∃ p,sharpFirst A=some p) ↔ ¬∃ xs,Symbolic.check A xs=true := by
  constructor
  · rintro ⟨p,P⟩
    exact checkNumbered_sound A p (sharpFirst_sound A p P)
  · intro N
    cases E : sharpCandidate A with
    | none =>
      obtain ⟨p,P⟩ := (widthFirst_exact A W G).mpr N
      exact ⟨p,by simp [sharpFirst,E,P]⟩
    | some p => exact ⟨p,by simp [sharpFirst,E]⟩

#print axioms solve67_total
#print axioms sharpFirst_exact
end BurningVerified.Symbolic.Refute.Spatial
