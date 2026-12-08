import PreferNative3
import SharpSpatialSlice
import AxisBounds
import WidthFallback
set_option maxHeartbeats 2700000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def solveFast67 (fuel : ℕ) (base : List Row) : Option Proof :=
  if scopeCheck 3 base then
    match completeProducer ⟨3,base⟩ with
    | some p => some p
    | none => do
      let a ← fasterSpatial fuel base 4
      let (lo,hi) ← (normalBand base a).finiteLevels
      let s := windowCount lo hi
      if s≤4 then sharpWindow a base lo s else none
  else none

theorem solveFast67_checked (fuel : ℕ) (base : List Row) (p : Proof) (H : solveFast67 fuel base=some p) :
    SliceOkay ⟨3,base⟩ 34 67 (.inr p) := by
  unfold solveFast67 at H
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
theorem solveFast67_total (fuel : ℕ) (C : AllPlaneShort) (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩)
    (N : ¬∃ xs,Symbolic.check ⟨3,base⟩ xs=true)
    (Short : RationalFeasible base → ∃ a : Fin 3→ℤ,divisor a=1 ∧ HasShort base a 4) :
    ∃ p,solveFast67 fuel base=some p ∧ SliceOkay ⟨3,base⟩ 34 67 (.inr p) := by
  cases E : completeProducer ⟨3,base⟩ with
  | some p =>
    have R : solveFast67 fuel base=some p := by simp [solveFast67,(scoped_exact _ _).mpr W,E]
    exact ⟨p,R,solveFast67_checked fuel base p R⟩
  | none =>
    have F : RationalFeasible base := by
      by_contra D
      obtain ⟨p,P⟩ := (completeProducer_exact ⟨3,base⟩ W).mpr D
      rw [E] at P
      contradiction
    obtain ⟨a,A⟩ := (fasterSpatial_exact fuel base 4 (by decide) W B F).mpr (Short F)
    obtain ⟨P,l,u,L,U,T,S⟩ := fasterSpatial_sound fuel base 4 W B F a A
    have V : (normalBand base a).finiteLevels=some (ceilR l,u.floor) :=
      ((normalBand base a).finiteLevels_spec _ _).mpr ⟨l,u,L,U,rfl,rfl⟩
    have NE := normalBand_nonempty a base W F
    have Gap := (normalBand base a).gap_count _ _ V NE
    have K := levels_lt_width l u T 4 S
    obtain ⟨X,Y⟩ := band_tails a base (ceilR l) u.floor W (by omega) V
    obtain ⟨p,R⟩ := sharpWindow_total C a P base (ceilR l) _ W B N X Y
    have H : solveFast67 fuel base=some p := by simp [solveFast67,(scoped_exact _ _).mpr W,E,A,V,K,R]
    exact ⟨p,H,solveFast67_checked fuel base p H⟩

#print axioms solveFast67_total
#print axioms solveFast67_checked
end BurningVerified.Symbolic.Refute.Spatial
