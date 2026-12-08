import PlanarExactDirection
import SpatialTighter
set_option maxHeartbeats 2800000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

/-- Exact width, rather than existence of some small integer window;
    the latter does not transfer under minimization and translation. -/
def PlaneHasShort (base : List Row) : Prop :=
    ∃ a : Z2,a≠(0,0) ∧ planarWidth (verticesOf base) a<3

def AllPlaneShort : Prop :=
  ∀ base : List Row, wellScoped 2 base → BoundedRelaxation ⟨2,base⟩ →
    RationalFeasible base → (¬∃ xs,check ⟨2,base⟩ xs=true) → PlaneHasShort base

def sharpPlane (base : List Row) : Option Proof :=
  if scopeCheck 2 base then
    match completeProducer ⟨2,base⟩ with
    | some p => some p
    | none =>
      let a := vectorAt (bestNormal base)
      if divisor a=1 then
        match (normalBand base a).finiteLevels with
        | some (lo,hi) =>
          let s := windowCount lo hi
          if s≤3 then planeWindow a base lo s else none
        | none => none
      else none
  else none

theorem sharpPlane_checked (base : List Row) (p : Proof) (H : sharpPlane base=some p) :
    SliceOkay ⟨2,base⟩ 8 15 (.inr p) := by
  unfold sharpPlane at H
  split at H
  · rename_i S
    have W := (scoped_exact _ _).mp S
    cases E : completeProducer ⟨2,base⟩ with
    | some q =>
      have J : q=p := by simpa [E] using H
      subst p
      have V := completeProducer_sound _ W q E
      obtain ⟨u,rfl⟩ := producer_is_close _ _ E
      refine ⟨V,rfl,?_,?_⟩ <;> simp [proofShape,Shape.nodes,Shape.leaves]
    | none =>
      rw [E] at H
      dsimp only at H
      split at H
      · rename_i Prim
        split at H
        · split at H
          · rename_i Cap
            obtain ⟨L,N⟩ := planeWindow_shape _ _ _ _ _ H
            exact ⟨planeWindow_checked _ _ _ _ W _ H,
              planeWindow_pure _ _ _ _ _ H,by omega,by omega⟩
          · contradiction
        · contradiction
      · contradiction
  · contradiction

theorem sharpPlane_total (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) (N : ¬∃ xs,check ⟨2,base⟩ xs=true)
    (E : RationalFeasible base → PlaneHasShort base) :
    ∃ p,sharpPlane base=some p ∧ SliceOkay ⟨2,base⟩ 8 15 (.inr p) := by
  cases T : completeProducer ⟨2,base⟩ with
  | some p =>
    have H : sharpPlane base=some p := by simp [sharpPlane,(scoped_exact _ _).mpr W,T]
    exact ⟨p,H,sharpPlane_checked base p H⟩
  | none =>
    have F : RationalFeasible base := by
      by_contra D
      obtain ⟨p,P⟩ := (completeProducer_exact ⟨2,base⟩ W).mpr D
      rw [T] at P
      contradiction
    let a := vectorAt (bestNormal base)
    have Pr : divisor a=1 := (bestNormal_exact base W B).1
    obtain ⟨lo,hi,Y,K⟩ := bestNormal_levels base W B F (E F)
    have Y' : (normalBand base a).finiteLevels=some (lo,hi) := Y
    have G := normalBand_nonempty a base W F
    have Z := (normalBand base a).gap_count lo hi Y' G
    obtain ⟨L,R⟩ := band_tails a base lo hi W (by omega) Y'
    obtain ⟨p,P⟩ := planeWindow_total a Pr base lo _ W B N L R
    have H : sharpPlane base=some p := by
      simp [sharpPlane,(scoped_exact _ _).mpr W,T,
        show divisor (vectorAt (bestNormal base))=1 from Pr,Y,K,show
          planeWindow (vectorAt (bestNormal base)) base lo (windowCount lo hi)=some p from P]
    exact ⟨p,H,sharpPlane_checked base p H⟩

#print axioms sharpPlane_total
end BurningVerified.Symbolic.Refute.Transport
