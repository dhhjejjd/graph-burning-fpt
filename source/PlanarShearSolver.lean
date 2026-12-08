import ShearCap2
set_option maxHeartbeats 3500000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def solvePlanar6 (A : Numbered) : Option Answer :=
  if A.width=2 ∧ scopeCheck 2 A.rows=true then
    let base := A.rows
    let T := bestTriangle base
    if let some c := completeProducer ⟨2,base⟩ then some (.inr c)
    else if 0<T.resolving ∧ shearEnergyHigh T then
      let z := shearedPlanarModel T
      some (.inl [z.1,z.2])
    else
      let a := vectorAt (shearNormal base)
      match (normalBand base a).finiteLevels with
      | none => none
      | some (lo,hi) =>
        if windowCount lo hi≤6 then
          match sliceModels a base with
          | some xs => some (.inl xs)
          | none => (planeWindow a base lo (windowCount lo hi)).map .inr
        else none
  else none

theorem solvePlanar6_checked (base : List Row) (r : Answer)
    (E : solvePlanar6 ⟨2,base⟩=some r) : SliceOkay ⟨2,base⟩ 14 27 r := by
  unfold solvePlanar6 at E
  dsimp only at E
  split at E
  · rename_i S
    have W := (scoped_exact _ _).mp S.2
    split at E
    · rename_i p P
      have I := Option.some.inj E
      rw [← I]
      have C := completeProducer_sound _ W p P
      obtain ⟨u,rfl⟩ := producer_is_close _ _ P
      exact ⟨C,rfl,by simp [proofShape,Shape.leaves],by simp [proofShape,Shape.nodes]⟩
    · split at E
      · rename_i G
        rw [← Option.some.inj E]
        exact shear_large_original base W G.1 G.2
      · split at E
        · contradiction
        · rename_i lo hi _
          split at E
          · rename_i L
            split at E
            · rename_i xs X
              rw [← Option.some.inj E]
              exact sliceModels_sound _ _ _ X
            · obtain ⟨p,P,rfl⟩ := Option.map_eq_some_iff.mp E
              obtain ⟨M,N⟩ := planeWindow_shape _ _ _ _ p P
              exact ⟨planeWindow_checked _ _ _ _ W p P,planeWindow_pure _ _ _ _ p P,by omega,by omega⟩
          · contradiction
  · contradiction

theorem solvePlanar6_total (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) :
    ∃ r,solvePlanar6 ⟨2,base⟩=some r ∧ SliceOkay ⟨2,base⟩ 14 27 r := by
  suffices J : ∃ r,solvePlanar6 ⟨2,base⟩=some r by
    obtain ⟨r,R⟩ := J
    exact ⟨r,R,solvePlanar6_checked _ _ R⟩
  let T := bestTriangle base
  let z := shearedPlanarModel T
  let a := vectorAt (shearNormal base)
  have S := (scoped_exact _ _).mpr W
  cases E : completeProducer ⟨2,base⟩ with
  | some p =>
    exact ⟨.inr p,by simp [solvePlanar6,S,E]⟩
  | none =>
    by_cases G : 0<T.resolving ∧ shearEnergyHigh T
    · exact ⟨.inl [z.1,z.2],by simp [solvePlanar6,S,E,G,T,z]⟩
    · have N : RationalFeasible base := by
        by_contra H
        obtain ⟨p,P⟩ := (completeProducer_exact ⟨2,base⟩ W).mpr H
        simp [E] at P
      have Z := shear_small_width base W B G
      obtain ⟨l,u,L,U,D,V⟩ := vertexWidth_band base W B N (shearNormal base)
      have KL : (normalBand base a).finiteLevels=some (ceilR l,u.floor) :=
        ((normalBand base a).finiteLevels_spec _ _).mpr ⟨l,u,L,U,rfl,rfl⟩
      rw [V] at Z
      have K := levels_lt_width l u D 6 (by simpa using Z)
      have P := shearNormal_primitive base W B
      have Sc : (scopeCheck 2 base)=true := S
      have GD : ¬(0<(bestTriangle base).resolving ∧ shearEnergyHigh (bestTriangle base)) := G
      cases M : sliceModels a base with
      | some xs => exact ⟨.inl xs,by simp [solvePlanar6,Sc,E,GD,show (normalBand base (vectorAt (shearNormal base))).finiteLevels = _ from KL,K,show sliceModels (vectorAt (shearNormal base)) base = _ from M]⟩
      | none =>
        have J : ¬∃ xs,check ⟨2,base⟩ xs=true := by
          rintro ⟨xs,X⟩
          obtain ⟨ys,Y⟩ := sliceModels_complete base W B a P _ _ KL (by omega) xs X
          simp [M] at Y
        have C := (normalBand base a).gap_count _ _ KL (normalBand_nonempty a base W N)
        obtain ⟨H₁,H₂⟩ := band_tails a base _ _ W (by omega) KL
        obtain ⟨p,Q⟩ := planeWindow_total a P base _ _ W B J H₁ H₂
        exact ⟨.inr p,by simp [solvePlanar6,Sc,E,GD,show (normalBand base (vectorAt (shearNormal base))).finiteLevels = _ from KL,K,show sliceModels (vectorAt (shearNormal base)) base = _ from M,show planeWindow (vectorAt (shearNormal base)) base _ _ = _ from Q]⟩

#print axioms solvePlanar6_total
#print axioms solvePlanar6_checked
end BurningVerified.Symbolic.Refute.Planar
