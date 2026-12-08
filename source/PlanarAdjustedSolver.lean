import PlanarAdjustedWidth
import SpatialSlice
set_option maxHeartbeats 3500000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

theorem bestRaw_flat (base : List Row) (H : ¬0<(bestTriangle base).resolving) :
    ∃ z : Z2,bestRaw (verticesOf base)=z ∧ z≠(0,0) ∧ planarWidth (verticesOf base) z=0 := by
  let ps := verticesOf base
  change ∃ z : Z2,bestRaw ps=z ∧ z≠(0,0) ∧ planarWidth ps z=0
  change ¬0<(maxTriangle ps).resolving at H
  have R : bestRaw ps=fallbackRaw ps := by
    unfold bestRaw
    rw [if_neg H]
  cases L : ps with
  | nil =>
    rw [L] at R
    refine ⟨(1,0),R,by decide,?_⟩
    simp [planarWidth,spread]
  | cons p tail =>
    cases tail with
    | nil =>
      rw [L] at R
      refine ⟨(1,0),R,by decide,?_⟩
      simp [planarWidth,spread]
    | cons q qs =>
      have K : p≠q := by
        have N : ps.Nodup := Symbolic.FastMatrix.dedup_nodup _
        rw [L] at N
        exact fun J=>(List.nodup_cons.mp N).1 (List.mem_cons.mpr (Or.inl J))
      have P : p∈ps := by simp [L]
      have Q : q∈ps := by simp [L]
      rw [L] at R
      refine ⟨rawLine p q,R,raw_line_nonzero p q K,?_⟩
      rw [← L]
      apply width_of_equal_values ps _ (linZQ (rawLine p q) p)
      intro x X
      have T0 := maxTriangle_bounds ps p q x P Q X
      have J := T0.trans (le_of_not_gt H)
      have E := abs_nonpos_iff.mp J
      exact sub_eq_zero.mp (by rw [raw_line_spec,E,mul_zero])

def solvePlanar8 (A : Numbered) : Option Answer :=
  if A.width=2 ∧ scopeCheck 2 A.rows=true then
    let base := A.rows
    let T := bestTriangle base
    if let some c := completeProducer ⟨2,base⟩ then some (.inr c)
    else if 0<T.resolving ∧ 343*((metricScale T:ℤ)^2)≤48*sqZ (metricFrame T).p then
      let z := adjustedPlanarModel T
      some (.inl [z.1,z.2])
    else
      let a := vectorAt (bestNormal base)
      match (normalBand base a).finiteLevels with
      | none => none
      | some (lo,hi) =>
        if windowCount lo hi≤8 then
          match sliceModels a base with
          | some xs => some (.inl xs)
          | none => (planeWindow a base lo (windowCount lo hi)).map .inr
        else none
  else none

theorem solvePlanar8_checked (base : List Row) (r : Answer)
    (E : solvePlanar8 ⟨2,base⟩=some r) : SliceOkay ⟨2,base⟩ 18 35 r := by
  unfold solvePlanar8 at E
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
        exact adjusted_large_original base W G.1 G.2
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

theorem solvePlanar8_total (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) :
    ∃ r,solvePlanar8 ⟨2,base⟩=some r ∧ SliceOkay ⟨2,base⟩ 18 35 r := by
  suffices J : ∃ r,solvePlanar8 ⟨2,base⟩=some r by
    obtain ⟨r,R⟩ := J
    exact ⟨r,R,solvePlanar8_checked _ _ R⟩
  let T := bestTriangle base
  let z := adjustedPlanarModel T
  let a := vectorAt (bestNormal base)
  have S := (scoped_exact _ _).mpr W
  cases E : completeProducer ⟨2,base⟩ with
  | some p =>
    exact ⟨.inr p,by simp [solvePlanar8,S,E]⟩
  | none =>
    by_cases G : 0<T.resolving ∧ 343*((metricScale T:ℤ)^2)≤48*sqZ (metricFrame T).p
    · exact ⟨.inl [z.1,z.2],by simp [solvePlanar8,S,E,G,T,z]⟩
    · have N : RationalFeasible base := by
        by_contra H
        obtain ⟨p,P⟩ := (completeProducer_exact ⟨2,base⟩ W).mpr H
        simp [E] at P
      have Z : planarWidth (verticesOf base) (bestNormal base)<8 := by
        by_cases P : 0<T.resolving
        · exact adjusted_small_width base W B P (lt_of_not_ge (fun I=>G ⟨P,I⟩))
        · obtain ⟨c,_,C,R⟩ := bestRaw_flat base P
          have J := (bestNormal_exact base W B).2 _ C
          linarith only [J,R]
      obtain ⟨l,u,L,U,D,V⟩ := vertexWidth_band base W B N (bestNormal base)
      have KL : (normalBand base a).finiteLevels=some (ceilR l,u.floor) :=
        ((normalBand base a).finiteLevels_spec _ _).mpr ⟨l,u,L,U,rfl,rfl⟩
      rw [V] at Z
      have K := levels_lt_width l u D 8 (by simpa using Z)
      have P := (bestNormal_exact base W B).1
      have Sc : (scopeCheck 2 base)=true := S
      have GD : ¬(0<(bestTriangle base).resolving ∧ 343*((metricScale (bestTriangle base):ℤ)^2)≤48*sqZ (metricFrame (bestTriangle base)).p) := G
      cases M : sliceModels a base with
      | some xs => exact ⟨.inl xs,by simp [solvePlanar8,Sc,E,GD,show (normalBand base (vectorAt (bestNormal base))).finiteLevels = _ from KL,K,show sliceModels (vectorAt (bestNormal base)) base = _ from M]⟩
      | none =>
        have J : ¬∃ xs,check ⟨2,base⟩ xs=true := by
          rintro ⟨xs,X⟩
          obtain ⟨ys,Y⟩ := sliceModels_complete base W B a P _ _ KL (by omega) xs X
          simp [M] at Y
        have C := (normalBand base a).gap_count _ _ KL (normalBand_nonempty a base W N)
        obtain ⟨H₁,H₂⟩ := band_tails a base _ _ W (by omega) KL
        obtain ⟨p,Q⟩ := planeWindow_total a P base _ _ W B J H₁ H₂
        exact ⟨.inr p,by simp [solvePlanar8,Sc,E,GD,show (normalBand base (vectorAt (bestNormal base))).finiteLevels = _ from KL,K,show sliceModels (vectorAt (bestNormal base)) base = _ from M,show planeWindow (vectorAt (bestNormal base)) base _ _ = _ from Q]⟩

#print axioms solvePlanar8_total
#print axioms solvePlanar8_checked
end BurningVerified.Symbolic.Refute.Planar
