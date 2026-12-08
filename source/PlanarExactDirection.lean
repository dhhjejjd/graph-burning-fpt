import PlanarWidthGeometry
import SpatialFlatness
set_option maxHeartbeats 3200000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def fallbackRaw : List Q2→Z2
    | p::q::_ => rawLine p q
    | _ => (1,0)

def bestRaw (ps : List Q2) : Z2 :=
  let T := maxTriangle ps
  if 0<T.resolving then scanBest ps T else fallbackRaw ps

def bestNormal (base : List Row) : Z2 := primitivePair (bestRaw (verticesOf base))

theorem width_of_equal_values (ps : List Q2) (a : Z2) (x : ℚ)
    (H : ∀ p∈ps,linZQ a p=x) : planarWidth ps a=0 := by
  by_cases E : ps=[]
  · simp [planarWidth,spread,E]
  · obtain ⟨p,P,q,Q,A⟩ := width_attained ps E a
    rw [A,H p P,H q Q,sub_self]

theorem bestRaw_exact (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) :
    let ps := verticesOf base
    let z := bestRaw ps
    z≠(0,0) ∧ ∀ a : Z2,a≠(0,0) → planarWidth ps z≤planarWidth ps a := by
  let ps := verticesOf base
  let T := bestTriangle base
  by_cases H : 0<T.resolving
  · have R : bestRaw ps=scanBest ps T := by unfold bestRaw; exact if_pos H
    change bestRaw ps≠(0,0) ∧ _
    rw [R]
    exact scanBest_exact base W B H
  · have weak : ∃ z : Z2,bestRaw ps=z ∧ z≠(0,0) ∧ planarWidth ps z=0 := by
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
    obtain ⟨z,R,J,S⟩ := weak
    change bestRaw ps≠(0,0) ∧ _
    rw [R]
    exact ⟨J,fun a _=>by rw [S]; exact width_nonneg ps a⟩

theorem primitive_width_le (ps : List Q2) (a : Z2) (A : a≠(0,0)) :
    planarWidth ps (primitivePair a)≤planarWidth ps a := by
  by_cases E : ps=[]
  · simp [planarWidth,spread,E]
  · obtain ⟨p,P,q,Q,J⟩ := width_attained ps E (primitivePair a)
    have H := (abs_le.mp (width_bounded_values ps a q p Q P)).2
    rw [normalized_linZQ a q,normalized_linZQ a p,← mul_sub,← J] at H
    have D : (1:ℚ)≤divisor (vectorAt a) := by
      exact_mod_cast divisor_pos_of_nonzero _ (vectorAt_nz a A)
    have T := mul_le_mul_of_nonneg_right D (width_nonneg ps (primitivePair a))
    rw [one_mul] at T
    exact T.trans H

theorem bestNormal_exact (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) :
    divisor (vectorAt (bestNormal base))=1 ∧ ∀ a : Z2,a≠(0,0) →
      planarWidth (verticesOf base) (bestNormal base)≤planarWidth (verticesOf base) a := by
  obtain ⟨Z,D⟩ := bestRaw_exact base W B
  have T := primitiveNormal_primitive _ (vectorAt_nz _ Z)
  exact ⟨by rw [bestNormal,vectorAt_primitivePair]; exact T,
    fun a A=>(primitive_width_le _ _ Z).trans (D a A)⟩

theorem bestNormal_levels (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) (F : RationalFeasible base)
    (H : ∃ a : Z2,a≠(0,0) ∧ planarWidth (verticesOf base) a<3) :
    ∃ lo hi,(normalBand base (vectorAt (bestNormal base))).finiteLevels=some (lo,hi) ∧
      windowCount lo hi≤3 := by
  obtain ⟨a,A,D⟩ := H
  obtain ⟨l,u,L,U,T,E⟩ := vertexWidth_band base W B F (bestNormal base)
  have K := ((bestNormal_exact base W B).2 a A).trans_lt D
  rw [E] at K
  exact ⟨ceilR l,u.floor,
    ((normalBand base (vectorAt (bestNormal base))).finiteLevels_spec _ _).mpr ⟨l,u,L,U,rfl,rfl⟩,
    levels_lt_width l u T 3 (by simpa using K)⟩

#print axioms bestNormal_exact
#print axioms bestNormal_levels
end BurningVerified.Symbolic.Refute.Planar
