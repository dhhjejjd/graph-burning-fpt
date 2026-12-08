import SpatialAuto
import WindowWidth
set_option maxHeartbeats 1800000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

theorem levels_lt_width (l u : ℚ) (L : l≤u) (cap : ℕ)
    (K : u-l<(cap:ℚ)) : windowCount (ceilR l) u.floor≤cap := by
  have F := (floorR_sandwich (u-l)).1.trans_lt K
  have I : (u-l).floor<(cap:ℤ) := by exact_mod_cast F
  have H := count_le_width l u L
  have J : 0≤(u-l).floor := (le_floorR_iff _ 0).mpr (by simpa only [Int.cast_zero] using sub_nonneg.mpr L)
  omega

/-- The geometric premise is explicit. In paper one can provide it using a
    three-dimensional flatness theorem; this declaration does not postulate
    or import such a theorem into the trusted Lean chain. -/
theorem spatial_width_lt_four_refutation (a : Fin 3→ℤ) (base : List Row)
    (W : wellScoped 3 base) (P : divisor a=1) (G : BoundedRelaxation ⟨3,base⟩)
    (N : ¬∃ xs,check ⟨3,base⟩ xs=true)
    (H : (normalBand base a).empty=true ∨ ∃ l u : ℚ,
      (normalBand base a).lower=some l ∧ (normalBand base a).upper=some u ∧
      l≤u ∧ u-l<4) :
    ∃ p, solveSpatial a 4 base=some (.inr p) ∧ checkNumbered ⟨3,base⟩ p=true ∧
      purePlanarTree p=true ∧ (proofShape p).leaves≤122 ∧ (proofShape p).nodes≤243 := by
  have D : (normalBand base a).empty=true ∨ ∃ lo hi,
      (normalBand base a).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤4 := by
    rcases H with E|⟨l,u,L,U,A,B⟩
    · exact Or.inl E
    · exact Or.inr ⟨ceilR l,u.floor,((normalBand base a).finiteLevels_spec _ _).mpr ⟨l,u,L,U,rfl,rfl⟩,
        levels_lt_width l u A 4 (by simpa using B)⟩
  obtain ⟨r,R,Q⟩ := solveSpatial_total a 4 base W P G D
  cases r with
  | inl xs => exact (N ⟨xs,Q⟩).elim
  | inr p => exact ⟨p,R,Q⟩

#print axioms spatial_width_lt_four_refutation
end BurningVerified.Symbolic.Refute.Transport
