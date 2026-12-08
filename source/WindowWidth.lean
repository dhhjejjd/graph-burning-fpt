import IntegerBand
import AutoBandWindow
set_option maxHeartbeats 1700000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

/-- Projection width bounds the number of retained slices, not the size
    or running time of the solver used within any one slice. -/
theorem count_le_width (l u : ℚ) (H : l≤u) :
    windowCount (ceilR l) u.floor≤(u-l).floor.toNat+1 := by
  by_cases E : u.floor<ceilR l
  · unfold windowCount
    have Z : u.floor-ceilR l+1≤0 := by omega
    omega
  · have R : (u.floor:ℚ)-(ceilR l:ℚ)≤u-l := by
      linarith [(floorR_sandwich u).1,(ceilR_sandwich l).2]
    have T : u.floor-ceilR l≤(u-l).floor := by
      apply (le_floorR_iff _ _).mpr
      exact_mod_cast R
    have P : 0≤(u-l).floor := (le_floorR_iff _ 0).mpr (by exact_mod_cast (sub_nonneg.mpr H))
    have G : 0≤u.floor-ceilR l+1 := by omega
    unfold windowCount
    have Z := Int.toNat_of_nonneg P
    have V := Int.toNat_of_nonneg G
    omega

/-- Any other contiguous interval that covers all rationally admissible
    integer levels must contain both reported endpoints when nonempty. -/
theorem tight_level_interval (B : RationalBand) (lo hi p q : ℤ)
    (X : B.constantsOK=true) (E : B.finiteLevels=some (lo,hi)) (L : lo≤hi)
    (Y : ∀ z : ℤ,B.Contains (z:ℚ) → p≤z ∧ z≤q) : p≤lo ∧ hi≤q := by
  have U := B.finiteLevels_exact lo hi E X
  exact ⟨(Y lo ((U lo).mpr ⟨le_rfl,L⟩)).1,(Y hi ((U hi).mpr ⟨L,le_rfl⟩)).2⟩

#print axioms count_le_width
#print axioms tight_level_interval
end BurningVerified.Symbolic.Refute.Transport
