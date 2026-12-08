import AdaptiveClose
set_option maxHeartbeats 2100000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

theorem adaptive_member (n : ℕ) (base : List Row) :
    adaptive n base∈firstAxis n base::candidates n base :=
  (bestBy_spec (normalScore base) (firstAxis n base) (candidates n base)).1

theorem windowCount_of_width {lo hi : ℚ} (d : ℕ) (D : (d:ℚ)≤hi-lo) :
    d≤windowCount (ceilR lo) hi.floor := by
  have L := (ceilR_sandwich lo).1
  have U := (floorR_sandwich hi).2
  have X : (d:ℚ)<(hi.floor:ℚ)-(ceilR lo:ℚ)+2 := by linarith
  have Y : (d:ℤ)<hi.floor-ceilR lo+2 := by exact_mod_cast X
  unfold windowCount
  omega

theorem adaptive_wide_proof {n : ℕ} (base : List Row)
    (W : wellScoped (n+1) base) (F : RationalFeasible base) (B : BoundedRelaxation ⟨n+1,base⟩)
    (d : ℕ) (C : ∀ a∈firstAxis n base::candidates n base,
      ∃ v w,System v base ∧ System w base ∧ (d:ℚ)≤
        lin w (denseTerms a)-lin v (denseTerms a))
    (p : Proof) (H : adaptiveProof ⟨n+1,base⟩=some p) :
    d+2≤(proofShape p).leaves := by
  let a := adaptive n base
  obtain ⟨l,u,L,U,_⟩ := normalBand_bounds a base W F B
  obtain ⟨v,w,V,X,D⟩ := C a (adaptive_member n base)
  have J (z : ℕ→ℚ) (Z : System z base) :
      (normalBand base a).Contains (lin z (denseTerms a)) :=
    (directionBand_exact ⟨n+1,base⟩ _ W (dense_scope a) _).mpr ⟨z,Z,rfl⟩
  have G := (J v V).2.1 l L
  have K := (J w X).2.2 u U
  have T : d≤windowCount (ceilR l) u.floor := windowCount_of_width d (by linarith)
  have S := windowWith_leaves _ _ _ _ _ _ (adaptive_window_of_proof base W F l u L U p H)
  omega

#print axioms adaptive_wide_proof
end BurningVerified.Symbolic.Refute.Transport
