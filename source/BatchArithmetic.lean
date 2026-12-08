import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BurningRound12

theorem oddPrefix (n : Nat) : ∑ r ∈ Finset.range n, (2*(r : ℤ)+1) = (n : ℤ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

theorem oddInterval (a b : Nat) (h : a≤b+1) :
    ∑ r ∈ Finset.Ico a (b+1), (2*(r : ℤ)+1) = ((b : ℤ)+1)^2-(a : ℤ)^2 := by
  have E : Finset.Ico a (b+1) = Finset.range (b+1) \ Finset.range a := by
    ext r
    simp
    omega
  have sub : Finset.range a ⊆ Finset.range (b+1) := by
    intro r R
    exact Finset.mem_range.mpr ((Finset.mem_range.mp R).trans_le h)
  rw [E]
  have S := Finset.sum_sdiff (s₁ := Finset.range a) (s₂ := Finset.range (b+1)) sub (f := fun r : Nat => 2*(r : ℤ)+1)
  rw [oddPrefix,oddPrefix] at S
  push_cast at S
  omega

/-- A terminating capacity batch cuts the owning slack by at least half.
    The consumed weight is already at least the weight of its last item. -/
theorem saturation (first last before : ℤ) (order : first≤last)
    (positive : 0≤first)
    (_afford : (last+1)^2-first^2≤before)
    (stop : before-((last+1)^2-first^2) < 2*first-1) :
    2*(before-((last+1)^2-first^2)) < before := by
  have H : (first+1)^2≤(last+1)^2 := by
    nlinarith [mul_nonneg (show 0≤last-first by omega)
      (show 0≤last+first+2 by omega)]
  nlinarith

theorem adjacentBlocks (b r start : ℤ) :
    start+(b+1)^2-r^2 =
      (start+(b+1)^2-(r+1)^2)+(2*r+1) := by ring

#print axioms oddInterval
#print axioms saturation
#print axioms adjacentBlocks
end BurningRound12
