import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace BurningRound7

def prefixSum (xs : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, xs j

theorem correction (A K e : ℤ) : (A + (K-e)) - (A+K) = -e := by omega

/-- One flow through each prefix cut cancels its signed deficit locally. -/
theorem per_bin (D B leftErr rightErr : ℤ) :
    (D-B+(rightErr-leftErr))+(B+leftErr-rightErr)=D := by omega

theorem prefix_flow (D B e : ℕ → ℤ) (i : ℕ) :
    prefixSum (fun j => (D j - B j + (e (j+1)-e j)) +
      (B j + e j - e (j+1))) i = prefixSum D i := by
  unfold prefixSum
  congr 1
  funext j
  exact per_bin _ _ _ _

theorem odd_sum (n : ℕ) : ∑ i ∈ Finset.range n, (2*i+1) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

theorem distinct_odd_weight (s : Finset ℕ) : s.card^2 ≤ ∑ r ∈ s, (2*r+1) := by
  classical
  let low := Finset.range s.card
  let A := low \ s
  let B := s \ low
  have hl : low.card = s.card := Finset.card_range _
  have he : A.card = B.card := by
    dsimp [A,B]
    rw [Finset.card_sdiff, Finset.card_sdiff, hl, Finset.inter_comm]
  have hA : ∑ r ∈ A, (2*r+1) ≤ A.card*(2*s.card+1) := by
    rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro r hr
    have h := Finset.mem_range.mp (Finset.mem_sdiff.mp hr).1
    omega
  have hB : B.card*(2*s.card+1) ≤ ∑ r ∈ B, (2*r+1) := by
    rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro r hr
    have h : ¬ r < s.card := fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_range.mpr h)
    omega
  rw [he] at hA
  have left : (∑ r ∈ A, (2*r+1)) + ∑ r ∈ low ∩ s, (2*r+1) =
      ∑ r ∈ low, (2*r+1) := by
    dsimp [A]
    have Eq : low \ (low ∩ s) = low \ s := by ext x; simp
    simpa only [Eq] using
      (Finset.sum_sdiff (Finset.inter_subset_left : low ∩ s ⊆ low)
        (f := fun r => 2*r+1))
  have right : (∑ r ∈ B, (2*r+1)) + ∑ r ∈ low ∩ s, (2*r+1) =
      ∑ r ∈ s, (2*r+1) := by
    dsimp [B]
    rw [Finset.inter_comm low s]
    have Eq : s \ (s ∩ low) = s \ low := by ext x; simp
    simpa only [Eq] using
      (Finset.sum_sdiff (Finset.inter_subset_left : s ∩ low ⊆ s)
        (f := fun r => 2*r+1))
  rw [show s.card^2 = ∑ r ∈ low, (2*r+1) from (odd_sum s.card).symm,
    ← left, ← right]
  omega

theorem distinct_positive_odd_weight (s : Finset ℕ) (pos : ∀ r ∈ s, 1 ≤ r) :
    s.card^2 + 2*s.card ≤ ∑ r ∈ s, (2*r+1) := by
  classical
  let t := s.image (· - 1)
  have inj : Set.InjOn (fun r : Nat => r-1) (↑s : Set Nat) := by
    intro a A b B E
    change a-1 = b-1 at E
    have A' := pos a A
    have B' := pos b B
    omega
  have ct : t.card = s.card := Finset.card_image_of_injOn inj
  have E : ∑ r ∈ t, (2*r+1) = ∑ r ∈ s, (2*(r-1)+1) := Finset.sum_image inj
  have S : (∑ r ∈ s, (2*(r-1)+1)) + 2*s.card = ∑ r ∈ s, (2*r+1) := by
    rw [Nat.mul_comm 2, ← Nat.nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r R
    have P := pos r R
    omega
  have H := distinct_odd_weight t
  rw [ct,E] at H
  omega

/-- Removing the smallest radius leaves only positive radii. This gives
    the floor-square-root bound, not just a ceiling bound. -/
theorem minimal_cover_slots (s : Finset ℕ) (d c : ℕ)
    (sq : d < (c+1)^2)
    (minimal : ∀ r ∈ s, ∑ x ∈ s.erase r, (2*x+1) < d) : s.card ≤ c := by
  classical
  by_contra! h
  have sne : s.Nonempty := Finset.card_pos.mp (by omega)
  let r := s.min' sne
  have hr : r ∈ s := s.min'_mem sne
  have pos : ∀ x ∈ s.erase r, 1 ≤ x := by
    intro x hx
    obtain ⟨ne, xs⟩ := Finset.mem_erase.mp hx
    have le : r ≤ x := s.min'_le x xs
    omega
  have M := distinct_positive_odd_weight (s.erase r) pos
  have K : (s.erase r).card+1 = s.card := by rw [Finset.card_erase_of_mem hr]; omega
  have J : ((s.erase r).card + 1)^2 = (s.erase r).card^2 + 2*(s.erase r).card + 1 := by ring
  have C : (c+1)^2 ≤ s.card^2 := Nat.pow_le_pow_left (by omega) _
  have Q := minimal r hr
  rw [← K,J] at C
  omega

#print axioms prefix_flow
#print axioms minimal_cover_slots
end BurningRound7
