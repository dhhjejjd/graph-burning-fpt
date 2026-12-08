import Round7Arithmetic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BurningRound9

open BurningRound7

/-- Local witnesses are charged together, using distinct odd weights once. -/
theorem budget_of_retained (I : Finset ℕ) (G R : ℕ → Finset ℕ) (d : ℕ → ℕ)
    (dis : (↑I : Set ℕ).PairwiseDisjoint R)
    (loss : ∀ i ∈ I, (G i).card ≤ (R i).card+1)
    (weight : ∀ i ∈ I, ∑ r ∈ R i, (2*r+1) ≤ d i) :
    ∑ i ∈ I, (G i).card ≤ I.card + (∑ i ∈ I, d i).sqrt := by
  classical
  have C := Finset.card_biUnion dis
  have SS := Finset.sum_biUnion (f := fun r => 2*r+1) dis
  have H := distinct_odd_weight (I.biUnion R)
  have U : ∑ i ∈ I, ∑ r ∈ R i, (2*r+1) ≤ ∑ i ∈ I, d i :=
    Finset.sum_le_sum weight
  have A : (I.biUnion R).card ≤ (∑ i ∈ I, d i).sqrt :=
    Nat.le_sqrt'.mpr (H.trans (SS.symm ▸ U))
  have B : ∑ i ∈ I, (G i).card ≤ ∑ i ∈ I, ((R i).card+1) :=
    Finset.sum_le_sum loss
  rw [Finset.sum_add_distrib, ← C] at B
  simpa using (show ∑ i ∈ I, (G i).card ≤ (∑ _ ∈ I, (1 : Nat)) + (∑ i ∈ I, d i).sqrt by omega)

/-- Pick any erasable test item per nonempty minimal cover, for every rank. -/
theorem budget_of_minimal (I : Finset ℕ) (G : ℕ → Finset ℕ) (d : ℕ → ℕ)
    (dis : (↑I : Set ℕ).PairwiseDisjoint G)
    (minimal : ∀ i ∈ I, ∀ r ∈ G i, ∑ x ∈ (G i).erase r, (2*x+1) < d i) :
    ∑ i ∈ I, (G i).card ≤ I.card + (∑ i ∈ I, d i).sqrt := by
  classical
  let R (i : ℕ) : Finset ℕ :=
    if h : (G i).Nonempty then (G i).erase ((G i).min' h) else ∅
  have subR (i : ℕ) : R i ⊆ G i := by
    unfold R
    split
    · exact Finset.erase_subset _ _
    · exact Finset.empty_subset _
  apply budget_of_retained I G R d
  · intro i hi j hj ne
    exact (dis hi hj ne).mono (subR i) (subR j)
  · intro i _
    unfold R
    split
    · rename_i h
      rw [Finset.card_erase_of_mem ((G i).min'_mem h)]
      omega
    · rename_i h
      have E : G i = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [E]
  · intro i hi
    unfold R
    split
    · rename_i h
      exact (minimal i hi _ ((G i).min'_mem h)).le
    · simp

/-- Binary gated sum realizes exactly the bounded product; no variable
    multiplication is needed in the compiled instance. -/
theorem gated_binary_product (I : Finset ℕ) (b : ℕ → Bool) (K : ℤ) :
    (∑ j ∈ I, (2:ℤ)^(j+1) * (if b j then K else 0)) =
      2*K*(∑ j ∈ I, if b j then (2:ℤ)^j else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  cases h : b j <;> simp [h,pow_succ] <;> ring

#print axioms budget_of_minimal
#print axioms gated_binary_product

end BurningRound9
