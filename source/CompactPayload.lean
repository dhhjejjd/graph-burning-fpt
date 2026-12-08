import CompactCapRaw
import CompactCapRange

namespace BurningVerified.Volume

/-- Logical residual vertex occurrences in the cache. Does not account
    for tree or list pointers, allocation, or in-memory sharing. -/
def residualVertexPositions {n : ℕ} (C : CompactCache n) : ℕ :=
  (C.map fun key => key.2.card).sum

theorem residualVertexPositions_bound {n : ℕ} (C : CompactCache n) :
    residualVertexPositions C≤C.length*n := by
  induction C with
  | nil => simp [residualVertexPositions]
  | cons a as I =>
    have A : a.2.card≤n := by
      simpa using Finset.card_le_card (Finset.subset_univ a.2)
    simp only [residualVertexPositions,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add A I).trans_eq (Nat.add_comm _ _)

theorem compactCappedRoot_payload {n : ℕ} (cut : ResidualCut n) (S : SafeCut cut)
    (cap : ℕ) (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    residualVertexPositions (compactCappedRoot cut cap rows U).cache≤cap*n := by
  exact (residualVertexPositions_bound _).trans
    (Nat.mul_le_mul_right _ (compactCappedRoot_report cut S cap rows U).2.2)

#print axioms compactCappedRoot_payload
end BurningVerified.Volume

namespace BurningVerified.Named
open Volume HistoryEngine

theorem RawInput.cappedMemoMeter_mono (A : RawInput) (k a b : ℕ)
    (w : Option (Fin A.names.size → ℕ)) (B : a≤b) :
    (A.cappedMemoMeter k b w).2.1≤(A.cappedMemoMeter k a w).2.1 := by
  by_cases H : 0<A.names.size
  · simpa only [RawInput.cappedMemoMeter,if_pos H] using
      compactCappedRoot_nodes_mono (availableCut w) (availableCut_safe w) a b B
        (descendingRows (arcBool A.arcs) k) Finset.univ
  · simp [RawInput.cappedMemoMeter,H]

theorem RawInput.cappedMemoMeter_exact_threshold (A : RawInput) (k cap : ℕ)
    (w : Option (Fin A.names.size → ℕ)) :
    A.cappedMemoMeter k cap w=A.memoMeter k w ↔ (A.memoMeter k w).2.2≤cap := by
  constructor
  · intro H
    rw [← H]
    exact (A.cappedMemoMeter_bounds k cap w).2.2
  · intro H
    by_cases N : 0<A.names.size
    · simp only [RawInput.memoMeter,if_pos N] at H
      simp only [RawInput.cappedMemoMeter,RawInput.memoMeter,if_pos N]
      let rows := descendingRows (arcBool A.arcs) k
      let cut := availableCut w
      have P : compactMemoRoot cut rows Finset.univ=packResult (residualMemo cut rows Finset.univ []) :=
        compactMemoRoot_reference _ _ _
      have W : (compactMemoRoot cut rows Finset.univ).cache.length≤cap := by
        rw [P]
        simpa [packResult,packCache] using H
      have E := (compactCappedRoot_exact_threshold cut (availableCut_safe w) cap rows Finset.univ).mpr W
      let T := compactCappedRoot cut cap rows Finset.univ
      let R := residualMemo cut rows Finset.univ []
      change (T.answer.isSome,T.nodes,T.cache.length)=(R.answer.isSome,R.nodes,R.cache.length)
      have Z : T=packResult R := E.trans P
      simp [Z,packResult,packCache]
    · simp [RawInput.cappedMemoMeter,RawInput.memoMeter,N]

#print axioms RawInput.cappedMemoMeter_mono
#print axioms RawInput.cappedMemoMeter_exact_threshold
end BurningVerified.Named
