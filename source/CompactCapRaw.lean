import CompactCapExact

namespace BurningVerified.Named
open Volume HistoryEngine

def RawInput.solveCompactCapped (A : RawInput) (k cap : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) : Option (List String) :=
  if H : 0<A.names.size then
    let edge := arcBool A.arcs
    (compactCappedRoot (availableCut weights) cap (descendingRows edge k) Finset.univ).answer.map fun xs =>
      let f := run (List.finRange A.names.size) edge k (listedPlan ⟨0,H⟩ xs)
      (schedule f).map (fun c => A.names[c])
  else some []

theorem RawInput.solveCompactCapped_eq (A : RawInput) (k cap : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) :
    A.solveCompactCapped k cap weights=A.solveBounded k := by
  by_cases H : 0<A.names.size
  · simp [RawInput.solveCompactCapped,RawInput.solveBounded,H,
      (compactCappedRoot_report _ (availableCut_safe weights) cap
        (descendingRows (arcBool A.arcs) k) Finset.univ).1]
  · simp [RawInput.solveCompactCapped,RawInput.solveBounded,H]

theorem RawInput.solveCompactCapped_checked (A : RawInput) (k cap : ℕ)
    (w : Option (Fin A.names.size → ℕ)) (xs : List String)
    (E : A.solveCompactCapped k cap w=some xs) : (withBudget A k).checkNames xs=true :=
  A.solveBounded_checked k xs ((A.solveCompactCapped_eq k cap w).symm.trans E)

theorem RawInput.solveCompactCapped_empty_iff (A : RawInput) (k cap : ℕ)
    (w : Option (Fin A.names.size → ℕ)) : A.solveCompactCapped k cap w=none ↔ ¬burns A k := by
  rw [A.solveCompactCapped_eq k cap w,A.solveBounded_empty_iff k]

def RawInput.cappedMemoMeter (A : RawInput) (k cap : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) : Bool × ℕ × ℕ :=
  if 0<A.names.size then
    let R := compactCappedRoot (availableCut weights) cap (descendingRows (arcBool A.arcs) k) Finset.univ
    (R.answer.isSome,R.nodes,R.cache.length)
  else (true,0,0)

theorem RawInput.cappedMemoMeter_bounds (A : RawInput) (k cap : ℕ)
    (w : Option (Fin A.names.size → ℕ)) :
    let R := A.cappedMemoMeter k cap w
    R.1=(A.prunedMeter k w).1 ∧ R.2.1≤(A.prunedMeter k w).2 ∧ R.2.2≤cap := by
  by_cases H : 0<A.names.size
  · simp only [RawInput.cappedMemoMeter,RawInput.prunedMeter,if_pos H]
    obtain ⟨P,Q,T⟩ := compactCappedRoot_report (availableCut w) (availableCut_safe w) cap
      (descendingRows (arcBool A.arcs) k) Finset.univ
    exact ⟨congrArg Option.isSome (P.trans (residualPruned_eq _ (availableCut_safe w) _ _).symm),Q,T⟩
  · simp [RawInput.cappedMemoMeter,RawInput.prunedMeter,H]

#print axioms RawInput.solveCompactCapped_eq
#print axioms RawInput.solveCompactCapped_checked
#print axioms RawInput.solveCompactCapped_empty_iff
#print axioms RawInput.cappedMemoMeter_bounds
end BurningVerified.Named
