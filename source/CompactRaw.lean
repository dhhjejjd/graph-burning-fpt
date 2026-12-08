import CompactBounds
import PrunedRaw

namespace BurningVerified.Named
open Volume HistoryEngine

/-- Same vertex-name schedule as the original DFS, with a fresh cache tied
    to this run's immutable descending ball table. -/
def RawInput.solveCompactMemo (A : RawInput) (k : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) : Option (List String) :=
  if H : 0<A.names.size then
    let edge := arcBool A.arcs
    (compactMemoRoot (availableCut weights) (descendingRows edge k) Finset.univ).answer.map fun xs =>
      let f := run (List.finRange A.names.size) edge k (listedPlan ⟨0,H⟩ xs)
      (schedule f).map (fun c => A.names[c])
  else some []

theorem RawInput.solveCompactMemo_eq (A : RawInput) (k : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) :
    A.solveCompactMemo k weights=A.solveBounded k := by
  by_cases H : 0<A.names.size
  · simp [RawInput.solveCompactMemo,RawInput.solveBounded,H,
      compactMemoRoot_eq _ (availableCut_safe weights)]
  · simp [RawInput.solveCompactMemo,RawInput.solveBounded,H]

theorem RawInput.solveCompactMemo_checked (A : RawInput) (k : ℕ)
    (w : Option (Fin A.names.size → ℕ)) (xs : List String)
    (E : A.solveCompactMemo k w=some xs) : (withBudget A k).checkNames xs=true :=
  A.solveBounded_checked k xs ((A.solveCompactMemo_eq k w).symm.trans E)

theorem RawInput.solveCompactMemo_empty_iff (A : RawInput) (k : ℕ)
    (w : Option (Fin A.names.size → ℕ)) : A.solveCompactMemo k w=none ↔ ¬burns A k := by
  rw [A.solveCompactMemo_eq k w,A.solveBounded_empty_iff k]

structure CompactRawStats where
  feasible : Bool
  nodes : ℕ
  cachedFailures : ℕ
  queries : ℕ
  depthTests : ℕ
  setTests : ℕ
  oldTailBallPositions : ℕ

/-- The former number of ball positions is a logical key-size measure,
    not a heap profiler; shared suffixes can contribute more than once. -/
def RawInput.compactStats (A : RawInput) (k : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) : CompactRawStats :=
  if 0<A.names.size then
    let rows := descendingRows (arcBool A.arcs) k
    let S := meteredCompact (availableCut weights) rows rows.length Finset.univ []
    ⟨S.run.answer.isSome,S.run.nodes,S.run.cache.length,S.queries,
      S.depthTests,S.setTests,depthMass S.run.cache*A.names.size⟩
  else ⟨true,0,0,0,0,0,0⟩

theorem RawInput.compactStats_compare (A : RawInput) (k : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) :
    let S := A.compactStats k weights
    (S.feasible,S.nodes,S.cachedFailures)=A.memoMeter k weights := by
  by_cases N : 0<A.names.size
  · let rows := descendingRows (arcBool A.arcs) k
    let cut := availableCut weights
    have Q : (meteredCompact cut rows rows.length Finset.univ []).run=
        packResult (residualMemo cut rows Finset.univ []) :=
      (meteredCompact_projection _ _ _ _ _).trans (compactMemoRoot_reference _ _ _)
    simp only [RawInput.compactStats,RawInput.memoMeter,if_pos N]
    let S := meteredCompact cut rows rows.length Finset.univ []
    let R := residualMemo cut rows Finset.univ []
    change (S.run.answer.isSome,S.run.nodes,S.run.cache.length)
      = (R.answer.isSome,R.nodes,R.cache.length)
    have P : S.run=packResult R := Q
    rw [P]
    simp [packResult,packCache]
  · simp [RawInput.compactStats,RawInput.memoMeter,N]

theorem RawInput.compactStats_bounds (A : RawInput) (k : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) :
    let S := A.compactStats k weights
    S.setTests≤S.depthTests ∧ S.queries≤S.nodes ∧ S.depthTests≤S.queries*(k*2^A.names.size) ∧
      S.cachedFailures≤k*2^A.names.size := by
  by_cases N : 0<A.names.size
  · let rows := descendingRows (arcBool A.arcs) k
    let cut := availableCut weights
    let M := meteredCompact cut rows rows.length Finset.univ []
    have L : rows.length=k := by
      dsimp [rows]
      induction k with
      | zero => rfl
      | succ k I => simp [descendingRows,I]
    have T : M.run=compactMemoRoot cut rows Finset.univ :=
      meteredCompact_projection _ _ _ _ _
    have ⟨P,Q⟩ := meteredCompact_bounds cut rows rows.length Finset.univ []
    have V : M.depthTests≤M.queries*(rows.length*2^A.names.size) :=
      meteredCompactRoot_work cut rows Finset.univ
    have B : M.run.cache.length≤rows.length*2^A.names.size := by
      rw [T]
      exact compactMemoRoot_space _ _ _
    simp only [RawInput.compactStats,if_pos N]
    change M.setTests≤M.depthTests ∧ M.queries≤M.run.nodes ∧
      M.depthTests≤M.queries*(k*2^A.names.size) ∧
      M.run.cache.length≤k*2^A.names.size
    have V' : M.depthTests≤M.queries*(k*2^A.names.size) := by rwa [L] at V
    exact ⟨P,Q,V',by simpa only [L] using B⟩
  · simp [RawInput.compactStats,N]

theorem RawInput.compactStats_payload (A : RawInput) (k : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) (N : 0<A.names.size) :
    (A.compactStats k weights).oldTailBallPositions=
      referencedBallSlots ((residualMemo (availableCut weights)
        (descendingRows (arcBool A.arcs) k) Finset.univ []).cache) := by
  let rows := descendingRows (arcBool A.arcs) k
  let cut := availableCut weights
  let old := residualMemo cut rows Finset.univ []
  have V := compactMemo_reference cut rows rows (by exact ⟨[],rfl⟩) Finset.univ [] (by simp [ScopedCache])
  have R : (meteredCompact cut rows rows.length Finset.univ []).run=packResult old :=
    (meteredCompact_projection _ _ _ _ _).trans V.1
  have P := referencedBallSlots_eq (arcBool A.arcs) k old.cache V.2
  simp only [RawInput.compactStats,if_pos N]
  change depthMass (meteredCompact cut rows rows.length Finset.univ []).run.cache*A.names.size
    = referencedBallSlots old.cache
  rw [R,P]
  rfl

#print axioms RawInput.solveCompactMemo_eq
#print axioms RawInput.compactStats_compare
#print axioms RawInput.compactStats_bounds
#print axioms RawInput.compactStats_payload
end BurningVerified.Named
