import ResidualMemo
import NamedVolume

namespace BurningVerified.Named
open Volume HistoryEngine

def RawInput.solvePrunedWith (A : RawInput) (k : ℕ) (cut : ResidualCut A.names.size) :
    Option (List String) :=
  if H : 0<A.names.size then
    let edge := arcBool A.arcs
    (residualPrunedFast cut (descendingRows edge k) Finset.univ).map fun xs =>
      let f := run (List.finRange A.names.size) edge k (listedPlan ⟨0,H⟩ xs)
      (schedule f).map (fun c => A.names[c])
  else some []

theorem RawInput.solvePrunedWith_eq (A : RawInput) (k : ℕ) (cut : ResidualCut A.names.size)
    (P : SafeCut cut) : A.solvePrunedWith k cut=A.solveBounded k := by
  by_cases H : 0<A.names.size
  · simp [RawInput.solvePrunedWith,RawInput.solveBounded,H,residualPrunedFast_eq cut P]
  · simp [RawInput.solvePrunedWith,RawInput.solveBounded,H]

def RawInput.solvePruned (A : RawInput) (k : ℕ) : Option (List String) :=
  A.solvePrunedWith k cardinalCut

theorem RawInput.solvePruned_eq (A : RawInput) (k : ℕ) : A.solvePruned k=A.solveBounded k :=
  A.solvePrunedWith_eq k cardinalCut cardinalCut_safe

theorem RawInput.solvePruned_checked (A : RawInput) (k : ℕ) (xs : List String)
    (H : A.solvePruned k=some xs) : (withBudget A k).checkNames xs=true :=
  A.solveBounded_checked k xs ((A.solvePruned_eq k).symm.trans H)

theorem RawInput.solvePruned_empty_iff (A : RawInput) (k : ℕ) :
    A.solvePruned k=none ↔ ¬burns A k := by
  rw [A.solvePruned_eq k,A.solveBounded_empty_iff k]

def availableCut {n : ℕ} (weights : Option (Fin n → ℕ)) : ResidualCut n :=
  match weights with
  | none => cardinalCut
  | some w => bothCuts w

theorem availableCut_safe {n : ℕ} (weights : Option (Fin n → ℕ)) :
    SafeCut (availableCut weights) := by
  cases weights with
  | none => exact cardinalCut_safe
  | some w => exact bothCuts_safe w

def RawInput.prunedMeter (A : RawInput) (k : ℕ) (weights : Option (Fin A.names.size → ℕ)) :
    Bool × ℕ :=
  if 0<A.names.size then
    let R := residualPruned (availableCut weights) (descendingRows (arcBool A.arcs) k) Finset.univ
    (R.1.isSome,R.2)
  else (true,0)

def RawInput.memoMeter (A : RawInput) (k : ℕ) (weights : Option (Fin A.names.size → ℕ)) :
    Bool × ℕ × ℕ :=
  if 0<A.names.size then
    let R := residualMemo (availableCut weights) (descendingRows (arcBool A.arcs) k) Finset.univ []
    (R.answer.isSome,R.nodes,R.cache.length)
  else (true,0,0)

theorem RawInput.prunedMeter_compare (A : RawInput) (k : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) :
    (A.prunedMeter k weights).1=(A.boundedMeasured k).1 ∧
      (A.prunedMeter k weights).2≤(A.boundedMeasured k).2 := by
  by_cases B : 0<A.names.size
  · simp only [RawInput.prunedMeter,RawInput.boundedMeasured,if_pos B]
    obtain ⟨P,Q⟩ := residualPruned_compare (availableCut weights) (availableCut_safe weights)
      (descendingRows (arcBool A.arcs) k) Finset.univ
    exact ⟨congrArg Option.isSome P,Q⟩
  · simp [RawInput.prunedMeter,RawInput.boundedMeasured,B]

theorem RawInput.prunedMeter_weighted (A : RawInput) (k : ℕ) (w : Fin A.names.size → ℕ) :
    (A.prunedMeter k (some w)).2≤(A.prunedMeter k none).2 := by
  by_cases B : 0<A.names.size
  · simp only [RawInput.prunedMeter,if_pos B]
    exact residualPruned_stronger cardinalCut (bothCuts w) cardinalCut_safe (bothCuts_safe w)
      (fun rows U H => by simp [bothCuts,H]) _ _
  · simp [RawInput.prunedMeter,B]

theorem RawInput.memoMeter_compare (A : RawInput) (k : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) :
    (A.memoMeter k weights).1=(A.prunedMeter k weights).1 ∧
      (A.memoMeter k weights).2.1≤(A.prunedMeter k weights).2 := by
  by_cases H : 0<A.names.size
  · simp only [RawInput.memoMeter,RawInput.prunedMeter,if_pos H]
    obtain ⟨P,Q,_⟩ := residualMemo_compare _ (availableCut_safe weights)
      (descendingRows (arcBool A.arcs) k) Finset.univ [] (by simp [CacheOK])
    exact ⟨congrArg Option.isSome P,Q⟩
  · simp [RawInput.memoMeter,RawInput.prunedMeter,H]

#print axioms RawInput.solvePruned_eq
#print axioms RawInput.prunedMeter_compare
#print axioms RawInput.prunedMeter_weighted
#print axioms RawInput.memoMeter_compare
end BurningVerified.Named
