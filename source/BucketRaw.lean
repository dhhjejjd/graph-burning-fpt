import BucketSpace
import MemoryWide

namespace BurningVerified.Named
open Lean Volume HistoryEngine

def RawInput.solveBucket (A : RawInput) (k cap : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) : Option (List String) :=
  if H : 0<A.names.size then
    let edge := arcBool A.arcs
    (bucketRoot (availableCut weights) cap (descendingRows edge k) Finset.univ).answer.map fun xs =>
      let f := run (List.finRange A.names.size) edge k (listedPlan ⟨0,H⟩ xs)
      (schedule f).map (fun c => A.names[c])
  else some []

theorem RawInput.solveBucket_eq (A : RawInput) (k cap : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) :
    A.solveBucket k cap weights=A.solveCompactCapped k cap weights := by
  by_cases H : 0<A.names.size
  · simp [RawInput.solveBucket,RawInput.solveCompactCapped,H,
      (bucketRoot_reference (availableCut weights) cap (descendingRows (arcBool A.arcs) k) Finset.univ).1]
  · simp [RawInput.solveBucket,RawInput.solveCompactCapped,H]

theorem RawInput.solveBucket_exact (A : RawInput) (k cap : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) :
    A.solveBucket k cap weights=A.solveBounded k :=
  (A.solveBucket_eq k cap weights).trans (A.solveCompactCapped_eq k cap weights)

theorem RawInput.solveBucket_checked (A : RawInput) (k cap : ℕ)
    (w : Option (Fin A.names.size → ℕ)) (xs : List String)
    (E : A.solveBucket k cap w=some xs) : (withBudget A k).checkNames xs=true :=
  A.solveBounded_checked k xs ((A.solveBucket_exact k cap w).symm.trans E)

theorem RawInput.solveBucket_empty_iff (A : RawInput) (k cap : ℕ)
    (w : Option (Fin A.names.size → ℕ)) : A.solveBucket k cap w=none ↔ ¬burns A k := by
  rw [A.solveBucket_exact k cap w,A.solveBounded_empty_iff k]

structure BucketStats where
  feasible : Bool
  nodes : ℕ
  cachedFailures : ℕ
  queries : ℕ
  setTests : ℕ
  candidateTests : ℕ

def RawInput.bucketStats (A : RawInput) (k cap : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) (flat : Bool) : BucketStats :=
  if A.names.size=0 then ⟨true,0,0,0,0,0⟩ else
    let rows := descendingRows (arcBool A.arcs) k
    let cut := availableCut weights
    if flat then
      let S := probeSearch (flatProbeOps cap) cut rows rows.length Finset.univ []
      ⟨S.answer.isSome,S.nodes,S.cache.length,S.queries,S.setTests,S.candidateTests⟩
    else
      let R := bucketRoot cut cap rows Finset.univ
      ⟨R.answer.isSome,R.nodes,R.cache.count,R.queries,R.setTests,R.candidateTests⟩

theorem RawInput.bucketStats_compare (A : RawInput) (k cap : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) :
    let R := A.bucketStats k cap weights false
    let S := A.bucketStats k cap weights true
    R.feasible=S.feasible ∧ R.nodes=S.nodes ∧ R.cachedFailures=S.cachedFailures ∧
      R.queries=S.queries ∧ R.setTests=S.setTests ∧ R.candidateTests=R.setTests ∧
      R.candidateTests≤S.candidateTests := by
  by_cases E : A.names.size=0
  · simp [RawInput.bucketStats,E]
  · let rows := descendingRows (arcBool A.arcs) k
    let cut := availableCut weights
    have ⟨P,N,C,Q,T,W⟩ := bucketRoot_exact cut cap rows Finset.univ
    have M := bucketCandidates_eq cut cap rows rows.length Finset.univ (DepthBucket.empty _ rows.length)
    simp only [RawInput.bucketStats,E,if_false,if_true]
    exact ⟨congrArg Option.isSome P,N,C.2.1,Q,T,M,W⟩

def bucketWideStart (A : RawInput) (cap : ℕ) : AdaptiveStart :=
  let init := AdaptiveUpper.names ((directIndices A).map (fun i => A.names[i]))
  if 4<A.names.size then
    match A.solveBucket 4 cap none with
    | some xs => ⟨0,4,.names xs,.tiny,1⟩
    | none => ⟨5,A.names.size,init,.four,1⟩
  else ⟨0,A.names.size,init,.tiny,0⟩

theorem bucketWideStart_eq (A : RawInput) (cap : ℕ) :
    bucketWideStart A cap=memoryWideStart A cap := by
  unfold bucketWideStart memoryWideStart
  rw [A.solveBucket_eq 4 cap none]
  rfl

def optimizeBucketWideJson (A : RawInput) (cap : ℕ) : Except String Json :=
  (optimizeFromStart A (bucketWideStart A cap)).map fun R => writeAdaptive R.certificate

theorem optimizeBucketWideJson_eq (A : RawInput) (cap : ℕ) :
    optimizeBucketWideJson A cap=optimizeMemoryWideJson A cap := by
  rw [optimizeBucketWideJson,bucketWideStart_eq]
  rfl

theorem optimizeBucketWideJson_certified (A : RawInput) (cap : ℕ) :
    ∃ J, ∃ (W : Sigma (CompactOptimalChecked A)),
      optimizeBucketWideJson A cap=.ok J ∧ verify34 A J=.ok W ∧ W.1=A.burningNumber := by
  rw [optimizeBucketWideJson_eq]
  exact optimizeMemoryWideJson_certified A cap

#print axioms RawInput.solveBucket_exact
#print axioms RawInput.solveBucket_checked
#print axioms RawInput.solveBucket_empty_iff
#print axioms RawInput.bucketStats_compare
#print axioms optimizeBucketWideJson_eq
#print axioms optimizeBucketWideJson_certified
end BurningVerified.Named
