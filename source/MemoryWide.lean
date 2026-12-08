import CompactCapRaw
import CappedWide

namespace BurningVerified.Named
open Lean

/-- Only the wide seed uses the entry-limited cache. This is not the node
    quota from CappedWide; a full cache doesn't interrupt the search. -/
def memoryWideStart (A : RawInput) (cap : ℕ) : AdaptiveStart :=
  let init := AdaptiveUpper.names ((directIndices A).map (fun i => A.names[i]))
  if 4<A.names.size then
    match A.solveCompactCapped 4 cap none with
    | some xs => ⟨0,4,.names xs,.tiny,1⟩
    | none => ⟨5,A.names.size,init,.four,1⟩
  else ⟨0,A.names.size,init,.tiny,0⟩

theorem memoryWideStart_eq (A : RawInput) (cap : ℕ) :
    memoryWideStart A cap=wideStart A := by
  unfold memoryWideStart wideStart
  rw [A.solveCompactCapped_eq 4 cap none,A.solvePruned_eq 4]
  rfl

def optimizeMemoryWide (A : RawInput) (cap : ℕ) : Except String AdaptiveResult :=
  optimizeFromStart A (memoryWideStart A cap)

theorem optimizeMemoryWide_eq (A : RawInput) (cap : ℕ) :
    optimizeMemoryWide A cap=optimizeWide A := by
  rw [optimizeMemoryWide,memoryWideStart_eq,optimizeFromStart_wide]

def optimizeMemoryWideJson (A : RawInput) (cap : ℕ) : Except String Json :=
  (optimizeMemoryWide A cap).map fun R => writeAdaptive R.certificate

theorem optimizeMemoryWideJson_eq (A : RawInput) (cap : ℕ) :
    optimizeMemoryWideJson A cap=optimizeWideJson A := by
  rw [optimizeMemoryWideJson,optimizeMemoryWide_eq,optimizeWideJson]

theorem optimizeMemoryWideJson_certified (A : RawInput) (cap : ℕ) :
    ∃ J, ∃ (W : Sigma (CompactOptimalChecked A)),
      optimizeMemoryWideJson A cap=.ok J ∧ verify34 A J=.ok W ∧ W.1=A.burningNumber := by
  rw [optimizeMemoryWideJson_eq]
  exact optimizeWideJson_certified A

#print axioms memoryWideStart_eq
#print axioms optimizeMemoryWideJson_eq
#print axioms optimizeMemoryWideJson_certified
end BurningVerified.Named
