import OddChecked

namespace BurningPartition.GuardSmoke

def main : IO UInt32 := do
  let badHole := checkedOdd ({100} : Finset ℕ) 100 0 (fun _ => 512)
  let belowCutoff := checkedOdd (∅ : Finset ℕ) 100 0 (fun _ => 1)
  let beyondTotal := checkedOdd (∅ : Finset ℕ) 100 0 (fun _ => 10001)
  let feasible := checkedOdd ({0,2,17} : Finset ℕ) 3200 1 (fun _ => 4194310)
  if badHole.isNone && belowCutoff.isNone && beyondTotal.isNone && feasible.isSome then
    IO.println "Odd scope checks: out-of-range hole, low demand, and excessive total rejected; valid two-target input constructed."
    pure 0
  else
    IO.eprintln "Odd scope guard regression failed."
    pure 1
end BurningPartition.GuardSmoke

def main := BurningPartition.GuardSmoke.main
