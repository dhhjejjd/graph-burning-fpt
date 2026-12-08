import IntegerProjectionDecision
open BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Transport
set_option maxHeartbeats 0

namespace IntegerProjectionDecisionSmoke

def point (rhs : ℤ) : Numbered := ⟨1,
  [denseRow (![2] : Fin 1 → ℤ) 1,
   denseRow (![-2] : Fin 1 → ℤ) rhs]⟩

def run : IO Unit := do
  unless integerProjectionDecision (point (-1)).rows (![1] : QVec 1) == some none do
    throw (IO.userError "nonintegral scalar coordinate accepted")
  unless integerProjectionDecision (point (-1)).rows (![2] : QVec 1) == some (some (1,1)) do
    throw (IO.userError "integer objective level missing")
  unless integerProjectionDecision (point (-2)).rows (![1] : QVec 1) == none do
    throw (IO.userError "infeasible rational system accepted")
  IO.println "verified all three integer projection decision branches"

end IntegerProjectionDecisionSmoke

def main : IO Unit := IntegerProjectionDecisionSmoke.run
