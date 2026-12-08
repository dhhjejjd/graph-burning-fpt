import CertifiedProjectionDecision
import IntegerProjectionDecisionSmoke

open BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Transport
set_option maxHeartbeats 0

def smoke : IO Unit := do
  let H := IntegerProjectionDecisionSmoke.point (-1)
  let Z := IntegerProjectionDecisionSmoke.point (-2)
  match certifiedProjection H (![1] : Fin H.width→ℤ) with
  | .integerEmpty b c =>
    unless b==0 && checkNumbered H c do throw (IO.userError "unverified split")
  | _ => throw (IO.userError "integer-empty branch not selected")
  match certifiedProjection H (![2] : Fin H.width→ℤ) with
  | .levels l r => unless l==1 && r==1 do throw (IO.userError "wrong integer level")
  | _ => throw (IO.userError "interval branch not selected")
  match certifiedProjection Z (![1] : Fin Z.width→ℤ) with
  | .rationalEmpty c => unless checkNumbered Z c do throw (IO.userError "unverified Farkas certificate")
  | _ => throw (IO.userError "rational-empty branch not selected")
  IO.println "Farkas, integer split, and nonempty scalar interval all verified"

#eval smoke
