import AdaptiveOptimal

open Lean BurningVerified Named

/-- Interface-only diagnostic: reify a supplied model using the exact same
    mixed upper branch used by the optimizer. Does not search for a model. -/
def main : List String → IO UInt32
  | [raw,model] => do
    let g ← IO.FS.readFile raw
    let m ← IO.FS.readFile model
    let result := do
      let A ← readRawText g
      let J ← Json.parse m
      let M ← Symbolic.Compact.IO.parseCertificate J
      if H : 0<A.names.size then
        let U := AdaptiveUpper.model M
        let xs ← U.reify A H 3
        let D : AdaptiveData := ⟨3,xs,.tiny⟩
        let _ ← checkAdaptive A D
        pure (writeAdaptive D)
      else throw "empty graph has no positive model"
    match result with
    | .ok j => IO.println j.compress; pure 0
    | .error s => IO.eprintln s; pure 1
  | _ => pure 2
