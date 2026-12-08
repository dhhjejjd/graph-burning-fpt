import RunEndToEnd

open Lean BurningVerified HistoryIO BurningOrdinary.Batch

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check",graphFile,certFile] =>
    let g ← IO.FS.readFile graphFile
    let a ← IO.FS.readFile certFile
    let result : Except String Unit := do
      let P ← Symbolic.Compact.IO.parseInputText g
      let C ← Json.parse a
      let _ ← verifyRunDoc P C
      pure ()
    match result with
    | .ok _ => IO.println "ACCEPTED"; pure 0
    | .error e => IO.eprintln e; pure 1
  | ["point",graphFile,modelFile,edge,position] =>
    let g ← IO.FS.readFile graphFile
    let a ← IO.FS.readFile modelFile
    let result : Except String Json := do
      let P ← Symbolic.Compact.IO.parseInputText g
      let M ← Symbolic.Compact.IO.parseCertText a
      let e ← ReplayJson.fromOpt "expected a nonnegative corridor number" edge.toNat?
      let x ← ReplayJson.fromOpt "expected a nonnegative corridor position" position.toNat?
      let W ← prepareRunModel P M
      if E : e<P.c then
        match W.pointQuery ⟨e,E⟩ x with
        | some (q,v) => pure (Json.mkObj [("radius",toJson q),("center",toJson (wireVertex P.net v))])
        | none => throw "position is not in the ordinary uncovered interval"
      else throw "invalid corridor number"
    match result with
    | .ok j => IO.println j.compress; pure 0
    | .error e => IO.eprintln e; pure 1
  | [mode,graphFile,modelFile] | [mode,graphFile,modelFile,_] =>
    let g ← IO.FS.readFile graphFile
    let a ← IO.FS.readFile modelFile
    let result : Except String Json := do
      let P ← Symbolic.Compact.IO.parseInputText g
      let M ← Symbolic.Compact.IO.parseCertText a
      match mode,args[3]? with
      | "plan",none => pure (writeRunDoc (← prepareRunModel P M))
      | "center",some num =>
        let q ← ReplayJson.fromOpt "expected a nonnegative radius" num.toNat?
        if q≥P.m then throw "radius outside the budget"
        let W ← prepareRunModel P M
        pure (toJson (wireVertex P.net (W.center q)))
      | "fire",some num =>
        let lim ← ReplayJson.fromOpt "expected a nonnegative vertex limit" num.toNat?
        pure (wireSeq P.net (← expandRunModel P M lim))
      | _,_ => throw "usage: plan GRAPH MODEL | center GRAPH MODEL RADIUS | fire GRAPH MODEL LIMIT"
    match result with
    | .ok j => IO.println j.compress; pure 0
    | .error e => IO.eprintln e; pure 1
  | _ => IO.eprintln "usage: plan GRAPH MODEL | center GRAPH MODEL RADIUS | fire GRAPH MODEL LIMIT"; pure 2
