import FastMatrixBisect

open Lean BurningVerified Symbolic FastMatrix Named FastRecovery

def fastResult (b : Bool) : IO UInt32 := do
  IO.println (if b then "ACCEPTED" else "REJECTED")
  pure (if b then 0 else 1)

def main : List String → IO UInt32
  | ["optimize",raw] => do
    match readRawText (← IO.FS.readFile raw) with
    | .ok A =>
      match fastOptimize A with
      | .ok W => IO.println W.json.compress; pure 0
      | .error e => IO.eprintln e; pure 2
    | .error e => IO.eprintln e; pure 2
  | ["bisect",raw] => do
    match readRawText (← IO.FS.readFile raw) with
    | .ok A =>
      match fastOptimizeBin A with
      | .ok W => IO.println W.json.compress; pure 0
      | .error e => IO.eprintln e; pure 2
    | .error e => IO.eprintln e; pure 2
  | ["verify",raw,opt] => do
    fastResult (checkFastOptText (← IO.FS.readFile raw) (← IO.FS.readFile opt))
  | ["lower",raw] => do
    match readRawText (← IO.FS.readFile raw) with
    | .ok A =>
      let data := if H : 0<A.names.size then
        if A.m=0 then [] else matrices (A.compactAuto H).net (A.m-1)
        else []
      IO.println (Json.arr (data.toArray.map Compact.IO.toJsonMatrix)).compress
      pure 0
    | .error e => IO.eprintln e; pure 2
  | ["prove-lower",raw] => do
    match readRawText (← IO.FS.readFile raw) with
    | .ok A =>
      let result := if A.m=0 then some [] else makeFastRefute A (A.m-1)
      match result with
      | some ps => IO.println (Json.mkObj (Refute.bundleFields ps)).compress; pure 0
      | none => IO.eprintln "A legal solution exists below the claimed optimum"; pure 1
    | .error e => IO.eprintln e; pure 2
  | ["projection",raw,doc] => do
    match readRawText (← IO.FS.readFile raw),Json.parse (← IO.FS.readFile doc) with
    | .ok A,.ok J =>
      if H : 0<A.names.size then
        match fastRawProjectionPlan (A.compress H) J with
        | .ok W => IO.println W.compress; pure 0
        | .error e => IO.eprintln e; pure 2
      else pure 2
    | _,_ => pure 2
  | ["optimal",raw,doc,bundle,depth] => do
    let some d := depth.toNat? | pure 2
    fastResult (verifyFastOptimumText (← IO.FS.readFile raw) (← IO.FS.readFile doc)
      (← IO.FS.readFile bundle) d)
  | _ => do IO.eprintln "usage: optimize RAW | bisect RAW | verify RAW OPTIMUM | lower RAW | prove-lower RAW | projection RAW SPECIALS | optimal RAW PLAN BUNDLE DEPTH"; pure 2
