import RefuteCodec

open Lean BurningVerified Symbolic Symbolic.Refute Named

def err (msg : String) : IO UInt32 := do IO.eprintln msg; pure 1
def report (J : Json) : IO UInt32 := do IO.println J.compress; pure 0

def main : List String → IO UInt32
  | ["matrix",bound,path] => do
    let some B := bound.toNat? | err "nonnegative radius of box required"
    match Json.parse (← IO.FS.readFile path) >>= readMatrix with
    | .error msg => err msg
    | .ok A =>
      if A.rows.all (fun r => r.terms.all (fun t => decide (t.1<A.width))) then
        report (answerJson (solveBox A (fun _ => B)))
      else err "column outside declared matrix"
  | ["decide",path] => do
    match readRawText (← IO.FS.readFile path) with
    | .error msg => err msg
    | .ok A =>
      if H : 0<A.names.size then
        match solveNamed A H with
        | .inl M => report (feasibleJson M)
        | .inr ps => report (Json.mkObj (("kind",toJson "refutation")::bundleFields ps))
      else report (Json.mkObj [("kind",toJson "empty-graph"),("firing",namesJson [])])
  | ["optimal",path] => do
    match readRawText (← IO.FS.readFile path) with
    | .error msg => err msg
    | .ok A =>
      match optimizeJson A with
      | .error msg => err msg
      | .ok J => report J
  | ["verify",raw,result] => do
    if checkOptimalResultText (← IO.FS.readFile raw) (← IO.FS.readFile result) then
      IO.println "ACCEPTED"
      pure 0
    else err "REJECTED: no conclusion about optimality"
  | _ => err "usage: exact matrix BOX_RADIUS MATRIX | decide RAW | optimal RAW | verify RAW RESULT; finite enumeration can be enormous"
