import RefuteBoxIO

open Lean BurningVerified Symbolic Symbolic.Refute Named

def showCheck (yes : Bool) : IO UInt32 :=
  if yes then do
    IO.println "ACCEPTED"
    pure 0
  else do
    IO.eprintln "REJECTED: no conclusion about feasibility"
    pure 1

def reportMatrices (a : Except String (List Numbered)) : IO UInt32 :=
  match a with
  | .ok mats => do
    IO.println (Json.arr (mats.toArray.map Compact.IO.toJsonMatrix)).compress
    pure 0
  | .error msg => do
    IO.eprintln msg
    pure 1

def main : List String → IO UInt32
  | ["no",d,r,c] => do
    let some depth := d.toNat? | IO.eprintln "expected a depth limit"; pure 2
    showCheck (checkNoBurnText (← IO.FS.readFile r) (← IO.FS.readFile c) depth)
  | ["optimal",d,r,s,c] => do
    let some depth := d.toNat? | IO.eprintln "expected a depth limit"; pure 2
    showCheck (checkOptimalText (← IO.FS.readFile r) (← IO.FS.readFile s)
      (← IO.FS.readFile c) depth)
  | ["box-no",d,r,c] => do
    let some depth := d.toNat? | IO.eprintln "expected a depth limit"; pure 2
    showCheck (checkNoBurnBoxText (← IO.FS.readFile r) (← IO.FS.readFile c) depth)
  | ["box-optimal",d,r,s,c] => do
    let some depth := d.toNat? | IO.eprintln "expected a depth limit"; pure 2
    showCheck (checkOptimalBoxText (← IO.FS.readFile r) (← IO.FS.readFile s)
      (← IO.FS.readFile c) depth)
  | ["box-matrices",r] => do
    match readRawText (← IO.FS.readFile r) with
    | .ok A => reportMatrices (boxedAt A A.m)
    | _ => showCheck false
  | ["box-lower",r,s] => do
    match readRawText (← IO.FS.readFile r),Json.parse (← IO.FS.readFile s) >>= parseNames with
    | .ok A,.ok ns => reportMatrices (lowerBoxed A ns)
    | _,_ => showCheck false
  | ["matrix",d,m,c] => do
    let some depth := d.toNat? | IO.eprintln "expected a depth limit"; pure 2
    match Json.parse (← IO.FS.readFile m) >>= readMatrix,
        Json.parse (← IO.FS.readFile c) >>= readProof depth with
    | .ok A,.ok p => showCheck (checkNumbered A p)
    | _,_ => showCheck false
  | ["lower",r,s] => do
    match readRawText (← IO.FS.readFile r),Json.parse (← IO.FS.readFile s) >>= parseNames with
    | .ok A,.ok ns =>
      match lowerSystems A ns with
      | .ok mats =>
        IO.println (Json.arr (mats.toArray.map Compact.IO.toJsonMatrix)).compress
        pure 0
      | .error msg =>
        IO.eprintln msg
        pure 1
    | _,_ => showCheck false
  | _ => do
    IO.eprintln "usage: refute no DEPTH RAW BUNDLE | optimal DEPTH RAW FIRING BUNDLE | lower RAW FIRING | matrix DEPTH MATRIX PROOF | box-matrices RAW | box-lower RAW FIRING | box-no DEPTH RAW BUNDLE | box-optimal DEPTH RAW FIRING BUNDLE"
    pure 2
