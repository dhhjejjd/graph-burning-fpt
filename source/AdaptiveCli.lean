import AdaptiveAudit
import AdaptiveOptimize
import SkewTriangle

open Lean BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Fourier Symbolic.Refute.Transport
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def readFrom (file : String) (parser : Json→Except String α) : IO (Except String α) := do
  pure (Json.parse (← IO.FS.readFile file) >>= parser)

def answer (b : Bool) : IO UInt32 := do
  IO.println (if b then "ACCEPTED" else "REJECTED")
  pure (if b then 0 else 1)

def showResult (value : Except String Json) : IO UInt32 :=
  match value with
  | .error e => do IO.eprintln e; pure 2
  | .ok j => do IO.println j.compress; pure 0

def ratJson (q : ℚ) : Json := Json.arr #[toJson q.num,toJson q.den]

def inspectAdaptive (A : Numbered) : Except String Json :=
  if !scopeCheck A.width A.rows then .error "invalid variable indices"
  else match A.width with
  | 0 => .ok (Json.mkObj [("normal",Json.arr #[]),("score",Json.null)])
  | n+1 =>
    let a := adaptive n A.rows
    let B := normalBand A.rows a
    .ok (Json.mkObj [("normal",toJson (List.ofFn a)),("rationalEmpty",toJson B.empty),
      ("lower", (B.lower.map ratJson).getD Json.null),("upper",(B.upper.map ratJson).getD Json.null),
      ("levels", (B.finiteLevels.map (fun (l,u)=>Json.arr #[toJson l,toJson u])).getD Json.null),
      ("score",(bandScore B).map (fun s=>Json.arr #[toJson s.1,ratJson s.2]) |>.getD Json.null)])

def main : List String→IO UInt32
  | ["optimize",raw] => do
    showResult (Named.adaptiveOptimizeText (← IO.FS.readFile raw))
  | ["verify-optimum",raw,result] => do
    answer (Named.checkFastOptText (← IO.FS.readFile raw) (← IO.FS.readFile result))
  | ["graph-lower",raw,budget] => do
    let some k := budget.toNat? | pure 2
    let raw ← IO.FS.readFile raw
    showResult (do
      let A ← Named.readRawText raw
      let ps ← ReplayJson.fromOpt "graph has no refutation at this budget"
        (Named.synthesizeAdaptiveLower A k)
      return Json.arr (ps.toArray.map proofJson))
  | ["choose",matrix] => do
    let A ← readFrom matrix readMatrix
    showResult (A >>= inspectAdaptive)
  | ["tight",matrix] => do
    let A ← readFrom matrix readMatrix
    showResult (do
      let a ← A
      if !scopeCheck a.width a.rows then throw "invalid variable indices"
      else return Compact.IO.toJsonMatrix ⟨a.width,tightRows a⟩)
  | ["adaptive",matrix] => do
    let A ← readFrom matrix readMatrix
    showResult (do return proofJson (← ReplayJson.fromOpt "no checked dimensional proof"
      (fastAdaptiveProof (← A))))
  | ["supplied",matrix,request] => do
    let m ← IO.FS.readFile matrix
    let r ← IO.FS.readFile request
    showResult ((ReplayJson.fromOpt "no checked short proposal" (certifyBandText m r)).map proofJson)
  | ["verify",matrix,proof,depth] => do
    let some d := depth.toNat? | pure 2
    let A ← readFrom matrix readMatrix
    let P ← readFrom proof (readProof d)
    match A,P with
    | .ok a,.ok p => answer (checkNumbered a p)
    | _,_ => answer false
  | _ => do
    IO.eprintln "optimize raw; verify-optimum raw result; graph-lower raw k; choose|tight|adaptive matrix; supplied matrix request; verify matrix proof depth"
    pure 2
