import PlanarProposer
import PlanarGeometry
import PlanarOptimize

open Lean BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Fourier Symbolic.Refute.Transport
open Symbolic.Refute.Planar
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

def ratJ (x : ℚ) : Json := Json.arr #[toJson x.num,toJson x.den]

def answerJson (a : Planar.Answer) : Json :=
  match a with
  | .inl xs => Json.mkObj [("model",toJson xs)]
  | .inr p => Json.mkObj [("certificate",proofJson p)]

def inspect (A : Numbered) : Except String Json := do
  if A.width≠2 || !scopeCheck A.width A.rows then throw "requires a well-scoped two-column matrix"
  let ps := vertices (A.rows.map rowData)
  let (c,m) ← ReplayJson.fromOpt "no vertex proposal" (chooseFromPolygon ps)
  let D := normalBand A.rows (vectorAt c)
  return Json.mkObj [("normal",toJson [c.1,c.2]),("modelProposal",toJson m),
    ("vertexCount",toJson ps.length),
    ("lo", (D.lower.map ratJ).getD Json.null),("hi",(D.upper.map ratJ).getD Json.null),
    ("levels",(D.finiteLevels.map (fun (l,u)=>Json.arr #[toJson l,toJson u])).getD Json.null)]

def main : List String→IO UInt32
  | ["optimize",raw] => do
    showResult (Named.planarOptimizeText (← IO.FS.readFile raw))
  | ["verify-optimum",raw,result] => do
    answer (Named.checkFastOptText (← IO.FS.readFile raw) (← IO.FS.readFile result))
  | ["graph-lower",raw,budget] => do
    let some k := budget.toNat? | pure 2
    let raw ← IO.FS.readFile raw
    showResult (do
      let A ← Named.readRawText raw
      let ps ← ReplayJson.fromOpt "graph has no refutation at this budget"
        (Named.synthesizePlanarLower A k)
      return Json.arr (ps.toArray.map proofJson))
  | ["supplied",matrix,u,v] => do
    let some u := u.toInt? | pure 2
    let some v := v.toInt? | pure 2
    let A ← readFrom matrix readMatrix
    showResult (do
      let A ← A
      if A.width≠2 then throw "requires two columns"
      let p ← ReplayJson.fromOpt "not certified or exceeds 14 levels"
        (planarWithDirection (vectorAt (u,v)) A.rows)
      return answerJson (.inr p))
  | ["solve",matrix] => do
    let A ← readFrom matrix readMatrix
    showResult (do return answerJson (← ReplayJson.fromOpt "no checked planar result" (solvePlanar (← A))))
  | ["choose",matrix] => do
    let A ← readFrom matrix readMatrix
    showResult (A >>= inspect)
  | ["verify",matrix,result,depth] => do
    let some k := depth.toNat? | pure 2
    let A ← readFrom matrix readMatrix
    let R ← readFrom result (fun J=>do
      match J.getObjVal? "model" with
      | .ok a => return (Sum.inl (← (← a.getArr?).toList.mapM Json.getInt?) : Planar.Answer)
      | .error _ => return .inr (← readProof k (← J.getObjVal? "certificate")))
    match A,R with
    | .ok a,.ok r => answer (tagChecked a r)
    | _,_ => answer false
  | _ => do
    IO.eprintln "solve matrix; choose matrix; supplied matrix a b; verify matrix result proofDepth; optimize raw; verify-optimum raw result; graph-lower raw budget"
    pure 2
