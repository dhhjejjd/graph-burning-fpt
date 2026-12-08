import SpatialOptimize
import DirectBranchCut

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

def vector3 (x y z : ℤ) (i : Fin 3) : ℤ := if i.val=0 then x else if i.val=1 then y else z

def direction3 (x y z : String) : Except String (Fin 3→ℤ) := do
  return vector3 (← ReplayJson.fromOpt "invalid direction coefficient" x.toInt?)
    (← ReplayJson.fromOpt "invalid direction coefficient" y.toInt?)
    (← ReplayJson.fromOpt "invalid direction coefficient" z.toInt?)

def answerJson (a : Planar.Answer) : Json :=
  match a with
  | .inl xs => Json.mkObj [("model",toJson xs)]
  | .inr p => Json.mkObj [("certificate",proofJson p)]

def readAnswer (k : ℕ) (J : Json) : Except String Planar.Answer := do
  match J.getObjVal? "model" with
  | .ok a => return .inl (← (← a.getArr?).toList.mapM Json.getInt?)
  | .error _ => return .inr (← readProof k (← J.getObjVal? "certificate"))

def io3 (file : String) (go : Numbered→Except String Json) : IO UInt32 := do
  let R ← readFrom file readMatrix
  showResult (do
    let A ← R
    if A.width≠3 then throw "requires three columns"
    else go A)

def main : List String→IO UInt32
  | ["solve",file,x,y,z,cap] =>
    io3 file (fun A=>do
      let a ← direction3 x y z
      let k ← ReplayJson.fromOpt "invalid layer cap" cap.toNat?
      return answerJson (← ReplayJson.fromOpt "no checked result within cap" (solveSpatial a k A.rows)))
  | ["auto",file,cap] =>
    io3 file (fun A=>do
      let k ← ReplayJson.fromOpt "invalid layer cap" cap.toNat?
      return answerJson (← ReplayJson.fromOpt "no checked result within cap" (solveSpatialAuto k A.rows)))
  | ["slice",file,x,y,z,k] =>
    io3 file (fun A=>do
      let a ← direction3 x y z
      let k ← ReplayJson.fromOpt "invalid equality level" k.toInt?
      return Compact.IO.toJsonMatrix (childSystem a k (activeRows a k A.rows)))
  | ["slice-ambient",file,x,y,z,k] =>
    io3 file (fun A=>do
      let a ← direction3 x y z
      let k ← ReplayJson.fromOpt "invalid equality level" k.toInt?
      return Compact.IO.toJsonMatrix ⟨3,activeRows a k A.rows⟩)
  | [mode,file,certificate,x,y,z,k,depth] =>
    if mode="lift" || mode="recertify" || mode="cut-lift" then do
      let some dep := depth.toNat? | pure 2
      let R ← readFrom certificate (readAnswer dep)
      io3 file (fun A=>do
        let a ← direction3 x y z
        let k ← ReplayJson.fromOpt "invalid equality level" k.toInt?
        let ans ← R
        let .inr p := ans | throw "requires a child refutation"
        let rows := activeRows a k A.rows
        if mode="lift" then
          let q ← ReplayJson.fromOpt "invalid child proof or nonprimitive direction"
            (directSliceLift a k A.rows p)
          return answerJson (.inr q)
        else if mode="cut-lift" then
          let q ← ReplayJson.fromOpt "invalid child proof or nonprimitive direction"
            (directCutLift a k A.rows p)
          return answerJson (.inr q)
        else
          if !scopeCheck 3 A.rows || !(decide (Lattice.divisor a=1)) ||
              !(purePlanarTree p) || !checkNumbered (childSystem a k rows) p then
            throw "invalid child proof or nonprimitive direction"
          else
            let q ← ReplayJson.fromOpt "ambient recertification failed" (recertifyPure 3 (chart a) rows p)
            return answerJson (.inr q))
    else pure 2
  | ["verify",matrix,result,depth] => do
    let some k := depth.toNat? | pure 2
    let A ← readFrom matrix readMatrix
    let R ← readFrom result (readAnswer k)
    match A,R with
    | .ok a,.ok r => answer (tagChecked a r)
    | _,_ => answer false
  | ["optimize",raw] => do
    showResult (Named.spatialOptimizeText (← IO.FS.readFile raw))
  | ["verify-optimum",raw,result] => do
    answer (Named.checkFastOptText (← IO.FS.readFile raw) (← IO.FS.readFile result))
  | ["graph-lower",raw,budget] => do
    let some k := budget.toNat? | pure 2
    let raw ← IO.FS.readFile raw
    showResult (do
      let A ← Named.readRawText raw
      let ps ← ReplayJson.fromOpt "graph has no refutation at this budget"
        (Named.synthesizeSpatialLower A k)
      return Json.arr (ps.toArray.map proofJson))
  | _ => do
    IO.eprintln "solve matrix a b c cap; auto matrix cap; slice|slice-ambient matrix a b c k; lift|recertify|cut-lift matrix childResult a b c k depth; verify matrix result depth; optimize raw; verify-optimum raw result"
    pure 2
