import AxisAudit
import DimOptimize
import WindowWidth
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

def rangeJson (B : RationalBand) : Json :=
  Json.mkObj [("empty",toJson B.empty),
    ("lo", (B.lower.map ratJson).getD Json.null),("hi",(B.upper.map ratJson).getD Json.null),
    ("levels", (B.finiteLevels.map (fun (l,u) => Json.arr #[toJson l,toJson u])).getD Json.null)]

def main : List String→IO UInt32
  | ["optimize",raw] => do
    showResult (Named.dimensionalOptimizeText (← IO.FS.readFile raw))
  | ["verify-optimum",raw,result] => do
    answer (Named.checkFastOptText (← IO.FS.readFile raw) (← IO.FS.readFile result))
  | ["inspect",matrix,request] => do
    let A ← readFrom matrix readMatrix
    let R ← readFrom request readBandRequest
    showResult (do return rangeJson (← ReplayJson.fromOpt "invalid scope or normal"
      (inspectBand (← A) (← R))))
  | ["auto",matrix,request] => do
    let m ← IO.FS.readFile matrix
    let r ← IO.FS.readFile request
    showResult ((ReplayJson.fromOpt "no checked short proposal" (certifyBandText m r)).map proofJson)
  | ["dimension",matrix] => do
    let A ← readFrom matrix readMatrix
    showResult (do return proofJson (← ReplayJson.fromOpt "no checked dimensional proof"
      (dimensionalProof (← A))))
  | ["verify",matrix,proof,depth] => do
    let some d := depth.toNat? | pure 2
    let A ← readFrom matrix readMatrix
    let P ← readFrom proof (readProof d)
    match A,P with
    | .ok a,.ok p => answer (checkNumbered a p)
    | _,_ => answer false
  | ["graph",raw,plan] => do
    let raw ← IO.FS.readFile raw
    let plan ← IO.FS.readFile plan
    answer (Named.verifyDimensionalOptimumText raw plan)
  | ["graph-mixed",raw,plan,recipeFile,depth] => do
    let some d := depth.toNat? | pure 2
    let raw ← IO.FS.readFile raw
    let plan ← IO.FS.readFile plan
    let recs ← IO.FS.readFile recipeFile
    answer (Named.verifyGraphBandText raw plan recs d)
  | ["graph-lower",raw,budget] => do
    let some k := budget.toNat? | pure 2
    let raw ← IO.FS.readFile raw
    showResult (do
      let A ← Named.readRawText raw
      let ps ← ReplayJson.fromOpt "graph has no certified refutation at this budget"
        (Named.synthesizeDimensionalLower A k)
      return Json.arr (ps.toArray.map proofJson))
  | _ => do
    IO.eprintln "optimize raw; verify-optimum raw optimum; inspect|auto matrix request; dimension matrix; verify matrix proof depth; graph raw plan; graph-mixed raw plan recipes depth; graph-lower raw budget"
    pure 2
