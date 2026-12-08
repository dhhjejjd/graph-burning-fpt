import SliceWire
import OneSplit
import FourierWitness
import DerivedSplit
import DirectionSplit
import WindowPropose
import GraphSlice
open Lean BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Transport

def readJsonFrom (p : String) (f : Json→Except String α) : IO (Except String α) := do
  pure (Json.parse (← IO.FS.readFile p) >>= f)

def result (J : Except String Json) : IO UInt32 :=
  match J with
  | .ok j => do IO.println j.compress; pure 0
  | .error e => do IO.eprintln e; pure 2

def answer (b : Bool) : IO UInt32 := do
  IO.println (if b then "ACCEPTED" else "REJECTED")
  pure (if b then 0 else 1)

def paths (matrix request : String) : IO (Except String (Numbered×SliceRequest)) := do
  let a ← readJsonFrom matrix readMatrix
  let r ← readJsonFrom request readSliceRequest
  pure (do return (← a,← r))

def readModelArray (j : Json) : Except String (List ℤ) := do
  (← j.getArr?).toList.mapM Json.getInt?

def readDirection (j : Json) : Except String (List (Term ℕ) × ℤ) := do
  let ts ← readTerms (← j.getObjVal? "terms")
  let t ← (← j.getObjVal? "threshold").getInt?
  pure (ts,t)

structure DerivedInput where
  terms : List (Term ℕ)
  num : ℤ
  den : ℕ
  pos : List Use
  neg : List Use

def readDerived (J : Json) : Except String DerivedInput := do
  let terms ← readTerms (← J.getObjVal? "terms")
  let num ← (← J.getObjVal? "num").getInt?
  let den ← ReplayJson.natKey J "den"
  let pos ← readUses (← J.getObjVal? "pos")
  let neg ← readUses (← J.getObjVal? "neg")
  pure ⟨terms,num,den,pos,neg⟩

structure WindowInput where
  normal : List ℤ
  lo : ℤ
  count : ℕ

def readWindow (J : Json) : Except String WindowInput := do
  let normal ← (← ReplayJson.arrKey J "normal").toList.mapM Json.getInt?
  let lo ← (← J.getObjVal? "lo").getInt?
  let count ← ReplayJson.natKey J "count"
  pure ⟨normal,lo,count⟩

def main : List String→IO UInt32
  | ["verify-mixed",raw,plan,recipe,depth] => do
    let some d := depth.toNat? | pure 2
    answer (Named.checkMixedOptimumText (← IO.FS.readFile raw) (← IO.FS.readFile plan)
      (← IO.FS.readFile recipe) d)
  | ["reduce",matrix,request] => do
    let P ← paths matrix request
    result (do
      let (A,R) ← P
      let C ← ReplayJson.fromOpt "not a valid primitive slice of the input" (reduceWire A R)
      pure (Compact.IO.toJsonMatrix C))
  | ["lift",matrix,request,proof,depth] => do
    let some d := depth.toNat? | pure 2
    let raw ← IO.FS.readFile matrix
    let cfg ← IO.FS.readFile request
    let cert ← IO.FS.readFile proof
    result ((ReplayJson.fromOpt "invalid slice or rejected child proof" (liftText raw cfg cert d)).map proofJson)
  | ["verify",matrix,proof,depth] => do
    let some d := depth.toNat? | pure 2
    let A ← readJsonFrom matrix readMatrix
    let P ← readJsonFrom proof (readProof d)
    match A,P with
    | .ok A,.ok p => answer (checkNumbered A p)
    | _,_ => answer false
  | ["short-refute",matrix] => do
    let A ← readJsonFrom matrix readMatrix
    result (do
      let A ← A
      let p ← ReplayJson.fromOpt "no short proposal found" (Fourier.certifiedWithCuts 192 A)
      if checkNumbered A p then pure (proofJson p) else throw "proposal rejected")
  | ["one-split",matrix,dir] => do
    let A ← readJsonFrom matrix readMatrix
    let D ← readJsonFrom dir readDirection
    result (do
      let A ← A
      let (ts,b) ← D
      let p ← ReplayJson.fromOpt "not a rationally empty pair of branches" (Fourier.proposeSplit A ts b)
      pure (proofJson p))
  | ["window",matrix,request] => do
    let M ← readJsonFrom matrix readMatrix
    let R ← readJsonFrom request readWindow
    result (do
      let A ← M
      let R ← R
      let n := R.normal.length-1
      if R.normal.length ≠ n+1 || A.width ≠ n+1 then throw "normal does not match matrix width"
      let a : Fin (n+1)→ℤ := fun j => modelVal R.normal j.val
      let p ← ReplayJson.fromOpt "window tails or a reduced slice could not be refuted"
        (autoWindow a A.rows R.lo R.count)
      if checkNumbered A p then pure (proofJson p) else throw "window certificate rejected")
  | ["find-direction",matrix,dir] => do
    let A ← readJsonFrom matrix readMatrix
    let D ← readJsonFrom dir readTerms
    result (do
      let A ← A
      let ts ← D
      let p ← ReplayJson.fromOpt "no split on this direction closes both rational children"
        (Fourier.proposeDirection A ts)
      pure (proofJson p))
  | ["find-coordinate",matrix,arg] => do
    let some j := arg.toNat? | pure 2
    let A ← readJsonFrom matrix readMatrix
    result (do
      let A ← A
      let p ← ReplayJson.fromOpt "no split on this coordinate closes both rational children"
        (Fourier.proposeCoordinate A j)
      pure (proofJson p))
  | ["derived-split",matrix,request] => do
    let A ← readJsonFrom matrix readMatrix
    let D ← readJsonFrom request readDerived
    result (do
      let A ← A
      let D ← D
      let p ← ReplayJson.fromOpt "the supplied combinations do not certify a fractional value"
        (deriveOneSplit A D.terms D.num D.den D.pos D.neg)
      pure (proofJson p))
  | [mode,matrix,request,values] =>
    if mode=="project" || mode=="recover" then do
      let P ← paths matrix request
      let V ← readJsonFrom values readModelArray
      result (do
        let (A,R) ← P
        let C ← ReplayJson.fromOpt "not a valid primitive slice of the input" (reduceWire A R)
        let xs ← V
        if mode=="project" then
          if check A xs then pure (toJson (projectModel R.coeffs xs)) else throw "invalid source model"
        else
          if check C xs then pure (toJson (recoverModel R.coeffs R.rhs xs)) else throw "invalid reduced model")
    else pure 2
  | _ => do IO.eprintln "reduce|lift|verify|short-refute|one-split|find-direction|find-coordinate|derived-split|window|project|recover|verify-mixed"; pure 2
