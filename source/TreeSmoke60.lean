import ChartSweep
open Lean BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Fourier Symbolic.Refute.Transport Symbolic.Refute.Planar
set_option maxHeartbeats 0

namespace ChartSmoke59

def origins : QVec 4 := ![1/3,0,0,0]
def gens (i j : Fin 4) : ℚ :=
  if i=j then if i=0 then 1/3 else 1 else 0
def inv (i j : Fin 4) : ℚ :=
  if i=j then if i=0 then 3 else 1 else 0

def rows : List Refute.Row :=
  (List.finRange 4).flatMap fun i=>
    let s : Fin 4→ℤ := fun j=>if i=j then if i=0 then 3 else 1 else 0
    [denseRow s (if i=0 then 2 else 1),denseRow (-s) (if i=0 then -1 else 0)]

def C : AffineBoxUse 4 where
  origin := origins
  generators := gens
  inverse := inv
  plus := fun j=>⟨1,[(2*j.val,1)]⟩
  minus := fun j=>⟨1,[(2*j.val+1,1)]⟩

def leaf (A : Numbered) : Option (List Use) :=
  match completeProducer A with
  | some (.close us) => some us
  | _ => none

def solveOracle (_ : Numbered) : Option (List ℤ) := some [1,0,0,0]

def expect (b : Bool) (message : String) : IO Unit :=
  if b then pure () else throw (IO.userError message)

def fullOnly : PlanOracle
  | 3,base => fullPlan base C 1 solveOracle
  | _,_ => none

def tryTight {n : ℕ} (base : List Refute.Row) (i : Fin (n+1)) (z : ℚ) (factor : ℕ) :
    Option (SplitPlan n) := do
  let b := axisAt i
  let q := castNormal b
  let proofFor := fun u w=>(List.range base.length).findSome? fun j=>
    let c : BoundUse := ⟨factor,[(j,1)]⟩
    if checkBoundUse base u w c then some c else none
  let p ← proofFor q z
  let m ← proofFor (-q) (-z)
  tightPlan base ⟨b,z,p,m⟩

def tightOnly : PlanOracle
  | 0,base => tryTight base 0 (1/2) 2
  | 1,base => (tryTight base 0 0 1).orElse (fun _=>tryTight base 0 (1/2) 2)
  | _,_ => none

def singletonRows (fractional : Bool) : List Refute.Row :=
  [denseRow (![if fractional then 2 else 1,0] : Fin 2→ℤ) (if fractional then 1 else 0),
   denseRow (![if fractional then -2 else -1,0] : Fin 2→ℤ) (if fractional then -1 else 0),
   denseRow (![0,2] : Fin 2→ℤ) 1,denseRow (![0,-2] : Fin 2→ℤ) (-1)]

def summary (tag : String) (A : Numbered) (r : Option Proof) : IO Unit := do
  let some p := r | throw (IO.userError ("missing "++tag))
  expect (checkNumbered A p && purePlanarTree p) ("unchecked "++tag)
  IO.println <| (Json.mkObj [("case",toJson tag),("leaves",toJson (proofShape p).leaves),
    ("nodes",toJson (proofShape p).nodes)]).compress

def smoke : IO Unit := do
  summary "four-column-chart" ⟨4,rows⟩ (boundedTree (cubicLevelCap 1) fullOnly leaf 4 rows)
  let rs := singletonRows true
  summary "flat-fractional" ⟨2,rs⟩ (boundedTree (cubicLevelCap 1) tightOnly leaf 2 rs)
  let ts := singletonRows false
  summary "flat-integral-then-fractional" ⟨2,ts⟩ (boundedTree (cubicLevelCap 1) tightOnly leaf 2 ts)
  expect ((boundedTree (fun _=>0) fullOnly leaf 4 rows).isNone) "runtime cap was ignored"
  expect ((boundedTree (cubicLevelCap 1) fullOnly (fun _=>some []) 4 rows).isNone) "bad Farkas proofs accepted"
  expect ((boundedTree (cubicLevelCap 1) tightOnly leaf 2 []).isNone) "certified a feasible input"
  IO.println "three deliberate failures rejected"

end ChartSmoke59

def main : IO Unit := ChartSmoke59.smoke
