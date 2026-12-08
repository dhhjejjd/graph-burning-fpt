import AuxTotal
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

def smoke : IO Unit := do
  expect (checkSimplexBox rows C) "chart was rejected"
  let badScale : AffineBoxUse 4 := {C with plus := fun _=>⟨0,[]⟩}
  expect (!checkSimplexBox rows badScale) "zero proof scale accepted"
  let noInverse : AffineBoxUse 4 := {C with inverse := fun _ _=>0}
  expect (!checkSimplexBox rows noInverse) "singular purported inverse accepted"
  let outerFrame : AffineBoxUse 4 := ⟨origins,
    (fun i j=>if i=0 ∧ j=0 then 2/3 else gens i j),
    (fun i j=>if i=0 ∧ j=0 then 3/2 else inv i j),
    (fun i=>⟨if i=0 then 2 else 1,[(2*i.val,1)]⟩),
    (fun i=>⟨if i=0 then 2 else 1,[(2*i.val+1,1)]⟩)⟩
  expect (checkAffineBox rows outerFrame && !checkSimplexBox rows outerFrame) "feasible vertex distinction lost"
  expect (!(checkAuxDirection C (fun _=>0) 1)) "zero auxiliary direction accepted"
  expect ((proposeAuxDirection (fun _=>some [1]) C 1).isNone) "wrong model width accepted"
  let some a := proposeAuxDirection solveOracle C 1 | throw (IO.userError "no checked direction")
  let some p := auxPureRefute solveOracle leaf completeProducer rows C 1 |
    throw (IO.userError "no refutation")
  expect (checkNumbered ⟨4,rows⟩ p && purePlanarTree p) "standalone proof rejected"
  let badTail := auxPureRefute solveOracle (fun _=>some []) completeProducer rows C 1
  expect badTail.isNone "invalid Farkas tail accepted"
  let badChild := auxPureRefute solveOracle leaf (fun _=>some (.close [])) rows C 1
  expect badChild.isNone "invalid child accepted"
  let js := Json.mkObj [("dimension",toJson (4:ℕ)),("auxiliaryMatrices",toJson (allAuxMatrices C 1).length),
    ("actualLevels",toJson (chartChildren rows C a).length),("nodes",toJson (proofShape p).nodes),
    ("leaves",toJson (proofShape p).leaves)]
  IO.println js.compress
  IO.println "all seven deliberate failures rejected"

end ChartSmoke59

def main : IO Unit := ChartSmoke59.smoke
