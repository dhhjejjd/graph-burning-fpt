import CompactIO
import CompactSize

namespace BurningVerified.Symbolic.Compact.Smoke
open Corridors Lean

def graphText : String := "{\"h\":1,\"m\":2,\"edges\":[[0,0,3]]}"

def triangle : Corridors (Fin 1) (Fin 1) :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 3,fun _ => by decide⟩

def triV (r : ℤ) : Var 1 1 → ℤ
  | .ball (_,true) => r
  | .slot _ _ false => -1
  | _ => 0

def triRows : List (SparseRow (Guarded.Var (Base 1 1))) :=
  Guarded.encode (bound triangle 2) (compactF triangle 2 (fun _ => Sum.inl 0) [0] 1)

def triModel (r : ℤ) : List ℤ :=
  (labels triRows).map (Guarded.extend (assignment (triV r)))

def modelText (branch : ℕ) (values : List ℤ) : String :=
  (Json.mkObj [("branch",toJson branch),("values",toJson values)]).compress

def testOrbit : Bool :=
  let mats := emitNumbered triangle 2
  mats.length == 6 &&
  BurningVerified.Symbolic.Compact.IO.acceptsText graphText (modelText 3 (triModel 1)) &&
  !BurningVerified.Symbolic.Compact.IO.acceptsText graphText (modelText 3 (triModel 0)) &&
  !BurningVerified.Symbolic.Compact.IO.acceptsText graphText (modelText 3 ((triModel 1).drop 1)) &&
  !BurningVerified.Symbolic.Compact.IO.acceptsText graphText (modelText 0 (triModel 1)) &&
  !BurningVerified.Symbolic.Compact.IO.acceptsText graphText (modelText 20 (triModel 1)) &&
  !BurningVerified.Symbolic.Compact.IO.acceptsText graphText "{\"branch\":3,\"values\":[0.5]}" &&
  !BurningVerified.Symbolic.Compact.IO.acceptsText "{\"h\":1,\"m\":2,\"edges\":[[0,0,1]]}" (modelText 3 (triModel 1))

def genericSmoke : Bool :=
  let value : Fin 0 → ℤ := Fin.elim0
  let B : Fin 0 → ℕ := Fin.elim0
  let emptyAnd : Formula (Fin 0) := .all []
  let emptyOr : Formula (Fin 0) := .any []
  let trueRows := Guarded.encode B emptyAnd
  let falseRows := Guarded.encode B emptyOr
  check (toNumbered trueRows) ((labels trueRows).map (Guarded.extend value)) &&
  !check (toNumbered falseRows) ((labels falseRows).map (Guarded.extend value))

end BurningVerified.Symbolic.Compact.Smoke

open BurningVerified.Symbolic.Compact.Smoke

def main : List String → IO UInt32
  | ["model"] => do IO.println (modelText 3 (triModel 1)); pure 0
  | ["graph"] => do IO.println graphText; pure 0
  | _ => do
    if testOrbit && genericSmoke then
      IO.println "Compact ILP: exact six cases, positive JSON, six rejection checks, empty AND/OR."
      pure 0
    else
      IO.eprintln "Compact ILP smoke checks failed."
      pure 1
