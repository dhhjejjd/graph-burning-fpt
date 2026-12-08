import MultiModel

namespace BurningVerified.Symbolic.Compact.MultiSmoke
open Corridors CapacityList
open BurningVerified.HistoryIO

def loopPair : Corridors (Fin 1) (Fin 2) :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 4200001,fun _ => by decide⟩

def sample : Choice 1 2 :=
  ⟨1,fun _ => .inl 0,[0,1],0⟩

def sampleVal : Var 1 2 → ℤ
  | .gap _ => 4200000
  | .slot _ _ false => -1
  | _ => 0

def test : Bool :=
  let rs := caseRows loopPair 3200 sample
  let list := (labels rs).map (Guarded.extend (assignment sampleVal))
  match E : decode loopPair 3200 6 list with
  | none => false
  | some D =>
    let H := (decode_valid loopPair 3200 6 list E).2
    match fullOwner loopPair D.2 H with
    | none => false
    | some fs =>
      let early := fs 0
      let last := fs 1
      let out := (early++last).map Fin.val
      D.1.cut == 0 &&
      D.2.d 0 == 4200000 && D.2.d 1 == 4200000 &&
      charges early == 4200000 && charges last == 6039999 &&
      out.mergeSort (·≤·) == (List.range 3199).map (·+1)

end BurningVerified.Symbolic.Compact.MultiSmoke

def main : IO UInt32 := do
  if BurningVerified.Symbolic.Compact.MultiSmoke.test then
    IO.println "Checked compact model, two large tails, no expanded graph: exact first mass 4200000, last mass 6039999, all 3199 surviving radii assigned."
    pure 0
  else
    IO.eprintln "Two-tail executable recovery smoke check failed."
    pure 1
