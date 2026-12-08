import CompactOdd
import Lean.Data.Json

namespace BurningPartition.CompactCli
open Lean BurningOrdinary.Batch

def runJson (r : Run) : Json := Json.arr #[toJson r.lo,toJson r.hi]

def solve (j : Json) : Except String Json := do
  let m ← (← j.getObjVal? "m").getNat?
  let holes ← (← (← j.getObjVal? "holes").getArr?).toList.mapM Json.getNat?
  let demands ← (← (← j.getObjVal? "demands").getArr?).toList.mapM Json.getNat?
  let H := holes.toFinset
  if H.card ≠ holes.length then
    throw "repeated forbidden radius"
  match demands with
  | [] => throw "at least one demand is required"
  | a::as =>
    let p := as.length
    let D : Fin (p+1) → Nat := fun i => (a::as).get ⟨i.val, by simpa [p] using i.isLt⟩
    match checkedCompact H m p D with
    | none => throw "outside the proved sufficient scope"
    | some B =>
      let rows := List.ofFn B
      pure <| Json.mkObj [
        ("groups", toJson (rows.map (List.map runJson))),
        ("masses", toJson (rows.map runMass))]

end BurningPartition.CompactCli

def main (args : List String) : IO UInt32 := do
  match args with
  | [input] =>
    match (Lean.Json.parse (← IO.FS.readFile input)).bind BurningPartition.CompactCli.solve with
    | .ok out => IO.println out.compress; pure 0
    | .error e => IO.eprintln e; pure 1
  | _ => IO.eprintln "usage: CompactOddCli input.json"; pure 2
