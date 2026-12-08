import OwnerView

open Lean BurningVerified HistoryIO

def main : List String → IO UInt32
  | ["case",caseId,graph] => do
      let some j := caseId.toNat? | IO.eprintln "invalid branch index"; pure 2
      let txt ← IO.FS.readFile graph
      match Symbolic.Compact.IO.parseInputText txt with
      | .error e => IO.eprintln e; pure 1
      | .ok P =>
        match caseMatrix P j with
        | none => IO.eprintln "branch index outside the case list"; pure 1
        | some A => IO.println (Json.arr #[Symbolic.Compact.IO.toJsonMatrix A]).compress; pure 0
  | ["groups",bound,graph,model] => do
      let some limit := bound.toNat? | IO.eprintln "invalid radius scan limit"; pure 2
      let g ← IO.FS.readFile graph
      let m ← IO.FS.readFile model
      match Symbolic.Compact.IO.parseInputText g, Symbolic.Compact.IO.parseCertText m with
      | .ok P,.ok M =>
        match recoverOwners P M limit with
        | none => IO.eprintln "invalid model or radius scan limit exceeded"; pure 1
        | some v => IO.println (ownerJson P v).compress; pure 0
      | _,_ => IO.eprintln "invalid graph or matrix model JSON"; pure 1
  | _ => do
    IO.eprintln "usage: owner case INDEX GRAPH.json | groups LIMIT GRAPH.json MODEL.json"
    pure 2
