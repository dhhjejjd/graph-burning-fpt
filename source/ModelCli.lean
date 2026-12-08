import ModelDecode

open BurningVerified.Symbolic.Compact
open BurningVerified.Symbolic.Compact.IO

def main : List String → IO UInt32
  | [graph,model] => do
    let g ← IO.FS.readFile graph
    let m ← IO.FS.readFile model
    match parseInputText g,parseCertText m with
    | .ok P,.ok M =>
      match decode P.net P.m M.branch M.values with
      | some D => IO.println (jsonPayload D.2).compress; pure 0
      | none => IO.eprintln "REJECTED"; pure 1
    | _,_ => IO.eprintln "INVALID JSON INPUT"; pure 1
  | _ => do IO.eprintln "usage: model GRAPH.json MODEL.json"; pure 2
