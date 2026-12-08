import CompactIO

open BurningVerified.Symbolic.Compact.IO
open Lean

def main : List String → IO UInt32
  | ["emit",path] => do
    let g ← IO.FS.readFile path
    match parseInputText g with
    | .error e => IO.eprintln e; pure 1
    | .ok P => IO.println P.export.compress; pure 0
  | ["check",path,model] => do
    let g ← IO.FS.readFile path
    let m ← IO.FS.readFile model
    if acceptsText g m then
      IO.println "ACCEPTED"
      pure 0
    else
      IO.eprintln "REJECTED"
      pure 1
  | _ => do IO.eprintln "usage: compact [emit GRAPH.json | check GRAPH.json MODEL.json]"; pure 2
