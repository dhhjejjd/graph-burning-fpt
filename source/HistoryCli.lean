import MultiModel

open Lean BurningVerified HistoryIO

def writeResult {G : Corridors (Fin h) (Fin c)} (result : Except String (List G.Vertex)) :
    IO UInt32 := do
  match result with
  | .ok seq => IO.println (wireSeq G seq).compress; pure 0
  | .error err => IO.eprintln err; pure 1

def main : List String → IO UInt32
  | ["cover",bound,coverFile] => do
    let some limit := bound.toNat? | IO.eprintln "expected a nonnegative expansion limit"; pure 2
    let doc ← IO.FS.readFile coverFile
    match Json.parse doc >>= ReplayJson.parseProblem with
    | .error err => IO.eprintln err; pure 1
    | .ok P => writeResult (expandChecked P limit)
  | ["model",bound,graphFile,modelFile] => do
    let some limit := bound.toNat? | IO.eprintln "expected a nonnegative expansion limit"; pure 2
    let g ← IO.FS.readFile graphFile
    let m ← IO.FS.readFile modelFile
    match Symbolic.Compact.IO.parseInputText g,Symbolic.Compact.IO.parseCertText m with
    | .ok P,.ok M => writeResult (expandAnyModel P M limit)
    | _,_ => IO.eprintln "invalid graph or model JSON"; pure 1
  | ["check",bound,graphFile,histFile] => do
    let some limit := bound.toNat? | IO.eprintln "expected a nonnegative expansion limit"; pure 2
    let g ← IO.FS.readFile graphFile
    let s ← IO.FS.readFile histFile
    if checkText g s limit then IO.println "ACCEPTED"; pure 0
    else IO.eprintln "REJECTED (or expansion limit exceeded)"; pure 1
  | _ => do
    IO.eprintln "usage: history cover LIMIT COVER.json | model LIMIT GRAPH.json MODEL.json | check LIMIT GRAPH.json HISTORY.json"
    pure 2
