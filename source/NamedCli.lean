import NamedCliIO
import NamedBudget

open Lean BurningVerified BurningVerified.Named HistoryIO

def readJsonFile (f : String) : IO (Except String Json) := do
  pure (Json.parse (← IO.FS.readFile f))

def input (file : String) : IO (Except String RawInput) := do
  pure ((← readJsonFile file) >>= readRaw)

def joinCheck (A : RawInput) (f : String) : IO (Except String (Compression A)) := do
  pure ((← readJsonFile f) >>= readCompression A)

def printJson (J : Json) : IO UInt32 := do
  IO.println J.compress
  pure 0

def failure (msg : String) : IO UInt32 := do
  IO.eprintln msg
  pure 1

def main : List String → IO UInt32
  | ["check",r,s] => do
    if checkOriginalText (← IO.FS.readFile r) (← IO.FS.readFile s) then
      IO.println "ACCEPTED"
      pure 0
    else failure "invalid original graph or invalid firing sequence"
  | ["empty",r] => do
    match ← input r with
    | .ok A => if checkEmpty A then printJson (namesJson []) else failure "graph is not empty"
    | .error err => failure err
  | ["direct",r] => do
    match ← input r with
    | .error err => failure err
    | .ok A =>
      match fastNames A with
      | .error err => failure err
      | .ok ss => printJson (namesJson ss)
  | ["fallback",r] => do
    match ← input r with
    | .ok A =>
      if N : 0<A.names.size then printJson (compressionJson (fallback A N))
      else failure "empty graph: use the empty command"
    | .error err => failure err
  | ["compress",r] => do
    match ← input r with
    | .ok A =>
      if N : 0<A.names.size then printJson (compressionJson (A.compress N))
      else failure "empty graph: use the empty command"
    | .error err => failure err
  | ["matrices-auto",r] => do
    match ← input r with
    | .ok A =>
      if N : 0<A.names.size then printJson (A.compress N).compact.export
      else failure "empty graph: use the empty command"
    | .error err => failure err
  | ["model-auto",lim,r,b] => do
    let some limit := lim.toNat? | failure "expected an expansion limit"
    match modelFromText (← IO.FS.readFile r) (← IO.FS.readFile b) limit with
    | .ok ss => printJson (namesJson ss)
    | .error msg => failure msg
  | ["verify",r,k] => do
    match ← input r with
    | .error err => failure err
    | .ok A =>
      match ← joinCheck A k with
      | .error err => failure err
      | .ok C => printJson (graphJson C.compact)
  | ["matrices",r,k] => do
    match ← input r with
    | .error err => failure err
    | .ok A =>
      match ← joinCheck A k with
      | .error err => failure err
      | .ok C => printJson C.compact.export
  | ["model",lim,r,k,b] => do
    let some limit := lim.toNat? | failure "expected an expansion limit"
    match ← input r with
    | .error err => failure err
    | .ok A =>
      match (← joinCheck A k), (← readJsonFile b) >>= Symbolic.Compact.IO.parseCertificate with
      | .ok C,.ok M =>
        match C.modelHistory M limit with
        | .ok ss => printJson (namesJson ss)
        | .error err => failure err
      | .error err,_ | _,.error err => failure err
  | _ => failure "usage: named check RAW SEQ | empty RAW | direct RAW | fallback RAW | compress RAW | matrices-auto RAW | model-auto LIMIT RAW MODEL | verify RAW COMPRESSION | matrices RAW COMPRESSION | model LIMIT RAW COMPRESSION MODEL"
