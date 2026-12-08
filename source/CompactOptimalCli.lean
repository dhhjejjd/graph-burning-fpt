import CompactOptimalBisect

open Lean BurningVerified Named HistoryIO Symbolic.Refute

def readFileJson (p : String) : IO (Except String Json) := do
  pure (Json.parse (← IO.FS.readFile p))

def result (r : Except String Json) : IO UInt32 := do
  match r with
  | .ok j => IO.println j.compress; pure 0
  | .error e => IO.eprintln e; pure 1

def wrapModel (A : RawInput) (k : ℕ) (M : ModelCert) (lower : List Proof) :
    Except String Json := do
  if H : 0<A.names.size then
    let D ← candidateCompact A H ⟨k,M,lower⟩
    let _ ← checkCompactOptimal A D
    pure (writeCompactOptimal D)
  else throw "use optimize for the empty graph"

def main : List String → IO UInt32
  | ["optimize",g] => do result ((readRawText (← IO.FS.readFile g)).bind optimizeCompactFastJson)
  | ["recover",g,m] => do
    result ((runModelFromText (← IO.FS.readFile g) (← IO.FS.readFile m)).map namesJson)
  | ["verify",g,w] => do
    let r := checkOptimalIntervalText (← IO.FS.readFile g) (← IO.FS.readFile w)
    result (r.map (fun n => Json.mkObj [("accepted",toJson true),("rounds",toJson n)]))
  | ["names",g,w] => do
    result ((optimalIntervalNames (← IO.FS.readFile g) (← IO.FS.readFile w)).map namesJson)
  | ["wrap",g,k,m,b] => do
    let raw ← IO.FS.readFile g
    let model ← IO.FS.readFile m
    let lower ← readFileJson b
    result (do
      let A ← readRawText raw
      let rounds ← ReplayJson.fromOpt "expected a nonnegative optimum" k.toNat?
      let M ← Symbolic.Compact.IO.parseCertText model
      let B ← lower
      let ps ← readBundle (← ReplayJson.natKey B "depth") B
      wrapModel A rounds M ps)
  | _ => do
    IO.eprintln "usage: optimize RAW | verify RAW CERT | names RAW CERT | wrap RAW ROUNDS MODEL REFUTATION"
    pure 2
