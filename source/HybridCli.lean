import HybridWire

open Lean BurningVerified Named HistoryEngine

def result (r : Except String Json) : IO UInt32 := do
  match r with
  | .ok j => IO.println j.compress; pure 0
  | .error e => IO.eprintln e; pure 1

def toNatE (s : String) : Except String ℕ :=
  ReplayJson.fromOpt "expected a nonnegative budget" s.toNat?

def parseRawFile (p : String) : IO (Except String RawInput) := do
  pure (readRawText (← IO.FS.readFile p))

def parseJsonFile (p : String) : IO (Except String Json) := do
  pure (Json.parse (← IO.FS.readFile p))

def volumeInfo (A : RawInput) (k : ℕ) (U : VolumeTarget) : Except String Json := do
  let T ← A.volumeTarget U
  if A.names.size≤k then
    pure (Json.mkObj [("blocked",toJson false),("reason",toJson "budget already at least the vertex count")])
  else
    let p := A.ballProfile T k
    pure (Json.mkObj [("required",toJson T.card),("caps",toJson p),
      ("available",toJson p.sum),("blocked",toJson (decide (p.sum<T.card)))])

def weightInfo (A : RawInput) (k : ℕ) (xs : List (String×ℕ)) : Except String Json := do
  let w ← A.weightVector xs
  if A.names.size≤k then
    pure (Json.mkObj [("blocked",toJson false),("reason",toJson "budget already at least the vertex count")])
  else
    let p := Volume.weightedProfile (arcBool A.arcs) w k
    let t := Volume.weightMass w Finset.univ
    pure (Json.mkObj [("required",toJson t),("caps",toJson p),
      ("available",toJson p.sum),("blocked",toJson (decide (p.sum<t)))])

def checkedWrite (A : RawInput) (D : HybridData) : Except String Json := do
  let _ ← checkHybridOptimal A D
  pure (writeHybrid D)

def main : List String → IO UInt32
  | ["verify",raw,cert] => do
    let ar ← parseRawFile raw
    let cr ← parseJsonFile cert
    result (do
      let W ← verifyHybrid (← ar) (← cr)
      pure (Json.mkObj [("accepted",toJson true),("rounds",toJson W.1)]))
  | ["names",raw,cert] => do
    let ar ← parseRawFile raw
    let cr ← parseJsonFile cert
    result (do
      let W ← verifyHybrid (← ar) (← cr)
      pure (namesJson (W.2.names ())))
  | ["profile",raw,b] => do
    let ar ← parseRawFile raw
    result (do volumeInfo (← ar) (← toNatE b) .all)
  | ["profile",raw,b,target] => do
    let ar ← parseRawFile raw
    let tr ← parseJsonFile target
    result (do volumeInfo (← ar) (← toNatE b) (← readTarget (← tr)))
  | ["weights",raw,b,weights] => do
    let ar ← parseRawFile raw
    let wr ← parseJsonFile weights
    result (do weightInfo (← ar) (← toNatE b) (← readWeights (← wr)))
  | ["auto",raw,b,cover] => do
    let ar ← parseRawFile raw
    let cr ← parseJsonFile cover
    result (do
      let A ← ar
      let k ← toNatE b
      let C ← cr
      let U ← ReplayJson.fromOpt "no automatic volume witness; supply a target or use a boxed proof"
        (A.chooseVolume (k-1))
      checkedWrite A ⟨k,some C,.volume U⟩)
  | ["from-model",raw,b,model,target] => do
    let ar ← parseRawFile raw
    let mr ← parseJsonFile model
    let tr ← parseJsonFile target
    result (do
      let A ← ar
      let k ← toNatE b
      let M ← Symbolic.Compact.IO.parseCertificate (← mr)
      let U ← readTarget (← tr)
      if H : 0<A.names.size then
        let D ← candidateVolume A H k M U
        checkedWrite A D
      else throw "empty graph has no positive model")
  | [mode,raw,b,cover,lower] => do
    let ar ← parseRawFile raw
    let cr ← parseJsonFile cover
    let lr ← parseJsonFile lower
    result (do
      let A ← ar
      let k ← toNatE b
      let C ← cr
      let J ← lr
      if mode="volume" then
        let L ← readTarget J
        checkedWrite A ⟨k,some C,.volume L⟩
      else if mode="weighted" then
        let L ← readWeights J
        checkedWrite A ⟨k,some C,.weighted L⟩
      else throw "use volume or weighted")
  | _ => do
    IO.eprintln "usage: verify RAW CERT | names RAW CERT | profile RAW B [TARGETS] | weights RAW B WEIGHTS | volume RAW K COVER TARGETS | weighted RAW K COVER WEIGHTS | auto RAW K COVER | from-model RAW K MODEL TARGETS"
    pure 2
