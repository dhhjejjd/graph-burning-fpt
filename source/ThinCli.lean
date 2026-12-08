import ThinWire

open Lean BurningVerified HistoryIO Named Symbolic

def output (res : Except String Json) : IO UInt32 := do
  match res with
  | .error e => IO.eprintln e; pure 1
  | .ok j => IO.println j.compress; pure 0

def matricesJson (xs : List Numbered) : Json :=
  Json.arr (xs.toArray.map Compact.IO.toJsonMatrix)

def payloadJson {h c : ℕ} (G : Corridors (Fin h) (Fin c))
    (P : Σ C : Thin.Choice h c (Thin.dim G), Thin.Payload C) : Json :=
  let C := P.1
  let D := P.2
  Json.mkObj [("shortGapColumns",toJson (0:ℕ)),
    ("effectiveEdges",toJson ((longIds G).map Fin.val)),
    ("cut",toJson C.cut),("order",toJson (C.order.map fun j => (Thin.edgeAt G j).val)),
    ("sources",toJson (List.ofFn fun i =>
      Json.mkObj [("tag",Compact.jsonTag (C.tag i)),("x",toJson (D.x i)),("r",toJson (D.r i))])),
    ("gaps",toJson (List.ofFn fun j =>
      Json.mkObj [("edge",toJson (Thin.edgeAt G j).val),("d",toJson (D.d j))])),
    ("slots",toJson D.slots)]

def describe {h c : ℕ} (G : Corridors (Fin h) (Fin c)) : Json :=
  Json.mkObj [("markers",toJson h),("corridors",toJson c),("effectiveCorridors",toJson (Thin.dim G)),
    ("originalEdgeIds",toJson ((longIds G).map Fin.val)),("cases",toJson (Thin.choices G).length)]

def planJson {P : GraphInput} (R : Thin.Plan P) : Json :=
  let O := Compact.groupOwner R.groups R.C.order
  let body := List.ofFn fun j : Fin (Thin.dim P.net) =>
    Json.mkObj [("edge",toJson (Thin.edgeAt P.net j).val),
      ("radii",toJson ((O j).map Fin.val)),("capacity",toJson (CapacityList.charges (O j)))]
  Json.mkObj [("model",payloadJson P.net ⟨R.C,R.D⟩),("ordinary",toJson body)]

def run : List String → IO UInt32
  | ["describe",graph] => do
    let text ← IO.FS.readFile graph
    output (do pure (describe (← Compact.IO.parseInputText text).net))
  | ["case",graph,j] => do
    let text ← IO.FS.readFile graph
    output (do
      let P ← Compact.IO.parseInputText text
      let atIndex ← ReplayJson.fromOpt "expected a nonnegative branch index" j.toNat?
      let A ← ReplayJson.fromOpt "invalid branch index" (Thin.select P.net P.m atIndex)
      pure (Compact.IO.toJsonMatrix A))
  | ["plan",graph,model,lim] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile model
    output (do
      let P ← Compact.IO.parseInputText g
      let M ← Compact.IO.parseCertText a
      let n ← ReplayJson.fromOpt "expected a nonnegative radius limit" lim.toNat?
      pure (planJson (← Thin.prepare P M n)))
  | ["raw-describe",graph] => do
    let text ← IO.FS.readFile graph
    output (do
      let A ← readRawText text
      if H : 0<A.names.size then pure (describe (A.compactAuto H).net)
      else pure (Json.mkObj [("markers",toJson (0:ℕ)),("corridors",toJson (0:ℕ)),
        ("effectiveCorridors",toJson (0:ℕ)),("originalEdgeIds",toJson ([]:List ℕ)),
        ("cases",toJson (1:ℕ))]))
  | ["raw-case",graph,j] => do
    let text ← IO.FS.readFile graph
    output (do
      let A ← readRawText text
      let atIndex ← ReplayJson.fromOpt "expected a nonnegative branch index" j.toNat?
      let M ← ReplayJson.fromOpt "invalid branch index" (A.selectThinStaged atIndex)
      pure (Compact.IO.toJsonMatrix M))
  | ["export",graph] => do
    let text ← IO.FS.readFile graph
    output (do
      let P ← Compact.IO.parseInputText text
      pure (matricesJson (Thin.emit P.net P.m)))
  | ["raw-export",graph] => do
    let text ← IO.FS.readFile graph
    output ((thinExportText text).map matricesJson)
  | ["decode",graph,model] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile model
    output (do
      let P ← Compact.IO.parseInputText g
      let M ← Compact.IO.parseCertText a
      let D ← ReplayJson.fromOpt "integer model rejected" (Thin.decode P.net P.m M.branch M.values)
      pure (payloadJson P.net D))
  | ["raw-fire",graph,model,lim] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile model
    output (do
      let n ← ReplayJson.fromOpt "expected a nonnegative limit" lim.toNat?
      thinFireText g a n)
  | _ => do
    IO.eprintln "usage: describe|raw-describe|export|raw-export GRAPH; case|raw-case GRAPH INDEX; decode GRAPH MODEL; plan|fire|raw-fire GRAPH MODEL LIMIT; verify GRAPH HISTORY LIMIT"
    pure 2

def main : List String → IO UInt32
  | ["fire",graph,model,lim] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile model
    output (do
      let P ← Compact.IO.parseInputText g
      let M ← Compact.IO.parseCertText a
      let n ← ReplayJson.fromOpt "expected a nonnegative limit" lim.toNat?
      pure (wireSeq P.net (← Thin.expand P M n)))
  | ["verify",graph,hist,lim] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile hist
    output (do
      let P ← Compact.IO.parseInputText g
      let J ← Json.parse a
      let n ← ReplayJson.fromOpt "expected a nonnegative limit" lim.toNat?
      if checkWire P n J then pure (Json.mkObj [("accepted",toJson true)])
      else throw "history rejected")
  | args => run args
