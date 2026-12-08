import ThinSparseWire

open Lean BurningVerified HistoryIO Named Symbolic

def output (v : Except String Json) : IO UInt32 := do
  match v with
  | .ok j => IO.println j.compress; pure 0
  | .error e => IO.eprintln e; pure 1

def readPlan (P : GraphInput) (doc : String) (cert : Bool) : Except String (RunModelPlan P) :=
  if cert then Json.parse doc >>= Thin.verifyThinRunDoc P
  else do
    let M ← Compact.IO.parseCertText doc
    Thin.prepareRunModel P M

def query (P : GraphInput) (W : RunModelPlan P) (op : String) (args : List String) :
    Except String Json := do
  match op,args with
  | "center",[radius] =>
    let q ← ReplayJson.fromOpt "expected a nonnegative radius" radius.toNat?
    if q<P.m then pure (toJson (wireVertex P.net (W.center q))) else throw "radius outside the budget"
  | "point",[edge,pos] =>
    let e ← ReplayJson.fromOpt "expected a nonnegative corridor number" edge.toNat?
    let x ← ReplayJson.fromOpt "expected a nonnegative coordinate" pos.toNat?
    if H : e<P.c then
      match W.pointQuery ⟨e,H⟩ x with
      | none => throw "position is not in the ordinary uncovered interval"
      | some (q,v) =>
        pure (Json.mkObj [("radius",toJson q),("center",toJson (wireVertex P.net v))])
    else throw "invalid corridor number"
  | "fire",[lim] =>
    let l ← ReplayJson.fromOpt "expected a nonnegative vertex limit" lim.toNat?
    if l<P.net.numberVertices then throw "vertex expansion limit exceeded"
    else pure (wireSeq P.net (P.net.generateFrom P.m W.plan))
  | _,_ => throw "invalid query or argument count"

def main : List String → IO UInt32
  | ["plan",graph,model] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile model
    output (do
      let P ← Compact.IO.parseInputText g
      pure (writeRunDoc (← readPlan P a false)))
  | ["sparse-plan",graph,model] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile model
    output (do
      let P ← Compact.IO.parseInputText g
      pure (Thin.writeSparseDoc (← readPlan P a false)))
  | ["sparse-check",graph,plan] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile plan
    output (do
      let P ← Compact.IO.parseInputText g
      let J ← Json.parse a
      let _ ← Thin.verifySparseDoc P J
      pure (Json.mkObj [("accepted",toJson true)]))
  | "sparse"::op::graph::plan::args => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile plan
    output (do
      let P ← Compact.IO.parseInputText g
      let J ← Json.parse a
      query P (← Thin.verifySparseDoc P J) op args)
  | ["check",graph,plan] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile plan
    output (do
      let P ← Compact.IO.parseInputText g
      let _ ← readPlan P a true
      pure (Json.mkObj [("accepted",toJson true)]))
  | ["raw-fire",raw,model,limit] => do
    let g ← IO.FS.readFile raw
    let a ← IO.FS.readFile model
    output (do
      let lim ← ReplayJson.fromOpt "expected a nonnegative vertex limit" limit.toNat?
      thinRunFireText g a lim)
  | ["raw-plan",raw,model] => do
    let g ← IO.FS.readFile raw
    let a ← IO.FS.readFile model
    output (do
      let A ← readRawText g
      let M ← Compact.IO.parseCertText a
      if H : 0<A.names.size then
        let C := stageCompression (A.compress H)
        pure (writeRawRun C (← Thin.prepareRunModel C.compact M))
      else throw "the empty original graph needs no interval plan")
  | ["raw-check",raw,doc] => do
    let g ← IO.FS.readFile raw
    let a ← IO.FS.readFile doc
    output (do
      let A ← readRawText g
      let J ← Json.parse a
      if H : 0<A.names.size then
        let C := stageCompression (A.compress H)
        let _ ← checkRawRun C J
        pure (Json.mkObj [("accepted",toJson true)])
      else throw "the empty original graph needs no interval plan")
  | "model"::op::graph::model::args => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile model
    output (do
      let P ← Compact.IO.parseInputText g
      query P (← readPlan P a false) op args)
  | "cert"::op::graph::plan::args => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile plan
    output (do
      let P ← Compact.IO.parseInputText g
      query P (← readPlan P a true) op args)
  | _ => do
    IO.eprintln "usage: (plan|sparse-plan) GRAPH MODEL; (check|sparse-check) GRAPH PLAN; (model|cert|sparse) (center|point|fire) GRAPH INPUT ARGS; raw-plan RAW MODEL; raw-check RAW PLAN; raw-fire RAW MODEL LIMIT"
    pure 2
