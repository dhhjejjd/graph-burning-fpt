import FastRunWire

open Lean BurningVerified HistoryIO Named Symbolic FastRecovery

def outputFast (v : Except String Json) : IO UInt32 := do
  match v with
  | .ok j => IO.println j.compress; pure 0
  | .error e => IO.eprintln e; pure 1

def queryFast (P : GraphInput) (W : RunModelPlan P) (op : String) (args : List String) :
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
  | ["plan",graph,projection] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile projection
    outputFast (do
      let P ← Compact.IO.parseInputText g
      fastProjectionPlan P (← Json.parse a))
  | ["check",graph,plan] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile plan
    outputFast (do
      let P ← Compact.IO.parseInputText g
      let _ ← Thin.verifySparseDoc P (← Json.parse a)
      pure (Json.mkObj [("accepted",toJson true)]))
  | "query"::op::graph::plan::args => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile plan
    outputFast (do
      let P ← Compact.IO.parseInputText g
      queryFast P (← Thin.verifySparseDoc P (← Json.parse a)) op args)
  | ["raw-plan",graph,proj] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile proj
    outputFast (do
      let raw ← readRawText g
      if H : 0<raw.names.size then
        let C := stageCompression (raw.compress H)
        fastRawProjectionPlan C (← Json.parse a)
      else throw "the empty original graph needs no interval plan")
  | ["raw-check",graph,plan] => do
    let g ← IO.FS.readFile graph
    let a ← IO.FS.readFile plan
    outputFast (do
      let raw ← readRawText g
      if H : 0<raw.names.size then
        let C := stageCompression (raw.compress H)
        let _ ← checkRawRun C (← Json.parse a)
        pure (Json.mkObj [("accepted",toJson true)])
      else throw "the empty original graph needs no interval plan")
  | _ => do IO.eprintln "usage: plan|check|query|raw-plan|raw-check ..."; pure 2
