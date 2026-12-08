import AxisBounds
import WidthOptimize

open Lean BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Fourier Symbolic.Refute.Transport Symbolic.Refute.Spatial
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace WidthCli

def answerJson (a : Planar.Answer) : Json :=
  match a with
  | .inl xs => Json.mkObj [("model",toJson xs)]
  | .inr p => Json.mkObj [("certificate",proofJson p)]

def io3 (file : String) (act : Numbered→Except String Json) : IO UInt32 := do
  match (Json.parse (← IO.FS.readFile file) >>= readMatrix) >>= fun a=>
      if a.width=3 && scopeCheck 3 a.rows then act a else .error "requires three scoped columns" with
  | .ok j => IO.println j.compress; pure 0
  | .error e => IO.eprintln e; pure 2

def capOf (s : String) : Except String ℕ :=
  match s.toNat? with
  | some (k+1) => .ok (k+1)
  | _ => .error "invalid positive integer width threshold"

end WidthCli

def main : List String→IO UInt32
  | ["direction",file,cap] => WidthCli.io3 file fun a=>do
    let k ← WidthCli.capOf cap
    let (status,dir) := match widthStatus a.rows k with
      | .rationalEmpty => ("rational-empty",Json.null)
      | .unbounded => ("unbounded",Json.null)
      | .noShort => ("no-short-direction",Json.null)
      | .narrow z => ("narrow",toJson (tupleList z))
    pure (Json.mkObj [("status",toJson status),("direction",dir)])
  | ["solve-width",file,cap] => WidthCli.io3 file fun a=>do
    let k ← WidthCli.capOf cap
    pure (match solveByWidth k a.rows with
      | none => Json.null
      | some r => WidthCli.answerJson r)
  | ["optimize",file] => do
    match Named.widthOptimizeText (← IO.FS.readFile file) with
    | .ok j => IO.println j.compress; pure 0
    | .error e => IO.eprintln e; pure 2
  | _ => do
    IO.eprintln "direction|solve-width matrix.json threshold; optimize graph.json"
    pure 2
