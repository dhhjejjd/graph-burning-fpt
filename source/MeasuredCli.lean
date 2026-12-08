import FastSharp
import AffineSpatialSolver
import MeasuredOptimize
open Lean BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Fourier Symbolic.Refute.Transport Symbolic.Refute.Spatial
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace MeasuredCli

def main3 (file : String) (act : Numbered→Json) : IO UInt32 := do
  let s ← IO.FS.readFile file
  match Json.parse s >>= readMatrix with
  | .error e => do IO.eprintln e; pure 2
  | .ok A =>
    if A.width=3 && scopeCheck 3 A.rows then do IO.println (act A).compress; pure 0
    else do IO.eprintln "requires a scoped three-column matrix"; pure 2

def ratJson (x : ℚ) : Json := toJson [x.num,(x.den:ℤ)]

def nativeResult (A : Numbered) (fuel : ℕ) : Json :=
  if (completeProducer A).isSome then Json.mkObj [("status",toJson "rational-empty")]
  else if !boundsCheck A then Json.mkObj [("status",toJson "unbounded")]
  else
    match tryNative3 fuel A.rows with
    | none => Json.mkObj [("status",toJson "basis-miss-or-degenerate")]
    | some z =>
      let a := Lattice.primitiveNormal (vector3 z)
      let w := spatialWidth (vertices (A.rows.map rowData)) (castQ a)
      Json.mkObj [("status",toJson "minimum"),("direction",toJson (tupleList a)),("width",ratJson w)]

end MeasuredCli

def main : List String→IO UInt32
  | ["native",file,fuel] => do
    let some f := fuel.toNat? | pure 2
    MeasuredCli.main3 file (fun A=>MeasuredCli.nativeResult A f)
  | ["find",file,fuel,threshold] => do
    let some f := fuel.toNat? | pure 2
    let some k := threshold.toNat? | pure 2
    MeasuredCli.main3 file fun A=>
      if (completeProducer A).isSome || !boundsCheck A then Json.null else
        match fasterSpatial f A.rows k with
        | none => Json.null
        | some z => toJson (tupleList z)
  | ["solve",file,fuel] => do
    let some f := fuel.toNat? | pure 2
    MeasuredCli.main3 file fun A=>
      match solveFast67 f A.rows with
      | none => Json.null
      | some p => Json.mkObj [("certificate",proofJson p)]
  | ["elementary",file,fuel] => do
    let some f := fuel.toNat? | pure 2
    MeasuredCli.main3 file fun A=>
      match elementaryAll3 f A.rows with
      | none => Json.null
      | some (.inr p) => Json.mkObj [("certificate",proofJson p)]
      | some (.inl x) => Json.mkObj [("model",toJson x)]
  | ["optimize",file] => do
    match Named.acceleratedOptimizeText (← IO.FS.readFile file) with
    | .error e => do IO.eprintln e; pure 2
    | .ok j => do IO.println j.compress; pure 0
  | _ => pure 2
