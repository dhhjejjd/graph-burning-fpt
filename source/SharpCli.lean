import SharpOptimize
import SharpSpatial
open Lean BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Fourier Symbolic.Refute.Transport
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace SharpCli

def showResult (r : Except String Json) : IO UInt32 :=
  match r with
  | .ok x => do IO.println x.compress; pure 0
  | .error e => do IO.eprintln e; pure 2

def matrix (n : ℕ) (file : String) (act : Numbered→Json) : IO UInt32 := do
  let s ← IO.FS.readFile file
  showResult (do
    let A ← Json.parse s >>= readMatrix
    if A.width=n && scopeCheck n A.rows then pure (act A)
    else .error "wrong width or unscoped matrix")

def certificate (p : Option Proof) : Json :=
  match p with
  | none => Json.null
  | some q => Json.mkObj [("certificate",proofJson q)]

def rational (x : ℚ) : Json := toJson [x.num,(x.den:ℤ)]

open Planar in
def planarStatus (A : Numbered) : Json :=
  if (completeProducer A).isSome then Json.mkObj [("status",toJson "rational-empty")]
  else if !Spatial.boundsCheck A then Json.mkObj [("status",toJson "unbounded")]
  else
    let c := bestNormal A.rows
    let ps := verticesOf A.rows
    let T := maxTriangle ps
    let g := if 0<T.resolving then rational (planarWidth ps (metricFrame T).u) else Json.null
    Json.mkObj [("status",toJson "minimum"),("direction",toJson [c.1,c.2]),
      ("width",rational (planarWidth ps c)),("firstGaussWidth",g)]

end SharpCli

def main : List String→IO UInt32
  | ["width2",file] => SharpCli.matrix 2 file SharpCli.planarStatus
  | ["solve2",file] => SharpCli.matrix 2 file (fun A=>SharpCli.certificate (sharpPlane A.rows))
  | ["solve3",file] => SharpCli.matrix 3 file (fun A=>SharpCli.certificate (Spatial.solve67 A.rows))
  | ["direction3",file] => SharpCli.matrix 3 file (fun A=>
    match Spatial.widthStatus A.rows 4 with
    | .rationalEmpty => Json.mkObj [("status",toJson "rational-empty")]
    | .unbounded => Json.mkObj [("status",toJson "unbounded")]
    | .noShort => Json.mkObj [("status",toJson "no-short-direction")]
    | .narrow a => Json.mkObj [("status",toJson "narrow"),("direction",toJson (Spatial.tupleList a))])
  | ["optimize",file] => do
    SharpCli.showResult (Named.sharpOptimizeText (← IO.FS.readFile file))
  | _ => do
    IO.eprintln "width2|solve2|direction3|solve3 matrix.json; optimize raw-graph.json"
    pure 2
