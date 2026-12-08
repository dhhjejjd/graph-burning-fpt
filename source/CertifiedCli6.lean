import CertifiedOptimize6
import LLLStepCount
open Lean BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Fourier Symbolic.Refute.Transport Symbolic.Refute.Spatial
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace CertifiedCli6

def withMatrix3 (file : String) (act : Numbered→Json) : IO UInt32 := do
  match Json.parse (← IO.FS.readFile file) >>= readMatrix with
  | .error e => do IO.eprintln e; pure 2
  | .ok A =>
    if A.width=3 && scopeCheck 3 A.rows then do IO.println (act A).compress; pure 0
    else do IO.eprintln "requires a scoped three-column matrix"; pure 2

def answerJSON : Option Planar.Answer → Json
  | none => Json.null
  | some (.inl ys) => Json.mkObj [("model",toJson ys)]
  | some (.inr p) => Json.mkObj [("certificate",proofJson p)]

def minimumWire (A : Numbered) : Json :=
  if (completeProducer A).isSome then Json.mkObj [("status",toJson "rational-empty")]
  else if !boundsCheck A then Json.mkObj [("status",toJson "unbounded")]
  else
    match nativeMinimum3 A.rows with
    | none => Json.null
    | some a =>
      let w := spatialWidth (vertices (A.rows.map rowData)) (castQ a)
      Json.mkObj [("status",toJson "minimum"),("direction",toJson (tupleList a)),
        ("width",toJson [w.num,(w.den:ℤ)])]

/-- Diagnostics from the actual step function related to lllPropose by theorem. -/
def traceLLL (T : Tet) : ℕ → Bool → Basis3 → ℕ → ℕ → ℕ → Json
  | 0,_,_,steps,a,b => Json.mkObj [("finished",toJson false),("steps",toJson steps),
      ("swap12",toJson a),("swap23",toJson b),("budget",toJson (lllBudget T))]
  | fuel+1,s,U,steps,a,b =>
    match lllStep T s U with
    | .inl V => Json.mkObj [("finished",toJson (basisCheck V && metricCheck3 (metricOf T V))),
        ("steps",toJson (steps+1)),("swap12",toJson a),("swap23",toJson b),
        ("budget",toJson (lllBudget T)),("det",toJson V.det)]
    | .inr (t,V) =>
      if t then traceLLL T fuel t V (steps+1) a b
      else if s then traceLLL T fuel t V (steps+1) a (b+1)
      else traceLLL T fuel t V (steps+1) (a+1) b

end CertifiedCli6

def main : List String → IO UInt32
  | ["plane",file] => do
    match Json.parse (← IO.FS.readFile file) >>= readMatrix with
    | .error e => do IO.eprintln e; pure 2
    | .ok A =>
      if A.width=2 && scopeCheck 2 A.rows then do
        IO.println (CertifiedCli6.answerJSON (Planar.solvePlanar6 A)).compress
        pure 0
      else do IO.eprintln "requires a scoped two-column matrix"; pure 2
  | ["minimum",file] => CertifiedCli6.withMatrix3 file CertifiedCli6.minimumWire
  | ["elementary",file] => CertifiedCli6.withMatrix3 file fun A =>
    CertifiedCli6.answerJSON (adjustedNative6 A.rows)
  | ["sharp",file] => CertifiedCli6.withMatrix3 file fun A =>
    CertifiedCli6.answerJSON ((solveCertified67 A.rows).map .inr)
  | ["trace",file] => CertifiedCli6.withMatrix3 file fun A =>
    let T := bestTet (vertices (A.rows.map rowData))
    if T.score=0 then Json.null else CertifiedCli6.traceLLL T (lllBudget T) false identity3 0 0 0
  | ["optimize",file] => do
    match Named.certifiedOptimizeText6 (← IO.FS.readFile file) with
    | .error e => do IO.eprintln e; pure 2
    | .ok j => do IO.println j.compress; pure 0
  | _ => do
    IO.eprintln "minimum|elementary|sharp|trace matrix.json; optimize graph.json"
    pure 2
