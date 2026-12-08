import ActualPlanHeight
open Lean BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Transport Symbolic.Refute.Lattice
set_option maxHeartbeats 0

namespace HeightSmoke61

def fibPair : ℕ→ℕ×ℕ
  | 0 => (0,1)
  | k+1 => let p := fibPair k; (p.2,p.1+p.2)

def absHeight (z : ℤ) : ℕ := z.natAbs.log2+1

def vecHeight {n : ℕ} (a : Fin n→ℤ) : ℕ :=
  ((List.finRange n).map fun i=>absHeight (a i)).foldl max 0

def verify (b : Bool) (m : String) : IO Unit :=
  if b then pure () else throw (IO.userError m)

def smoke : IO Unit := do
  let p := fibPair 600
  let r : ℤ := -(p.1:ℤ)
  let s : ℤ := p.2
  verify (decide (r.gcd s=1)) "consecutive Fibonacci not coprime"
  verify (decide ((r.gcdA s).natAbs≤max 1 s.natAbs ∧ (r.gcdB s).natAbs≤max 1 r.natAbs))
    "Bezout bound failed"
  verify (decide (r*r.gcdA s+s*r.gcdB s=1)) "wrong Bezout equality"
  let a : Fin 5→ℤ := ![r,0,s,-1,0]
  let x : Fin 5→ℤ := ![10^100,-17,513,-(10^90),3]
  let A := vecHeight a
  let X := vecHeight x
  let y := normalForm a x
  let recovered := (normalForm a).symm y
  verify ((List.finRange 5).all fun j=>decide (recovered j=x j)) "roundtrip failed"
  let Y := max (absHeight y.1) (vecHeight y.2)
  verify (decide (Y≤4*(A+1)+X+1)) "forward magnitude bound failed"
  let parent := denseRow x (-(10^300))
  let k : ℤ := 10^220
  let child := childRow a k parent
  let before := max X (absHeight parent.rhs)
  let after := max (vecHeight fun j : Fin 4=>coeffOf 4 child.terms j) (absHeight child.rhs)
  verify (decide (after≤sliceHeight 4 before A (absHeight k)+1)) "actual row-height bound failed"
  IO.println <| (Json.mkObj [("inputDirectionBits",toJson A),("inputRowBits",toJson before),
    ("actualChildBits",toJson after),("childBoundExponent",toJson (sliceHeight 4 before A (absHeight k)))]).compress

end HeightSmoke61

def main : IO Unit := HeightSmoke61.smoke
