import PlanarGauss
import PlaneWindow
set_option maxHeartbeats 2700000

namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

abbrev Q2 := ℚ×ℚ
abbrev QRow := ℤ×ℤ×ℤ

def subQ (p q : Q2) : Q2 := (p.1-q.1,p.2-q.2)
def detQ (p q : Q2) : ℚ := p.1*q.2-p.2*q.1
def linZQ (p : Z2) (q : Q2) : ℚ := (p.1:ℚ)*q.1+(p.2:ℚ)*q.2

def rowData (r : Row) : QRow := (coeff 0 r.terms,coeff 1 r.terms,r.rhs)

def meets (rows : List QRow) (p : Q2) : Bool :=
  rows.all fun (a,b,c) => decide ((a:ℚ)*p.1+(b:ℚ)*p.2≤(c:ℚ))

def intersect (r s : QRow) : Option Q2 :=
  let (a,b,c) := r
  let (d,e,f) := s
  let det := a*e-b*d
  if det=0 then none else some (((c*e-b*f:ℤ):ℚ)/(det:ℚ),((a*f-c*d:ℤ):ℚ)/(det:ℚ))

def vertices (rows : List QRow) : List Q2 :=
  ((rows.flatMap fun r=> rows.filterMap (intersect r)).filter (meets rows)).eraseDups

structure Tri where
  first : Q2
  second : Q2
  third : Q2
  resolving : ℚ
  deriving Repr

def mkTri (p q r : Q2) : Tri :=
  ⟨p,q,r,abs (detQ (subQ q p) (subQ r p))⟩

def triangles (points : List Q2) : List Tri :=
  points.flatMap fun p=>points.flatMap fun q=>points.map (mkTri p q)

def chooseTri (a b : Tri) : Tri := if a.resolving<b.resolving then b else a

def emptyTri : Tri := ⟨(0,0),(0,0),(0,0),0⟩

def maxTriangle (points : List Q2) : Tri :=
  (triangles points).foldl chooseTri emptyTri

def denom4 (p q : Q2) : ℕ := p.1.den*p.2.den*q.1.den*q.2.den

def scaleQ (d : ℕ) (q : ℚ) : ℤ := q.num*((d/q.den:ℕ):ℤ)
def toZ (d : ℕ) (p : Q2) : Z2 := (scaleQ d p.1,scaleQ d p.2)

def vectorAt (p : Z2) (i : Fin 2) : ℤ := if i.val=0 then p.1 else p.2

def primitivePair (p : Z2) : Z2 :=
  let a := primitiveNormal (vectorAt p)
  (a 0,a 1)

def rounded (q : ℚ) : ℤ := (q+1/2).floor

def untranspose (a b : Z2) (x y : ℤ) : Z2 :=
  let d := detZ a b
  ((x*b.2-a.2*y)/d,(a.1*y-x*b.1)/d)

def triangleProposal (t : Tri) : Z2×Option (List ℤ) :=
  let v := subQ t.second t.first
  let w := subQ t.third t.first
  let a := (v.1,w.1)
  let b := (v.2,w.2)
  let d := denom4 a b
  let s := gauss (Frame.initial (toZ d a) (toZ d b))
  let center : Q2 := (t.first.1+(v.1+w.1)/4,t.first.2+(v.2+w.2)/4)
  let x := rounded (linZQ s.u center)
  let y := rounded (linZQ s.v center)
  let m := untranspose s.u s.v x y
  (s.u,if 64*((d:ℤ)^2)≤3*sqZ s.p then some [m.1,m.2] else none)

def lineNormal (p q : Q2) : Z2 :=
  let d := subQ q p
  let r : Q2 := (-d.2,d.1)
  primitivePair (toZ (r.1.den*r.2.den) r)

def pointProposal (p : Q2) : Z2×Option (List ℤ) :=
  ((1,0),some [p.1.floor,p.2.floor])

def chooseFromPolygon (ps : List Q2) : Option (Z2×Option (List ℤ)) :=
  match ps with
  | [] => none
  | [p] => some (pointProposal p)
  | p::q::rs =>
    let T := maxTriangle (p::q::rs)
    if 0<T.resolving then some (triangleProposal T) else some (lineNormal p q,none)

def oneSliceModel (a : Fin 2→ℤ) (base : List Row) (k : ℤ) : Option (List ℤ) := do
  let S := childSystem a k (activeRows a k base)
  let b := scalarBand 0 S.rows
  let (l,u) ← b.finiteLevels
  if !b.empty && decide (l≤u) && check S [l] then
    let xs := recoverModel a k [l]
    if check ⟨2,base⟩ xs then some xs else none
  else none

def sliceModels (a : Fin 2→ℤ) (base : List Row) : Option (List ℤ) := do
  let b := normalBand base a
  let (l,u) ← b.finiteLevels
  let n := windowCount l u
  if n≤14 then
    ((List.range n).findSome? fun i : ℕ=>oneSliceModel a base (l+(i:ℤ)))
  else none

abbrev Answer := List ℤ ⊕ Proof

def tagChecked (A : Numbered) : Answer→Bool
  | .inl xs => check A xs
  | .inr p => checkNumbered A p

def proposeCandidate (rows : List Row) : Option Answer :=
  let A : Numbered := ⟨2,rows⟩
  match completeProducer A with
  | some p => some (.inr p)
  | none => do
    -- Exclude rationally unbounded inputs, even those with some vertices.
    let _ ← (normalBand rows (axisAt (0:Fin 2))).finiteLevels
    let _ ← (normalBand rows (axisAt (1:Fin 2))).finiteLevels
    let (c,m) ← chooseFromPolygon (vertices (rows.map rowData))
    let a := vectorAt c
    let m' := m.filter (fun xs=>check A xs)
    match m'.orElse (fun _=>sliceModels a rows) with
    | some xs => some (.inl xs)
    | none => (planarWithDirection a rows).map .inr

def purePlanarTree : Proof→Bool
  | .close _ => true
  | .split _ _ l r => purePlanarTree l && purePlanarTree r
  | _ => false

def budgetOkay : Answer→Bool
  | .inl _ => true
  | .inr p => purePlanarTree p && decide ((proofShape p).leaves≤30 ∧ (proofShape p).nodes≤59)

def solvePlanar (A : Numbered) : Option Answer := do
  if A.width=2 && scopeCheck A.width A.rows then
    let r ← proposeCandidate A.rows
    if tagChecked A r && budgetOkay r then some r else none
  else none

theorem solvePlanar_accept (A : Numbered) (r : Answer) (H : solvePlanar A=some r) :
    tagChecked A r=true ∧ budgetOkay r=true := by
  unfold solvePlanar at H
  split at H
  · cases P : proposeCandidate A.rows with
    | none => simp [P] at H
    | some c =>
      simp [P] at H
      rcases H with ⟨G,rfl⟩
      exact G
  · contradiction

theorem solvePlanar_checked (A : Numbered) (r : Answer) (H : solvePlanar A=some r) :
    tagChecked A r=true := (solvePlanar_accept A r H).1

theorem solvePlanar_budget (A : Numbered) (p : Proof) (H : solvePlanar A=some (.inr p)) :
    purePlanarTree p=true ∧ (proofShape p).leaves≤30 ∧ (proofShape p).nodes≤59 := by
  have B := (solvePlanar_accept A _ H).2
  simpa [budgetOkay,Bool.and_eq_true] using B

theorem solvePlanar_refutes (A : Numbered) (p : Proof) (H : solvePlanar A=some (.inr p)) :
    ¬∃ xs,check A xs=true := checkNumbered_sound A p (solvePlanar_checked A _ H)

#print axioms solvePlanar_checked
#print axioms solvePlanar_refutes
#print axioms solvePlanar_budget
end BurningVerified.Symbolic.Refute.Planar
