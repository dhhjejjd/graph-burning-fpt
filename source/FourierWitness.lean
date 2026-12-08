import EqualitySplit
import RefuteBranchComplete
set_option maxHeartbeats 1000000

namespace BurningVerified.Symbolic.Refute.Fourier

structure Trace where
  row : Row
  uses : List Use

def canonical (r : Row) : Row :=
  ⟨((normalize r.terms).filter (fun (_,a) => a≠0)).mergeSort
    (fun a b => decide (a.1≤b.1)),r.rhs⟩

def addUse (u : Use) : List Use → List Use
  | [] => [u]
  | t::ts => if t.1=u.1 then (t.1,t.2+u.2)::ts else t::addUse u ts

def joinUses (a b : ℕ) (xs ys : List Use) : List Use :=
  (ys.map fun (i,c) => (i,b*c)).foldl (fun acc (i,c) => addUse (i,c) acc)
    (xs.map fun (i,c) => (i,a*c))

def seed (rs : List Row) : List Trace :=
  rs.zipIdx |>.map fun (r,i) => ⟨canonical r,[(i,1)]⟩

def upsert (r : Trace) : List Trace → List Trace
  | [] => [r]
  | a::as =>
    if r.row.terms=a.row.terms then
      (if r.row.rhs<a.row.rhs then r else a)::as
    else a::upsert r as

def dedup (T : List Trace) : List Trace := T.foldl (fun as r => upsert r as) []

def mix (j : ℕ) (P N : Trace) : Trace :=
  let a := (coeff j P.row.terms).toNat
  let b := (-coeff j N.row.terms).toNat
  let g := a.gcd b
  let a := a/g
  let b := b/g
  ⟨canonical ⟨scale b P.row.terms ++ scale a N.row.terms,b*P.row.rhs+a*N.row.rhs⟩,
    joinUses b a P.uses N.uses⟩

def limits (j : ℕ) (T : List Trace) : List Trace × List Trace × List Trace :=
  T.foldr (fun e (z,p,n) =>
    let a := coeff j e.row.terms
    if 0<a then (z,e::p,n) else if a<0 then (z,p,e::n) else (e::z,p,n)) ([],[],[])

def product (l : List Trace × List Trace × List Trace) : ℕ :=
  l.2.1.length*l.2.2.length

def pivot (T : List Trace) (js : List ℕ) : Option (ℕ × (List Trace × List Trace × List Trace)) :=
  js.foldl (fun best j =>
    let t := limits j T
    match best with
    | none => some (j,t)
    | some (_,u) => if product t < product u then some (j,t) else best) none

/-- Resource caps are search limits, never feasibility claims. In particular a
    failed rational search is not proof of an integer model. -/
def tryList (cap : ℕ) : ℕ → List ℕ → List Trace → Option (List Use)
  | fuel,js,ts =>
    match ts.find? (fun T => T.row.terms.isEmpty && decide (T.row.rhs<0)) with
    | some T => some T.uses
    | none =>
      match fuel with
      | 0 => none
      | f+1 =>
        match pivot ts js with
        | none => none
        | some (j,z,p,n) =>
          if z.length+p.length*n.length>cap then none
          else
            tryList cap f (js.erase j)
              (dedup (p.foldl (fun acc a => n.foldl (fun acc b => upsert (mix j a b) acc) acc) z))

def propose (cap : ℕ) (A : Numbered) : Option Proof :=
  (tryList cap A.width (List.range A.width) (dedup (seed A.rows))).map Proof.close

def checkProposal (A : Numbered) (p : Option Proof) : Option Proof :=
  p.filter (checkTree A.width A.rows)

theorem checkProposal_sound (A : Numbered) (p : Option Proof) (q : Proof)
    (H : checkProposal A p=some q) : checkTree A.width A.rows q=true := by
  cases p with
  | none => simp [checkProposal] at H
  | some P =>
    simp [checkProposal] at H
    exact H.2

def certified (cap : ℕ) (A : Numbered) : Option Proof :=
  checkProposal A (propose cap A)

theorem certified_sound (cap : ℕ) (A : Numbered) (q : Proof)
    (H : certified cap A=some q) : checkTree A.width A.rows q=true :=
  checkProposal_sound A _ q H

def scaleGCD (r : Row) : ℕ :=
  (canonical r).terms.foldl (fun g (_,a) => g.gcd a.natAbs) 0

def proposeOpposite (A : Numbered) : Option Proof :=
  A.rows.zipIdx.findSome? fun (r,i) =>
    let d := scaleGCD r
    if 0<d && r.rhs%(d:ℤ)≠0 && r.terms.all (fun t => decide (t.2%(d:ℤ)=0)) then
      let opposite : Row := ⟨scale (-1) r.terms,-r.rhs⟩
      (A.rows.zipIdx.find? fun (s,_) => decide (s=opposite)).map fun (_,j) =>
        exactEquationProof r.terms r.rhs d i j
    else none

def proposeCuts (cap : ℕ) (A : Numbered) : Option Proof :=
  (A.rows.zipIdx.findSome? fun (r,i) =>
    let d := scaleGCD r
    if 1<d then do
      let cut ← roundRow d r
      let p ← certified cap ⟨A.width,cut::A.rows⟩
      pure (.cut [(i,1)] d p)
    else none)

def certifiedWithCuts (cap : ℕ) (A : Numbered) : Option Proof :=
  match certified cap A with
  | some p => some p
  | none => checkProposal A ((proposeOpposite A).orElse (fun _ => proposeCuts cap A))

theorem certifiedWithCuts_sound (cap : ℕ) (A : Numbered) (p : Proof)
    (H : certifiedWithCuts cap A=some p) : checkTree A.width A.rows p=true := by
  unfold certifiedWithCuts at H
  split at H
  · rename_i P E
    cases H
    exact certified_sound cap A _ E
  · exact checkProposal_sound A _ _ H

def solveWithFourier (cap : ℕ) (A : Numbered) (B : ℕ→ℕ) : Answer :=
  match certifiedWithCuts cap (addBox A B) with
  | some p => .refutation p
  | none => solveBoxBranch A B

theorem solveWithFourier_valid (cap : ℕ) (A : Numbered) (B : ℕ→ℕ)
    (W : wellScoped A.width A.rows) :
    (solveWithFourier cap A B).valid A.width (addBox A B).rows := by
  unfold solveWithFourier
  split
  · rename_i p E
    exact certifiedWithCuts_sound cap _ p E
  · exact solveBoxBranch_valid A B W

#print axioms solveWithFourier_valid
end BurningVerified.Symbolic.Refute.Fourier
