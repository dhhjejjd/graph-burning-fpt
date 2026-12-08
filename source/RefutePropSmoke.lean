import RefuteBranchComplete

namespace BurningVerified.Symbolic.Refute

def negativeFloorExample : Numbered :=
  ⟨1,[⟨[(0,-2)],-1⟩]⟩

def mixedExample : Numbered :=
  ⟨2,[⟨[(0,2),(0,-1),(1,1)],1⟩,lowerRow 0 1]⟩

def conflictExample : Numbered :=
  ⟨2,[⟨[(0,2),(0,-1),(1,1)],1⟩,lowerRow 0 1,lowerRow 1 1]⟩

def fractionalExample : Numbered :=
  ⟨2,[⟨[(0,1),(1,1)],1⟩,⟨[(0,-1),(1,-1)],-1⟩,
      ⟨[(0,1),(1,-1)],0⟩,⟨[(0,-1),(1,1)],0⟩]⟩

def checksFloor : Bool :=
  match sweepBox negativeFloorExample (fun _ => 2) with
  | .stalled _ L hs => decide ((L 0).lo.val=1 ∧ hs.length=1)
  | _ => false

def checksMixed : Bool :=
  match sweepBox mixedExample (fun _ => 2) with
  | .stalled _ L hs => decide ((L 0).lo.val=1 ∧ (L 1).hi.val=0 ∧ 1 < hs.length)
  | _ => false

def checksConflict : Bool :=
  match sweepBox conflictExample (fun _ => 2) with
  | .closed p => checkNumbered (addBox conflictExample (fun _ => 2)) p
  | _ => false

def checksLimit : Bool :=
  match sweepBox fractionalExample (fun _ => 1) with
  | .stalled _ _ _ => true
  | _ => false

set_option maxRecDepth 8192 in
theorem small_propagation_examples :
    checksFloor=true ∧ checksMixed=true ∧ checksConflict=true ∧ checksLimit=true := by
  decide

/-- Stalling does not imply feasibility: four integer rows say x+y=1
and x=y, hence 2*x=1. Propagation alone can stop at this example. -/
theorem fractionalExample_no_integer (v : ℕ → ℤ) :
    ¬∀ r∈fractionalExample.rows,r.holds v := by
  intro H
  have A := H ⟨[(0,1),(1,1)],1⟩ (by simp [fractionalExample])
  have B := H ⟨[(0,-1),(1,-1)],-1⟩ (by simp [fractionalExample])
  have C := H ⟨[(0,1),(1,-1)],0⟩ (by simp [fractionalExample])
  have D := H ⟨[(0,-1),(1,1)],0⟩ (by simp [fractionalExample])
  simp [SparseRow.holds,dot] at A B C D
  omega

def clearsFractional : Bool :=
  match solveBoxBranch fractionalExample (fun _ => 1) with
  | .refutation p => checkNumbered (addBox fractionalExample (fun _ => 1)) p
  | _ => false

set_option maxRecDepth 8192 in
theorem branching_clears_fractional : clearsFractional=true := by
  decide

#print axioms small_propagation_examples
#print axioms fractionalExample_no_integer
#print axioms branching_clears_fractional
end BurningVerified.Symbolic.Refute
