import AuxTotal
set_option maxHeartbeats 4500000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

structure SplitPlan (n : Nat) where
  dir : Fin (n+1)→ℤ
  lo : ℤ
  levels : ℕ

abbrev PlanOracle := (n : ℕ)→List Row→Option (SplitPlan n)
abbrev LeafOracle := Numbered→Option (List Use)

def checkedLeaf (leaf : LeafOracle) (A : Numbered) : Option Proof := do
  let us ← leaf A
  let p := Proof.close us
  if checkNumbered A p then some p else none

theorem checkedLeaf_sound (leaf : LeafOracle) (A : Numbered) (p : Proof)
    (H : checkedLeaf leaf A=some p) :
    (∃ us,p=.close us) ∧ checkNumbered A p=true := by
  obtain ⟨us,_,H⟩ := Option.bind_eq_some_iff.mp H
  dsimp only at H
  split at H
  · rename_i J
    cases H
    exact ⟨⟨_,rfl⟩,J⟩
  · contradiction

def boundedTree (cap : ℕ→ℕ) (plan : PlanOracle) (leaf : LeafOracle) :
    (n : ℕ)→List Row→Option Proof
  | 0,base => checkedLeaf leaf ⟨0,base⟩
  | n+1,base =>
    match checkedLeaf leaf ⟨n+1,base⟩ with
    | some p => some p
    | none => do
      let P ← plan n base
      if P.levels≤cap (n+1) then do
        let l ← leaf ⟨n+1,low (denseTerms P.dir) (P.lo-1)::base⟩
        let r ← leaf ⟨n+1,windowEnd P.dir base P.lo P.levels⟩
        let ps ← (windowChildren P.dir base P.lo P.levels).mapM (fun A=>boundedTree cap plan leaf n A.rows)
        pureWindowN P.dir base P.lo l r ps
      else none

def leavesBudget (cap : ℕ→ℕ) : ℕ→ℕ
  | 0=>1
  | n+1 => (cap (n+1)+2)*leavesBudget cap n

theorem leavesBudget_pos (cap : ℕ→ℕ) (n : ℕ) : 0<leavesBudget cap n := by
  induction n with
  | zero => simp [leavesBudget]
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem mapM_uniform_leaves {α : Type*} (f : α→Option Proof) (xs : List α) (ps : List Proof)
    (H : xs.mapM f=some ps) (K : ℕ)
    (B : ∀ x∈xs,∀ p,f x=some p → (proofShape p).leaves≤K) :
    leafSum ps≤ps.length*K := by
  induction xs generalizing ps with
  | nil => cases H; simp [leafSum]
  | cons a as ih =>
    simp only [List.mapM_cons] at H
    obtain ⟨p,P,H⟩ := Option.bind_eq_some_iff.mp H
    obtain ⟨ps',Q,H⟩ := Option.bind_eq_some_iff.mp H
    cases H
    have J := B a (by simp) p P
    have L := ih ps' Q (fun x X=>B x (List.mem_cons_of_mem _ X))
    simp only [leafSum,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul] at L ⊢
    omega

theorem pure_nodes_twice {p : Proof} (H : purePlanarTree p=true) :
    (proofShape p).nodes+1=2*(proofShape p).leaves := by
  induction p with
  | close _ => rfl
  | point x y => contradiction
  | cut xs d p ih => contradiction
  | split ts k left right ihL ihR =>
    obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp H
    simp only [proofShape,Shape.nodes,Shape.leaves]
    have P := ihL A
    have Q := ihR B
    omega

theorem boundedTree_checked (cap : ℕ→ℕ) (plan : PlanOracle) (leaf : LeafOracle)
    (n : ℕ) (base : List Row) (p : Proof) (H : boundedTree cap plan leaf n base=some p) :
    checkNumbered ⟨n,base⟩ p=true ∧ purePlanarTree p=true ∧
      (proofShape p).leaves≤leavesBudget cap n ∧
      (proofShape p).nodes+1≤2*leavesBudget cap n := by
  suffices G : checkNumbered ⟨n,base⟩ p=true ∧ purePlanarTree p=true ∧
      (proofShape p).leaves≤leavesBudget cap n by
    exact ⟨G.1,G.2.1,G.2.2,(pure_nodes_twice G.2.1).trans_le (Nat.mul_le_mul_left 2 G.2.2)⟩
  induction n generalizing base p with
  | zero =>
    obtain ⟨⟨us,rfl⟩,Q⟩ := checkedLeaf_sound leaf ⟨0,base⟩ p H
    exact ⟨Q,rfl,le_rfl⟩
  | succ n ih =>
    unfold boundedTree at H
    split at H
    · rename_i x E
      cases H
      obtain ⟨⟨us,rfl⟩,Q⟩ := checkedLeaf_sound leaf ⟨n+1,base⟩ p E
      exact ⟨Q,rfl,Nat.succ_le_of_lt (leavesBudget_pos cap _)⟩
    · obtain ⟨P,_,H⟩ := Option.bind_eq_some_iff.mp H
      split at H
      · rename_i Cap
        obtain ⟨l,_,H⟩ := Option.bind_eq_some_iff.mp H
        obtain ⟨r,_,H⟩ := Option.bind_eq_some_iff.mp H
        obtain ⟨ps,F,H⟩ := Option.bind_eq_some_iff.mp H
        obtain ⟨A,B,L,_⟩ := pureWindowN_checked _ _ _ _ _ _ _ H
        refine ⟨A,B,?_⟩
        have J := mapM_length _ _ _ F
        rw [children_length] at J
        have U := mapM_uniform_leaves _ _ _ F (leavesBudget cap n) (fun x _ q E=>(ih x.rows q E).2.2)
        have R := Nat.mul_le_mul_right (leavesBudget cap n) Cap
        have V : 0<leavesBudget cap n := leavesBudget_pos cap n
        rw [L,leavesBudget,Nat.add_mul,J] at *
        omega
      · contradiction

#print axioms boundedTree_checked
end BurningVerified.Symbolic.Refute.Transport
