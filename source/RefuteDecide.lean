import RefuteBranchComplete
import RefuteBoxIO

namespace BurningVerified.Symbolic.Refute
open Compact HistoryIO Corridors

def solveCase (P : GraphInput) (C : Choice P.h P.c) : Answer :=
  let names := labels (caseRows P.net P.m C)
  solveBoxBranch (caseNumbered P.net P.m C) (fun j => ((names[j]?).map (varBound P.net P.m)).getD 0)

theorem solveCase_valid (P : GraphInput) (C : Choice P.h P.c) :
    (solveCase P C).valid (boxCase P.net P.m C).width (boxCase P.net P.m C).rows :=
  solveBoxBranch_valid _ _ (fun r R t T => column_valid (caseRows P.net P.m C) R T)

def solveCases (P : GraphInput) : List (Choice P.h P.c) → ModelCert ⊕ List Proof
  | [] => .inr []
  | C::Cs =>
    match solveCase P C with
    | .model xs => .inl ⟨0,xs⟩
    | .refutation proof =>
      match solveCases P Cs with
      | .inl M => .inl ⟨M.branch+1,M.values⟩
      | .inr proofs => .inr (proof::proofs)

def CasesValid (P : GraphInput) (cs : List (Choice P.h P.c)) : ModelCert ⊕ List Proof → Prop
  | .inl M => ∃ N, (cs.map (caseNumbered P.net P.m))[M.branch]?=some N ∧
      Symbolic.check N M.values=true
  | .inr ps => scan (boxCase P.net P.m) cs ps=true

theorem solveCases_valid (P : GraphInput) (cs : List (Choice P.h P.c)) :
    CasesValid P cs (solveCases P cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have V := solveCase_valid P c
    unfold solveCases
    split
    · rename_i xs E
      rw [E] at V
      have X : Symbolic.check (boxCase P.net P.m c) xs=true := V
      exact ⟨_,rfl,((check_addBox_iff _ _ _).mp X).1⟩
    · rename_i p E
      rw [E] at V
      split
      · rename_i M J
        rw [J] at ih
        obtain ⟨A,F,H⟩ := ih
        exact ⟨A,F,H⟩
      · rename_i ps J
        rw [J] at ih
        change scan (boxCase P.net P.m) (c::cs) (p::ps)=true
        have X : checkTree (boxCase P.net P.m c).width (boxCase P.net P.m c).rows p=true := V
        have H := boxCase_scoped P.net P.m c
        have Sec : checkNumbered (boxCase P.net P.m c) p=true := by
          simp only [checkNumbered,X,Bool.and_eq_true,and_true]
          exact List.all_eq_true.mpr fun r R =>
            List.all_eq_true.mpr fun t T => decide_eq_true (H r R t T)
        simp only [scan, Bool.and_eq_true]
        exact ⟨Sec,ih⟩

def solveCorridors (P : GraphInput) : ModelCert ⊕ List Proof :=
  solveCases P (choices P.h P.c)

def CorridorsValid (P : GraphInput) : ModelCert ⊕ List Proof → Prop
  | .inl M => P.accept M=true
  | .inr ps => checkBoxed P ps=true

theorem solveCorridors_valid (P : GraphInput) :
    CorridorsValid P (solveCorridors P) := by
  have H := solveCases_valid P (choices P.h P.c)
  unfold solveCorridors
  cases E : solveCases P (choices P.h P.c) with
  | inl M =>
    rw [E] at H
    obtain ⟨N,Q,V⟩ := H
    change P.accept M=true
    unfold IO.Input.accept
    have F : P.systems[M.branch]?=some N := by
      rw [IO.Input.systems,numbered_has_choices]
      exact Q
    rw [F]
    exact V
  | inr ps =>
    rw [E] at H
    exact H

end BurningVerified.Symbolic.Refute

namespace BurningVerified.Named
open HistoryIO Symbolic.Refute

def solveNamed (A : RawInput) (H : 0<A.names.size) : ModelCert ⊕ List Proof :=
  solveCorridors (A.compress H).compact

theorem solveNamed_valid (A : RawInput) (H : 0<A.names.size) :
    match solveNamed A H with
    | .inl M => (A.compress H).compact.accept M=true
    | .inr ps => checkNoBurnBox A A.m ps=true := by
  have V := solveCorridors_valid (A.compress H).compact
  unfold solveNamed
  split
  · rename_i M E
    rw [E] at V
    exact V
  · rename_i ps E
    rw [E] at V
    change checkBoxed (A.compress H).compact ps=true at V
    unfold checkNoBurnBox
    rw [dif_pos H]
    exact V

theorem solveNamed_decision (A : RawInput) (H : 0<A.names.size) :
    (solveNamed A H).isLeft ↔ burns A A.m := by
  have V := solveNamed_valid A H
  cases E : solveNamed A H with
  | inl M =>
    rw [E] at V
    exact ⟨fun _ => (A.compress_complete H).mp ⟨M,V⟩,fun _ => rfl⟩
  | inr ps =>
    rw [E] at V
    constructor
    · intro N
      simp at N
    · intro B
      exact False.elim (checkNoBurnBox_sound A A.m ps V B)

#print axioms Symbolic.Refute.solveCorridors_valid
#print axioms solveNamed_decision
end BurningVerified.Named
