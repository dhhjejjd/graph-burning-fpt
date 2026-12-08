import AllocationFormula
import Mathlib.Data.List.Permutation

namespace BurningVerified.Symbolic
open Corridors CapacityList

def homeTags (h c : ℕ) : List (Tag h c) :=
  (List.finRange h).map Sum.inl ++ (List.finRange c).map Sum.inr

theorem mem_homeTags {h c} (t : Tag h c) : t∈homeTags h c := by
  cases t <;> simp [homeTags]

def layouts (h c : ℕ) : (q : ℕ) → List (Fin q → Tag h c)
  | 0 => [Fin.elim0]
  | q+1 => (homeTags h c).flatMap fun a =>
    (layouts h c q).map (fun f => Fin.cons a f)

theorem mem_layouts {h c q} (tag : Fin q → Tag h c) : tag ∈ layouts h c q := by
  induction q with
  | zero => simp only [layouts,List.mem_singleton]; funext i; exact Fin.elim0 i
  | succ q ih =>
    simp only [layouts,List.mem_flatMap,List.mem_map]
    exact ⟨tag 0,mem_homeTags _,tag ∘ Fin.succ,ih _,Fin.cons_self_tail tag⟩

variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))

abbrev Emitted (c : ℕ) := Σ q, List (Guard (Var q c))

def emitFor (m q : ℕ) : List (List (Guard (Var q c))) :=
  (layouts h c q).flatMap fun tag =>
    (List.finRange c).permutations.flatMap fun order =>
      (List.range (c+1)).flatMap fun k => (affineF G m tag order k).systems

def emit (m : ℕ) : List (Emitted c) :=
  (List.range (h+1)).flatMap fun q => (emitFor G m q).map (Sigma.mk q)

def Solvable (s : Emitted c) : Prop :=
  ∃ v : Var s.1 c → ℤ, HoldsSystem v s.2

theorem emitted_feasible_iff (m : ℕ) :
    (∃ s∈emit G m, Solvable s) ↔ BranchFeasible G m := by
  constructor
  · rintro ⟨s,hs,H⟩
    unfold emit at hs
    simp only [List.mem_flatMap,List.mem_map] at hs
    obtain ⟨q,Q,Sys,M,rfl⟩ := hs
    unfold emitFor at M
    simp only [List.mem_flatMap] at M
    obtain ⟨tag,_,order,O,k,K,Y⟩ := M
    obtain ⟨v,V⟩ := H
    have F := (Formula.systems_exact v (affineF G m tag order k)).mp ⟨Sys,Y,V⟩
    obtain ⟨x,r,d,xs,B⟩ := (affineF_feasible G m tag order k).mp ⟨v,F⟩
    exact ⟨q,by have := List.mem_range.mp Q; omega,tag,order,k,
      by have := List.mem_range.mp K; omega,List.mem_permutations.mp O,x,r,d,xs,B⟩
  · rintro ⟨q,Q,tag,order,k,K,P,x,r,d,xs,B⟩
    obtain ⟨v,V⟩ := (affineF_feasible G m tag order k).mpr ⟨x,r,d,xs,B⟩
    obtain ⟨Sys,Y,S⟩ := (Formula.systems_exact v (affineF G m tag order k)).mpr V
    refine ⟨⟨q,Sys⟩,?_, v,S⟩
    simp only [emit,emitFor,List.mem_flatMap,List.mem_map]
    exact ⟨q,List.mem_range.mpr (by omega),Sys,⟨tag,mem_layouts _,order,
      List.mem_permutations.mpr P,k,List.mem_range.mpr (by omega),Y⟩,rfl⟩

theorem corridor_emit_iff (default : G.Home) (m : ℕ) :
    (∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v) ↔
    ∃ s∈emit G m, Solvable s :=
  (corridor_branch_iff G default).trans (emitted_feasible_iff G m).symm

theorem connected_emit_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) (conn : A.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ h≤LeafBounds.markBound (LeafBounds.maxLeaves A) ∧
      2*c≤LeafBounds.portBound (LeafBounds.maxLeaves A) ∧
      (∀ a b, C.Edge a b ↔ A.Adj (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal A.Adj t history ∧ ∀ v, Burned A.Adj t history v) ↔
        ∃ s∈emit C m, Solvable s := by
  obtain ⟨h,c,C,iso,H,B,D,E,T⟩ := connected_branch_normal_form A conn
  exact ⟨h,c,C,iso,H,B,D,E,fun m => (T m).trans (emitted_feasible_iff C m).symm⟩

#print axioms emitted_feasible_iff
#print axioms connected_emit_iff
end BurningVerified.Symbolic
