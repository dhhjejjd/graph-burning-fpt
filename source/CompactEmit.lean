import CompactLayout
import OriginalSparse

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList
variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))

abbrev Output (c : ℕ) := Σ q, List (SparseRow (Guarded.Var (Base q c)))

/-- One conjunction per discrete case: no use of Expr.compile, the
    DNF emitter, or Formula.systems in this executable path. -/
def emitFor (m q : ℕ) : List (List (SparseRow (Guarded.Var (Base q c)))) :=
  (layouts h c q).flatMap fun tag =>
    (List.finRange c).permutations.flatMap fun order =>
      (List.range (c+1)).map fun k => Guarded.encode (bound G m) (compactF G m tag order k)

def emit (m : ℕ) : List (Output c) :=
  (List.range (h+1)).flatMap fun q => (emitFor G m q).map (Sigma.mk q)

def Feasible (s : Output c) : Prop :=
  ∃ w : Guarded.Var (Base s.1 c) → ℤ, Guarded.Holds w s.2

theorem member_emit {m q} (Q : q≤h) (tag : Fin q → Tag h c)
    (order : List (Fin c)) (P : order.Perm (List.finRange c)) (k : ℕ) (K : k≤c) :
    (⟨q,Guarded.encode (bound G m) (compactF G m tag order k)⟩ : Output c) ∈ emit G m := by
  simp only [emit,List.mem_flatMap,List.mem_map]
  refine ⟨q,List.mem_range.mpr (by omega),_,?_,rfl⟩
  simp only [emitFor,List.mem_flatMap,List.mem_map]
  exact ⟨tag,mem_layouts tag,order,List.mem_permutations.mpr P,k,List.mem_range.mpr (by omega),rfl⟩

theorem emit_sound (m : ℕ) :
    (∃ s∈emit G m, Feasible s) → BranchFeasible G m := by
  rintro ⟨s,S,w,W⟩
  simp only [emit,List.mem_flatMap,List.mem_map] at S
  obtain ⟨q,Q,t,T,rfl⟩ := S
  simp only [emitFor,List.mem_flatMap,List.mem_map] at T
  obtain ⟨tag,_,order,P,k,K,rfl⟩ := T
  have F := compact_sound G (Guarded.encode_sound W)
  obtain ⟨x,r,d,xs,H⟩ := (affineF_feasible G m tag order k).mp ⟨_,F⟩
  exact ⟨q,by have := List.mem_range.mp Q; omega,tag,order,k,
    by have := List.mem_range.mp K; omega,List.mem_permutations.mp P,x,r,d,xs,H⟩

theorem complete_of_clean {m q} (Q : q≤h) {tag : Fin q → Tag h c}
    {order : List (Fin c)} (P : order.Perm (List.finRange c)) {k : ℕ} (K : k≤c)
    {x r d xs} (C : cleanInt tag x) (H : BranchOK G m tag order k x r d xs) :
    ∃ s∈emit G m, Feasible s := by
  let v := valuation x r d xs
  have E : (slots m k).map (List.map (rowEval v)) = xs :=
    valuation_rows H.2.2.2.1.shape x r d
  have F : (affineF G m tag order k).holds v :=
    (affineF_exact G m tag order k v).mpr (by rwa [E])
  have Box := assignment_box G (valuation_bounded G H C)
  exact ⟨_,member_emit G Q tag order P k K,_,Guarded.encode_complete Box (compact_complete G F)⟩

theorem emit_complete (default : G.Home) (m : ℕ) (H : BranchFeasible G m) :
    ∃ s∈emit G m, Feasible s := by
  obtain ⟨q,Q,tag,order,k,K,P,x,r,d,xs,C,H⟩ :=
    normal_branch_of_symbolic G (normal_symbolic G default ((branch_feasible_iff G).mp H))
  exact complete_of_clean G Q P K C H

theorem corridor_compact_iff (default : G.Home) (m : ℕ) :
    (∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v) ↔
    ∃ s∈emit G m, Feasible s :=
  (corridor_branch_iff G default).trans ⟨emit_complete G default m,emit_sound G m⟩

theorem empty_compact (m : ℕ) : ∃ s∈emit emptyC m, Feasible s := by
  apply complete_of_clean emptyC (q:=0) (tag:=Fin.elim0) (order:=[]) (k:=0)
      (x:=Fin.elim0) (r:=Fin.elim0) (d:=Fin.elim0) (xs:=[])
  · exact Nat.le_refl _
  · simp
  · exact Nat.le_refl _
  · exact fun i => Fin.elim0 i
  · refine ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun a => Fin.elim0 a,fun i => Fin.elim0 i,fun e => Fin.elim0 e⟩,?_,?_,?_,?_,?_⟩
    · simp
    · simp [ProfileZ]
    · exact RowsZ.nil []
    · simp [LinearSpecial,radii]
    · simp [charged]

theorem every_finite_simple_compact_iff {V : Type*} [Fintype V]
    (E : V → V → Prop) (sym : Std.Symm E) (ir : ∀ v, ¬E v v) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      (∀ a b, C.Edge a b ↔ E (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal E t history ∧ ∀ v, Burned E t history v) ↔
        ∃ s∈emit C m, Feasible s := by
  classical
  cases isEmpty_or_nonempty V with
  | inr I =>
    let _ := I
    obtain ⟨h,c,C,iso,H,S,_⟩ := arbitrary_graph_normal_form E sym ir
    exact ⟨h,c,C,iso,S,fun m => (burns_iff_equiv iso S m).symm.trans
      (corridor_compact_iff C (.mark ⟨0,H⟩) m)⟩
  | inl I =>
    let _ := I
    let noVertex : IsEmpty emptyC.Vertex := ⟨fun v =>
      match v with
      | .inl a => Fin.elim0 a
      | .inr s => Fin.elim0 s.1⟩
    let _ := noVertex
    let iso : emptyC.Vertex ≃ V :=
      ⟨isEmptyElim,isEmptyElim,fun v => isEmptyElim v,fun v => isEmptyElim v⟩
    exact ⟨0,0,emptyC,iso,fun a => isEmptyElim a,
      fun m => ⟨fun _ => empty_compact m,fun _ => empty_graph_burns E m⟩⟩

theorem connected_compact_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) (conn : A.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ h≤LeafBounds.markBound (LeafBounds.maxLeaves A) ∧
      2*c≤LeafBounds.portBound (LeafBounds.maxLeaves A) ∧
      (∀ a b, C.Edge a b ↔ A.Adj (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal A.Adj t history ∧ ∀ v, Burned A.Adj t history v) ↔
        ∃ s∈emit C m, Feasible s := by
  obtain ⟨h,c,C,iso,H,B,D,E,_⟩ := LeafBounds.bounded_corridor_connected A conn
  exact ⟨h,c,C,iso,H,B,D,E,fun m =>
    (burns_iff_equiv iso E m).symm.trans (corridor_compact_iff C (.mark ⟨0,H⟩) m)⟩

#print axioms every_finite_simple_compact_iff
#print axioms connected_compact_iff
end BurningVerified.Symbolic.Compact
