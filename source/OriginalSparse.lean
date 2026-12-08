import SparseSystems
import OriginalGraphBurning

namespace BurningVerified.Symbolic
open Corridors

/-- The constraint reduction does not require connectivity. Only the
    connected maximum-leaf size bound used in the complexity analysis does. -/
theorem nonempty_sparse_iff {V : Type*} [Fintype V] [Nonempty V]
    (E : V → V → Prop) (sym : Std.Symm E) (ir : ∀ v, ¬E v v) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ (∀ a b, C.Edge a b ↔ E (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal E t history ∧ ∀ v, Burned E t history v) ↔
        ∃ s∈emitSparse C m, SparseFeasible s := by
  obtain ⟨h,c,C,iso,H,S,_⟩ := arbitrary_graph_normal_form E sym ir
  exact ⟨h,c,C,iso,H,S,fun m => (burns_iff_equiv iso S m).symm.trans
    ((corridor_emit_iff C (.mark ⟨0,H⟩) m).trans (emitSparse_exact C m).symm)⟩

def emptyC : Corridors (Fin 0) (Fin 0) :=
  ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun e => Fin.elim0 e⟩

theorem empty_sparse (m : ℕ) :
    ∃ s∈emitSparse emptyC m, SparseFeasible s := by
  apply (emitSparse_exact _ _).mpr
  apply (emitted_feasible_iff _ _).mpr
  refine ⟨0,by omega,Fin.elim0,[],0,by omega,by simp,Fin.elim0,Fin.elim0,Fin.elim0,[],?_⟩
  refine ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun a => Fin.elim0 a,fun i => Fin.elim0 i,fun e => Fin.elim0 e⟩,?_,?_,?_,?_,?_⟩
  · simp
  · simp [ProfileZ]
  · exact RowsZ.nil []
  · simp [LinearSpecial,CapacityList.radii]
  · simp [CapacityList.charged]

theorem every_finite_simple_sparse_iff {V : Type*} [Fintype V]
    (E : V → V → Prop) (sym : Std.Symm E) (ir : ∀ v, ¬E v v) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      (∀ a b, C.Edge a b ↔ E (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal E t history ∧ ∀ v, Burned E t history v) ↔
        ∃ s∈emitSparse C m, SparseFeasible s := by
  classical
  cases isEmpty_or_nonempty V with
  | inr I =>
    let _ := I
    obtain ⟨h,c,C,iso,_,S,T⟩ := nonempty_sparse_iff E sym ir
    exact ⟨h,c,C,iso,S,T⟩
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
      fun m => ⟨fun _ => empty_sparse m,fun _ => empty_graph_burns E m⟩⟩

#print axioms every_finite_simple_sparse_iff
end BurningVerified.Symbolic
