import FiniteCorridors
import Mathlib.Data.Finset.Max

namespace BurningVerified.DartCorridors
set_option linter.unusedSectionVars false
open Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (E : V → V → Prop) [DecidableRel E]

def Reaches (v u : V) : Prop := ∃ n, Walk E v u n

theorem reaches_refl (v : V) : Reaches E v v := ⟨0,.nil v⟩

theorem reaches_trans {u v w : V} (h : Reaches E u v) (g : Reaches E v w) :
    Reaches E u w := by
  obtain ⟨i,p⟩ := h
  obtain ⟨j,q⟩ := g
  exact ⟨i+j,p.join q⟩

theorem reaches_symm (sym : Std.Symm E) {u v : V} (h : Reaches E u v) :
    Reaches E v u := by
  obtain ⟨n,w⟩ := h
  exact ⟨n,w.reverse (fun a b e => sym.symm a b e)⟩

theorem same_reach (sym : Std.Symm E) {u v : V} (h : Reaches E u v) (w : V) :
    Reaches E u w ↔ Reaches E v w :=
  ⟨reaches_trans E (reaches_symm E sym h), reaches_trans E h⟩

def component (v : V) : Finset V := Finset.univ.filter (Reaches E v)

@[simp] theorem mem_component {u v : V} : u ∈ component E v ↔ Reaches E v u := by
  simp [component]

def vRank (v : V) : ℕ := (Fintype.equivFin V v).val

theorem vRank_injective : Function.Injective (vRank (V:=V)) :=
  fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)

theorem root_exists (v : V) :
    ∃ r ∈ component E v, ∀ u ∈ component E v, vRank r ≤ vRank u :=
  Finset.exists_min_image (component E v) vRank ⟨v,(mem_component E).mpr (reaches_refl E v)⟩

def root (v : V) : V := (root_exists E v).choose

theorem root_reaches (v : V) : Reaches E v (root E v) :=
  (mem_component E).mp (root_exists E v).choose_spec.1

theorem roots_agree (sym : Std.Symm E) {u v : V} (h : Reaches E u v) :
    root E u = root E v := by
  have U : root E u ∈ component E v :=
    (mem_component E).mpr ((same_reach E sym h _).mp (root_reaches E u))
  have V' : root E v ∈ component E u :=
    (mem_component E).mpr ((same_reach E sym h _).mpr (root_reaches E v))
  exact vRank_injective (Nat.le_antisymm ((root_exists E u).choose_spec.2 _ V')
    ((root_exists E v).choose_spec.2 _ U))

def Bare (v : V) : Prop := ∀ u, Reaches E v u → (neighbors E u).card=2

def artificial : Finset V :=
  (Finset.univ.filter (Bare E)).image (root E)

def nonTwo : Finset V := Finset.univ.filter (fun v => (neighbors E v).card≠2)

def componentMarking : Marking E where
  marked := nonTwo E ∪ artificial E
  outside_degree v hn := by
    by_contra H
    apply hn
    exact Finset.mem_union_left _ (by simp [nonTwo,H])

theorem componentMarking_covers :
    (componentMarking E).CoversComponents := by
  intro v
  by_cases h : ∃ u, Reaches E v u ∧ (neighbors E u).card≠2
  · obtain ⟨u,W,D⟩ := h
    exact ⟨u,Finset.mem_union_left _ (by simp [nonTwo,D]),W⟩
  · have B : Bare E v := fun u hu => by
      by_contra N
      exact h ⟨u,hu,N⟩
    exact ⟨root E v,Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v,by simp [B],rfl⟩),root_reaches E v⟩

/-- The artificial markers occur only in all-degree-two components, and
    each such component has exactly one marker. -/
theorem one_marker_in_bare_component (sym : Std.Symm E) (v : V) (B : Bare E v) :
    ∃! u, u ∈ (componentMarking E).marked ∧ Reaches E v u := by
  refine ⟨root E v,⟨Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨v,by simp [B],rfl⟩),root_reaches E v⟩,?_⟩
  rintro u ⟨mark,W⟩
  rcases Finset.mem_union.mp mark with X | X
  · have ne : (neighbors E u).card≠2 := by simpa [nonTwo] using X
    exact (ne (B u W)).elim
  · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp X
    exact (roots_agree E sym (reaches_trans E W (reaches_symm E sym (root_reaches E q)))).symm

theorem no_artificial_in_other_components (sym : Std.Symm E) (v : V) (N : ¬Bare E v)
    (u : V) (W : Reaches E v u) : u ∉ artificial E := by
  intro h
  obtain ⟨q,Q,rfl⟩ := Finset.mem_image.mp h
  have Z : Reaches E v q := reaches_trans E W (reaches_symm E sym (root_reaches E q))
  have A : Bare E q := by simpa using Q
  exact N (fun x X => A x ((same_reach E sym Z x).mp X))

#print axioms componentMarking_covers
#print axioms one_marker_in_bare_component
#print axioms no_artificial_in_other_components
end
end BurningVerified.DartCorridors
