import DartCycle
import BurningSemantics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

namespace BurningVerified
namespace DartCorridors
set_option linter.unusedSectionVars false
open Function
open scoped Function

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (E : V → V → Prop) [DecidableRel E]

def neighbors (v : V) : Finset V := Finset.univ.filter (E v)
@[simp] theorem mem_neighbors {a b : V} : b ∈ neighbors E a ↔ E a b := by simp [neighbors]

/-- Mark every vertex whose degree differs from two, plus one anchor.
    The artificial anchor also handles a connected graph of degree two. -/
def canonicalMarks (anchor : V) : Finset V :=
  insert anchor (Finset.univ.filter (fun v => (neighbors E v).card ≠ 2))

theorem anchor_mem (anchor : V) : anchor ∈ canonicalMarks E anchor := by simp [canonicalMarks]

theorem degree_two_outside (anchor v : V) (unmarked : v ∉ canonicalMarks E anchor) :
    (neighbors E v).card = 2 := by
  by_contra H
  apply unmarked
  simp [canonicalMarks,H]

theorem other_exists {v a : V} (h : E v a) (two : (neighbors E v).card = 2) :
    ∃! b, E v b ∧ b ≠ a := by
  obtain ⟨x,y,xy,shape⟩ := Finset.card_eq_two.mp two
  have hh : a = x ∨ a = y := by
    have J := (mem_neighbors E).mpr h
    simpa [shape] using J
  have Ch (b : V) : E v b ↔ b = x ∨ b = y := by
    rw [← mem_neighbors E,shape]
    simp
  rcases hh with rfl | rfl
  · refine ⟨y,⟨(Ch y).mpr (Or.inr rfl),Ne.symm xy⟩,?_⟩
    rintro z ⟨hz,hx⟩
    exact ((Ch z).mp hz).resolve_left hx
  · refine ⟨x,⟨(Ch x).mpr (Or.inl rfl),xy⟩,?_⟩
    rintro z ⟨hz,hy⟩
    exact ((Ch z).mp hz).resolve_right hy

abbrev Dart := {p : V × V // E p.1 p.2}

namespace Dart
variable {E}
def src (a : Dart E) : V := a.val.1
def dst (a : Dart E) : V := a.val.2

def mk (v u : V) (h : E v u) : Dart E := ⟨(v,u),h⟩
@[simp] theorem src_mk (v u : V) (h : E v u) : (mk v u h).src = v := rfl
@[simp] theorem dst_mk (v u : V) (h : E v u) : (mk v u h).dst = u := rfl
theorem adjacent (a : Dart E) : E a.src a.dst := a.property

theorem ext {a b : Dart E} (x : a.src=b.src) (y : a.dst=b.dst) : a=b :=
  Subtype.ext (Prod.ext x y)

def rev (sym : Std.Symm E) (a : Dart E) : Dart E :=
  mk a.dst a.src (sym.symm _ _ a.property)

@[simp] theorem rev_src (sym : Std.Symm E) (a : Dart E) : (a.rev sym).src=a.dst := rfl
@[simp] theorem rev_dst (sym : Std.Symm E) (a : Dart E) : (a.rev sym).dst=a.src := rfl
@[simp] theorem rev_rev (sym : Std.Symm E) (a : Dart E) : (a.rev sym).rev sym=a :=
  ext rfl rfl

end Dart

structure Marking where
  marked : Finset V
  outside_degree : ∀ v, v ∉ marked → (neighbors E v).card = 2

def canonical (anchor : V) : Marking E :=
  ⟨canonicalMarks E anchor,degree_two_outside E anchor⟩

namespace Marking
variable {E}
variable (M : Marking E)

noncomputable def other (a : Dart E) (hm : a.src ∉ M.marked) : Dart E :=
  let h := other_exists E a.property (M.outside_degree a.src hm)
  Dart.mk a.src h.exists.choose h.exists.choose_spec.1

@[simp] theorem other_src (a : Dart E) (hm : a.src ∉ M.marked) :
    (M.other a hm).src = a.src := rfl

theorem other_ne (a : Dart E) (hm : a.src ∉ M.marked) :
    (M.other a hm).dst ≠ a.dst := by
  exact (other_exists E a.property (M.outside_degree a.src hm)).exists.choose_spec.2

theorem other_unique (a b : Dart E) (hm : a.src ∉ M.marked)
    (same : b.src=a.src) (n : b.dst≠a.dst) : M.other a hm = b := by
  unfold other
  let h := other_exists E a.property (M.outside_degree a.src hm)
  apply Dart.ext
  · exact same.symm
  · change h.exists.choose=b.dst
    have bb : E a.src b.dst := by rw [← same]; exact b.adjacent
    exact h.unique h.exists.choose_spec ⟨bb,n⟩

/-- Local pairing of outgoing darts: the other neighbor at an unmarked
    degree-two vertex, identity at a marker. -/
noncomputable def turn (a : Dart E) : Dart E :=
  if h : a.src ∈ M.marked then a else M.other a h

@[simp] theorem turn_src (a : Dart E) : (M.turn a).src = a.src := by
  unfold turn
  split <;> simp

theorem turn_marked (a : Dart E) (h : a.src ∈ M.marked) : M.turn a = a := by simp [turn,h]

theorem turn_unmarked (a : Dart E) (h : a.src ∉ M.marked) :
    (M.turn a).dst ≠ a.dst := by
  simpa only [turn,dif_neg h] using M.other_ne a h

@[simp] theorem turn_turn (a : Dart E) : M.turn (M.turn a)=a := by
  by_cases h : a.src ∈ M.marked
  · rw [M.turn_marked a h, M.turn_marked a h]
  · have hm : (M.turn a).src ∉ M.marked := by simpa using h
    rw [turn,dif_neg hm]
    exact M.other_unique _ _ _ (M.turn_src a).symm (M.turn_unmarked a h).symm

noncomputable def advance (sym : Std.Symm E) (a : Dart E) : Dart E :=
  M.turn (a.rev sym)

@[simp] theorem advance_src (sym : Std.Symm E) (a : Dart E) :
    (M.advance sym a).src=a.dst := by simp [advance]

theorem advance_injective (sym : Std.Symm E) : Injective (M.advance sym) := by
  intro a b eq
  have e : a.rev sym = b.rev sym := by
    simpa only [advance,turn_turn] using congrArg M.turn eq
  simpa using congrArg (Dart.rev sym) e

theorem advance_nonbacktracking (sym : Std.Symm E) (a : Dart E)
    (h : a.dst ∉ M.marked) : (M.advance sym a).dst ≠ a.src := by
  simpa [advance] using M.turn_unmarked (a.rev sym) h

@[simp] theorem reverse_advance_reverse (sym : Std.Symm E) (a : Dart E) :
    M.advance sym ((M.advance sym a).rev sym) = a.rev sym := by simp [advance]

theorem unwind (sym : Std.Symm E) (a : Dart E) (n : ℕ) :
    (M.advance sym)^[n] (((M.advance sym)^[n] a).rev sym) = a.rev sym := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have J := Function.iterate_succ_apply' (M.advance sym) n a
    rw [J]
    rw [Function.iterate_succ_apply,reverse_advance_reverse]
    exact ih

def HitsMarker (sym : Std.Symm E) (a : Dart E) : Prop :=
  ∃ n, ((M.advance sym)^[n] a).src ∈ M.marked

theorem hits_shift (sym : Std.Symm E) (a : Dart E) (n : ℕ) :
    M.HitsMarker sym ((M.advance sym)^[n] a) ↔ M.HitsMarker sym a :=
  DartCycle.hits_shift (M.advance_injective sym) (fun x => x.src ∈ M.marked) a n

theorem hits_rev (sym : Std.Symm E) (a : Dart E)
    (h : M.HitsMarker sym a) : M.HitsMarker sym (a.rev sym) := by
  obtain ⟨n,H⟩ := h
  let t := (M.advance sym)^[n] a
  have R : M.HitsMarker sym (t.rev sym) := ⟨1, by simpa using H⟩
  have P := (M.hits_shift sym (t.rev sym) n).mpr R
  rwa [show (M.advance sym)^[n] (t.rev sym) = a.rev sym from M.unwind sym a n] at P

theorem hits_same_source (sym : Std.Symm E) (a b : Dart E)
    (same : b.src=a.src) (hit : M.HitsMarker sym a) : M.HitsMarker sym b := by
  by_cases h : a.src ∈ M.marked
  · exact ⟨0,by simpa [same] using h⟩
  · by_cases equal : b.dst=a.dst
    · exact (Dart.ext same equal).symm ▸ hit
    · have eb : M.advance sym (a.rev sym) = b := by
        simpa only [advance,Dart.rev_rev,turn,dif_neg h] using M.other_unique a b h same equal
      rw [← eb]
      exact (M.hits_shift sym (a.rev sym) 1).mpr (M.hits_rev sym a hit)

/-- Connectedness to one marked vertex rules out an all-unmarked orbit.
    Connectivity is a walk in the very adjacency used for burning. -/
theorem hits_via_walk (sym : Std.Symm E) {v anchor : V} {n : ℕ}
    (marked : anchor ∈ M.marked) (walk : Walk E v anchor n) :
    ∀ a : Dart E, a.src = v → M.HitsMarker sym a := by
  induction walk with
  | nil v => intro a h; exact ⟨0, by simpa [h] using marked⟩
  | @step v u z n edge walk ih =>
    intro a ha
    let b := Dart.mk v u edge
    have h := ih marked (b.rev sym) rfl
    have H := M.hits_rev sym (b.rev sym) h
    rw [Dart.rev_rev] at H
    exact M.hits_same_source sym b a ha H

/-- Every component has a marker, stated without selecting a component
    equivalence relation in this layer. -/
def CoversComponents : Prop :=
  ∀ v, ∃ a ∈ M.marked, ∃ n, Walk E v a n

theorem hits_of_covered (sym : Std.Symm E) (cover : M.CoversComponents) (a : Dart E) :
    M.HitsMarker sym a := by
  obtain ⟨r,h,n,w⟩ := cover a.src
  exact M.hits_via_walk sym h w a rfl

theorem every_dart_reaches_marker (sym : Std.Symm E) (anchor : V)
    (marked : anchor ∈ M.marked) (connected : ∀ v, ∃ n, Walk E v anchor n)
    (a : Dart E) :
    ∃ n < Fintype.card (Dart E), ((M.advance sym)^[n] a).src ∈ M.marked ∧
      ∀ i < n, ((M.advance sym)^[i] a).src ∉ M.marked := by
  obtain ⟨n,w⟩ := connected a.src
  exact DartCycle.hits_bounded (M.advance_injective sym) (fun x => x.src ∈ M.marked) a (M.hits_via_walk sym marked w a rfl)

theorem marker_excursion (sym : Std.Symm E) (a : Dart E) (start : a.src ∈ M.marked) :
    ∃ n, 0<n ∧ n≤Fintype.card (Dart E) ∧ ((M.advance sym)^[n] a).src ∈ M.marked ∧
      (∀ i, 0 < i → i < n → ((M.advance sym)^[i] a).src ∉ M.marked) ∧
      (∀ i j, i < n → j < n → (M.advance sym)^[i] a=(M.advance sym)^[j] a → i=j) :=
  DartCycle.excursion (M.advance_injective sym) (fun x => x.src ∈ M.marked) a start

#print axioms other_exists
#print axioms advance_injective
#print axioms every_dart_reaches_marker
#print axioms marker_excursion
end Marking
end DartCorridors
end BurningVerified
