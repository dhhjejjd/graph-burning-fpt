import CollapseIso
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace BurningVerified.DartCorridors.Marking
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : V → V → Prop} [DecidableRel E]
variable (M : Marking E) (sym : Std.Symm E)

noncomputable def orientations (ir : ∀ v, ¬E v v) :
    M.Chain sym ⊕ M.Chain sym ≃ M.StartDart := by
  classical
  let f : M.Chain sym ⊕ M.Chain sym → M.StartDart :=
    Sum.elim Subtype.val (fun e => M.opposite sym e.val)
  apply Equiv.ofBijective f
  constructor
  · rintro (a | a) (b | b) eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · change a.val = M.opposite sym b.val at eq
      exact False.elim (M.never_both_kept sym b.val b.property (eq ▸ a.property))
    · change M.opposite sym a.val = b.val at eq
      exact False.elim (M.never_both_kept sym a.val a.property (eq.symm ▸ b.property))
    · have eq' := congrArg (M.opposite sym) eq
      change M.opposite sym (M.opposite sym a.val) = M.opposite sym (M.opposite sym b.val) at eq'
      rw [M.opposite_opposite sym,M.opposite_opposite sym] at eq'
      exact congrArg Sum.inr (Subtype.ext eq')
  · intro a
    by_cases h : M.Keeps sym a
    · exact ⟨Sum.inl ⟨a,h⟩,rfl⟩
    · exact ⟨Sum.inr ⟨M.opposite sym a,M.opposite_keeps sym a h ir⟩,M.opposite_opposite sym a⟩

def markerPorts : M.StartDart ≃ Σ a : M.Marker, ↥(neighbors E a.val) where
  toFun d := ⟨⟨d.val.src,d.property⟩,⟨d.val.dst,(mem_neighbors E).mpr d.val.adjacent⟩⟩
  invFun
    | ⟨x,y⟩ => ⟨Dart.mk x.val y.val ((mem_neighbors E).mp y.property),x.property⟩
  left_inv := by intro d; exact Subtype.ext (Dart.ext rfl rfl)
  right_inv := by rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩; rfl

/-- Each compressed corridor consumes two original ports at markers.
    A corridor returning to its starting marker still consumes two ports. -/
theorem count_corridors [Fintype (M.Chain sym)] [Fintype M.Marker]
    (ir : ∀ v, ¬E v v) :
    2*Fintype.card (M.Chain sym) = ∑ a : M.Marker, (neighbors E a.val).card := by
  have H := Fintype.card_congr (M.orientations sym ir)
  have C := Fintype.card_congr M.markerPorts
  rw [Fintype.card_sum] at H
  rw [Fintype.card_sigma] at C
  simp only [Fintype.card_coe] at C
  omega

theorem corridor_degree_bound [Fintype (M.Chain sym)] [Fintype M.Marker]
    (ir : ∀ v, ¬E v v) (Δ : ℕ) (cap : ∀ a : M.Marker, (neighbors E a.val).card ≤ Δ) :
    2*Fintype.card (M.Chain sym) ≤ Fintype.card M.Marker * Δ := by
  rw [M.count_corridors sym ir]
  calc
    _ ≤ ∑ _ : M.Marker, Δ := Finset.sum_le_sum (fun a _ => cap a)
    _ = _ := by simp [Nat.nsmul_eq_mul]

/-- Formal audit of an all-degree-two component: one marked anchor and
    one corridor. No additional artificial vertex is inserted. -/
theorem all_degree_two_one_chain (E : V → V → Prop) [DecidableRel E]
    (sym : Std.Symm E) (ir : ∀ v, ¬E v v) (a : V)
    (deg : ∀ v, (neighbors E v).card=2) :
    let M := canonical E a
    Nat.card M.Marker = 1 ∧ Nat.card (M.Chain sym) = 1 := by
  classical
  let M := canonical E a
  letI : Fintype M.Marker := Fintype.ofFinite _
  letI : Fintype (M.Chain sym) := Fintype.ofFinite _
  have single : M.marked = {a} := by
    ext v
    simp [M,canonical,canonicalMarks,deg]
  have C : Fintype.card M.Marker = 1 := by
    change Fintype.card ↥M.marked = 1
    rw [Fintype.card_coe,single]
    simp
  have D := M.count_corridors sym ir
  simp only [deg, Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,C] at D
  change Nat.card M.Marker = 1 ∧ Nat.card (M.Chain sym) = 1
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact ⟨C,by omega⟩

#print axioms all_degree_two_one_chain
#print axioms count_corridors
#print axioms corridor_degree_bound
end BurningVerified.DartCorridors.Marking
