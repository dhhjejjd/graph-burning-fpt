import DartCycle

namespace BurningVerified.DartCycle
open Function
open scoped Function

variable {α : Type*} [Fintype α] (f : α → α) (hf : Injective f) (A : α → Prop)

abbrev Start (A : α → Prop) := {x : α // A x}

include hf in
theorem exists_return (a : Start A) : ∃ n, 0<n ∧ A (f^[n] a.val) := by
  obtain ⟨n,h,_,back⟩ := bounded_period hf a.val
  exact ⟨n,h,back.symm ▸ a.property⟩

noncomputable def span (a : Start A) : ℕ := by
  classical
  exact Nat.find (exists_return f hf A a)

theorem span_pos (a : Start A) : 0<span f hf A a := by
  classical
  exact (Nat.find_spec (exists_return f hf A a)).1

theorem span_hits (a : Start A) : A (f^[span f hf A a] a.val) := by
  classical
  exact (Nat.find_spec (exists_return f hf A a)).2

theorem no_marker_between (a : Start A) (i : ℕ)
    (p : 0<i) (b : i < span f hf A a) : ¬A (f^[i] a.val) := by
  classical
  intro h
  exact Nat.find_min (exists_return f hf A a) b ⟨p,h⟩

theorem span_unique (a : Start A) (t : ℕ) (pos : 0<t) (hit : A (f^[t] a.val))
    (no : ∀ i, 0<i → i<t → ¬ A (f^[i] a.val)) : span f hf A a = t := by
  classical
  apply Nat.le_antisymm (Nat.find_min' (exists_return f hf A a) ⟨pos,hit⟩)
  by_contra! h
  exact no _ (span_pos f hf A a) h (span_hits f hf A a)

theorem span_bounded (a : Start A) : span f hf A a ≤ Fintype.card α := by
  classical
  obtain ⟨t,pos,bound,back⟩ := bounded_period hf a.val
  exact (Nat.find_min' (exists_return f hf A a) ⟨pos,back.symm ▸ a.property⟩).trans bound

abbrev Slots := Σ a : Start A, Fin (span f hf A a)

def readSlot (z : Slots f hf A) : α := f^[z.2.val] z.1.val

theorem readSlot_injective : Injective (readSlot f hf A) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  change f^[i.val] x.val = f^[j.val] y.val at h
  have ji : i.val ≤ j.val → i.val = j.val := by
    intro le
    have same : x.val = f^[j.val-i.val] y.val := by
      apply hf.iterate i.val
      rw [← iterate_add_apply,show i.val+(j.val-i.val)=j.val by omega]
      exact h
    by_contra hij
    exact no_marker_between f hf A y _ (by omega) (by have J := j.isLt; omega) (same ▸ x.property)
  have ij : j.val ≤ i.val → i.val = j.val := by
    intro le
    have same : y.val = f^[i.val-j.val] x.val := by
      apply hf.iterate j.val
      rw [← iterate_add_apply,show j.val+(i.val-j.val)=i.val by omega]
      exact h.symm
    by_contra hij
    exact no_marker_between f hf A x _ (by omega) (by have I := i.isLt; omega) (same ▸ y.property)
  have eq : i.val = j.val := (le_total i.val j.val).elim ji ij
  have xy : x = y := by
    apply Subtype.ext
    apply hf.iterate i.val
    rwa [← eq] at h
  subst y
  have I : i=j := Fin.ext eq
  subst j
  rfl

/-- Each visited state belongs to a slot of a first-return section.
    Choose the closest preceding start, not an arbitrary marked visit. -/
theorem into_section (x : α) (hit : ∃ t, A (f^[t] x)) :
    ∃ z : Slots f hf A, readSlot f hf A z = x := by
  classical
  obtain ⟨p,hp,_,back⟩ := bounded_period hf x
  let t := Nat.find hit
  have Nt : A (f^[t] x) := Nat.find_spec hit
  have tp : t<p := by
    by_contra! le
    have H := Nat.find_min hit (show t-p<t by omega)
    apply H
    rw [show t=t-p+p by omega,iterate_add_apply,back] at Nt
    exact Nt
  have preceded : ∃ k, ∃ y : Start A, f^[k] y.val = x := by
    refine ⟨p-t,⟨f^[t] x,Nt⟩,?_⟩
    rw [← iterate_add_apply,show p-t+t=p by omega,back]
  let n := Nat.find preceded
  obtain ⟨a,ha⟩ := Nat.find_spec preceded
  change f^[n] a.val=x at ha
  have bound : n < span f hf A a := by
    by_contra! large
    let k := span f hf A a
    have kk : 0<k := span_pos f hf A a
    have H := Nat.find_min preceded (show n-k<n by omega)
    apply H
    refine ⟨⟨f^[k] a.val,span_hits f hf A a⟩,?_⟩
    change f^[n-k] (f^[k] a.val) = x
    rw [← iterate_add_apply,show n-k+k=n by omega,ha]
  exact ⟨⟨a,⟨n,bound⟩⟩,ha⟩

/-- Exact partition of the entire carrier by marked first-return sections. -/
noncomputable def orbit_sections (hit : ∀ x, ∃ t, A (f^[t] x)) : Slots f hf A ≃ α :=
  Equiv.ofBijective _ ⟨readSlot_injective f hf A, fun x => into_section f hf A x (hit x)⟩

#print axioms readSlot_injective
#print axioms orbit_sections
end BurningVerified.DartCycle
