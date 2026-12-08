import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate

namespace BurningVerified.DartCycle
open Function
open scoped Function

variable {α : Type*} {f : α → α}

theorem cancel_visit (hf : Injective f) (x : α) {i j : ℕ} (ij : i ≤ j)
    (same : f^[i] x = f^[j] x) : f^[j-i] x = x := by
  apply hf.iterate i
  rw [← Function.iterate_add_apply, show i+(j-i)=j by omega]
  exact same.symm

/-- Every point of a finite injective map has a positive return time at
    most the number of points. This is not an enumeration of cases. -/
theorem bounded_period [Fintype α] (hf : Injective f) (x : α) :
    ∃ t, 0 < t ∧ t ≤ Fintype.card α ∧ f^[t] x = x := by
  classical
  let o : Fin (Fintype.card α+1) → α := fun i => f^[i.val] x
  have N : ¬Injective o := by
    intro h
    have C := Fintype.card_le_of_injective o h
    simp at C; omega
  obtain ⟨i,j,E,ne⟩ := not_injective_iff.mp N
  have E' : f^[i.val] x = f^[j.val] x := E
  have I := i.isLt
  have J := j.isLt
  rcases lt_or_gt_of_ne ne with h | h
  · change i.val < j.val at h
    exact ⟨j.val-i.val,by omega,by omega,cancel_visit hf x (by omega) E'⟩
  · change j.val < i.val at h
    exact ⟨i.val-j.val,by omega,by omega,cancel_visit hf x (by omega) E'.symm⟩

/-- A property is hit by a forward orbit iff the orbit hits it after any
    specified number of rotations. -/
theorem hits_shift [Fintype α] (hf : Injective f) (A : α → Prop) (x : α) (n : ℕ) :
    (∃ t, A (f^[t] (f^[n] x))) ↔ ∃ t, A (f^[t] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    let y := f^[n] x
    change (∃ t, A (f^[t] (f y))) ↔ ∃ t, A (f^[t] y)
    constructor
    · rintro ⟨t,H⟩
      exact ⟨t+1, by rwa [Function.iterate_succ_apply]⟩
    · rintro ⟨t,H⟩
      cases t with
      | zero =>
        obtain ⟨k,pos,_,back⟩ := bounded_period hf y
        refine ⟨k-1,?_⟩
        rw [← Function.iterate_succ_apply,show (k-1).succ=k by omega,back]
        exact H
      | succ t =>
        exact ⟨t,by rwa [Function.iterate_succ_apply] at H⟩

theorem hits_bounded [Fintype α] (hf : Injective f) (A : α → Prop) (x : α)
    (hit : ∃ t, A (f^[t] x)) :
    ∃ t < Fintype.card α, A (f^[t] x) ∧ ∀ i < t, ¬ A (f^[i] x) := by
  classical
  let k := Nat.find hit
  have hk := Nat.find_spec hit
  change A (f^[k] x) at hk
  have minimal : ∀ i < k, ¬ A (f^[i] x) := fun i h => Nat.find_min hit h
  have bound : k < Fintype.card α := by
    obtain ⟨p,hp,hcard,back⟩ := bounded_period hf x
    by_contra! h
    have T : k-p<k := by omega
    apply minimal (k-p) T
    rw [show k=k-p+p by omega,Function.iterate_add_apply,back] at hk
    exact hk
  exact ⟨k,bound,hk,minimal⟩

/-- First positive return to marked states; no repetition of any state
    before return, even when the endpoint equals the starting state. -/
theorem excursion [Fintype α] (hf : Injective f) (A : α → Prop) (x : α)
    (start : A x) :
    ∃ t, 0<t ∧ t≤Fintype.card α ∧ A (f^[t] x) ∧
      (∀ i, 0<i → i<t → ¬ A (f^[i] x)) ∧
      (∀ i j, i<t → j<t → f^[i] x = f^[j] x → i=j) := by
  classical
  obtain ⟨p,pos,bound,back⟩ := bounded_period hf x
  have hit : ∃ t, 0<t ∧ A (f^[t] x) := ⟨p,pos,back.symm ▸ start⟩
  let t := Nat.find hit
  obtain ⟨tt,mark⟩ := Nat.find_spec hit
  have small : ∀ i, 0<i → i<t → ¬ A (f^[i] x) :=
    fun i hi ij hit' => Nat.find_min hit ij ⟨hi,hit'⟩
  refine ⟨t,tt,(Nat.find_min' hit ⟨pos,back.symm ▸ start⟩).trans bound,mark,small,?_⟩
  intro i j hi hj same
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · have E := cancel_visit hf x (i:=i) (j:=j) (by omega) same
    exact small (j-i) (by omega) (by omega) (E.symm ▸ start)
  · have E := cancel_visit hf x (i:=j) (j:=i) (by omega) same.symm
    exact small (i-j) (by omega) (by omega) (E.symm ▸ start)

#print axioms bounded_period
#print axioms hits_bounded
#print axioms excursion
end BurningVerified.DartCycle
