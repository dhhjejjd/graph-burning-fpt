import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

namespace BurningRound11

theorem highEligible (d r : ℕ) (H : d/2 ≤ r) : d ≤ 2*r+1 := by omega

theorem replaceCheaper (old new : ℕ → ℕ) (I : Finset ℕ)
    (h : ∀ i ∈ I, new i ≤ old i) :
    ∑ i ∈ I, (2*new i+1) ≤ ∑ i ∈ I, (2*old i+1) := by
  apply Finset.sum_le_sum
  intro i hi
  have H := h i hi
  omega

theorem staticCap (A S : ℕ) (H : S ≤ 142736*A^2) : A+S.sqrt ≤ 400*A := by
  have W : S≤(378*A)^2 := by nlinarith
  have U : S.sqrt≤378*A := by
    have Q := Nat.sqrt_le S
    by_contra! N
    have Z : (378*A)*(378*A)<S.sqrt*S.sqrt :=
      Nat.mul_lt_mul_of_lt_of_le N N.le (by omega)
    nlinarith
  omega

/-- A consecutive window of P+q labels has P surviving indices even
    when the forbidden set contains arbitrary points outside it. -/
theorem enoughHigh (B P q : ℕ) (H : Finset ℕ) (hq : H.card≤q) :
    P ≤ ((Finset.range (P+q)).filter (fun a => B+a ∉ H)).card := by
  classical
  let bad := (Finset.range (P+q)).filter (fun a => B+a ∈ H)
  have hj : Function.Injective (fun a : Nat => B+a) := fun a b E => by change B+a=B+b at E; omega
  have C : (bad.image (fun a => B+a)).card = bad.card :=
    Finset.card_image_of_injective _ hj
  have S : bad.image (fun a => B+a) ⊆ H := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ha).2
  have Q := Finset.card_le_card S
  rw [C] at Q
  have E : ((Finset.range (P+q)).filter (fun a => B+a ∉ H)) =
      (Finset.range (P+q)) \ bad := by
    ext a
    simp [bad]
    tauto
  rw [E,Finset.card_sdiff_of_subset (Finset.filter_subset _ _),Finset.card_range]
  change P ≤ P+q-bad.card
  omega

#print axioms highEligible
#print axioms staticCap
#print axioms enoughHigh
end BurningRound11
