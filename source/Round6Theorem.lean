import ExactOddPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BurningPartition
open BurningOrdinary

def admissible (p q n : ℕ) : Prop :=
  16 ≤ 2*2^n ∧ 8*(p+1+q+1) ≤ 2*2^n ∧
    2*(q+p*(24*(n+1)+1))+2 < (2*2^n)/4

instance (p q n : ℕ) : Decidable (admissible p q n) := by
  unfold admissible
  infer_instance

theorem admissible_mono {p q p' q' n : ℕ}
    (hp : p' ≤ p) (hq : q' ≤ q) (ok : admissible p q n) :
    admissible p' q' n := by
  have h := Nat.mul_le_mul_right (24*(n+1)+1) hp
  unfold admissible at ok ⊢
  omega

theorem pow_ge_square (n : ℕ) (hn : 4≤n) : n^2 ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases H : 4 ≤ n
    · have A := ih H
      have B := Nat.mul_le_mul_right n H
      calc
        (n+1)^2 ≤ 2*n^2 := by nlinarith
        _ ≤ 2*2^n := Nat.mul_le_mul_left 2 A
        _ = 2^(n+1) := by simp [Nat.pow_succ,Nat.mul_comm]
    · have E : n = 3 := by omega
      subst n
      decide

theorem cutoff_exists (p q : ℕ) : ∃ n, admissible p q n := by
  let a := p+q+2
  let n := 128*a
  have n4 : 4 ≤ n := by dsimp [n,a]; omega
  have P := pow_ge_square n n4
  have pa : p ≤ a := by dsimp [a]; omega
  have qa : q ≤ a := by dsimp [a]; omega
  have a1 : 1 ≤ a := by dsimp [a]; omega
  have np := Nat.mul_le_mul_right (n+1) pa
  have nn : n^2 = 128*(a*n) := by dsimp [n]; ring
  have an := Nat.mul_le_mul_left a n4
  have Q : 4*(2*(q+p*(24*(n+1)+1))+2)+4 ≤ 2*2^n := by
    -- 256*a*n dominates both the 192*a*n leading term and all overhead.
    nlinarith
  refine ⟨n, ?_, ?_, ?_⟩
  · nlinarith
  · dsimp [a,n] at *
    nlinarith
  · omega

noncomputable def minExponent (p q : ℕ) : ℕ := Nat.find (cutoff_exists p q)

theorem minExponent_ok (p q : ℕ) : admissible p q (minExponent p q) :=
  Nat.find_spec (cutoff_exists p q)

theorem minExponent_min (p q n : ℕ) (H : admissible p q n) : minExponent p q ≤ n :=
  Nat.find_min' (cutoff_exists p q) H

theorem minPower_min (p q b : ℕ) (H : admissible p q b) :
    2*2^(minExponent p q) ≤ 2*2^b := by
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (minExponent_min p q b H))

/-- The slack form: the last bin takes exactly the residual mass and all
    other bins meet their targets exactly. No limit on the location of holes. -/
theorem punctured_odds_reduced (H : Finset ℕ) (m p n : ℕ) (D : Fin (p+1) → ℕ)
    (hH : H ⊆ Finset.range m) (good : admissible p H.card n)
    (demand : ∀ i, (2^n)^2 ≤ D i)
    (budget : ∑ i, D i ≤ m^2 - ∑ x ∈ H, odd x) :
    ∃ B : Fin (p+1) → List ℕ,
      (List.ofFn B).flatten.Perm (stream H ∅ 0 m) ∧
      (∀ i : Fin p, mass odd (B i.castSucc) = D i.castSucc) ∧
      mass odd (B (Fin.last p)) =
        D (Fin.last p) + (m^2 - ∑ x ∈ H, odd x) - ∑ i, D i := by
  classical
  let K := 2*2^n
  let V := mass odd (stream H ∅ 0 m)
  have Vm : V + ∑ x ∈ H, odd x = m^2 := stream_odd_budget H m hH
  have VE : V = m^2 - ∑ x ∈ H, odd x := by omega
  have dV : ∑ i, D i ≤ V := by rwa [VE]
  have lastD : D (Fin.last p) ≤ ∑ i, D i := by
    rw [Fin.sum_univ_castSucc D]; omega
  have hm : K/2 ≤ m := by
    by_contra! LT
    have h := Nat.pow_lt_pow_left LT (by decide : (2:ℕ) ≠ 0)
    have J := demand (Fin.last p)
    have Z : K/2 = 2^n := by dsimp [K]; omega
    rw [← Z] at J
    omega
  let E : Fin (p+1) → ℕ := Fin.lastCases (D (Fin.last p) + (V-∑ i, D i))
    (fun i => D i.castSucc)
  have Esum : ∑ i, E i = V := by
    rw [Fin.sum_univ_castSucc E]
    simp only [E,Fin.lastCases_castSucc,Fin.lastCases_last]
    have T := Fin.sum_univ_castSucc D
    omega
  have eleg : ∀ i, (K/2)^2 ≤ E i := by
    intro i
    apply Fin.lastCases (motive:=fun i => (K/2)^2 ≤ E i) _ _ i
    · simp only [E,Fin.lastCases_last]
      have h := demand (Fin.last p)
      have Z : K/2 = 2^n := by dsimp [K]; omega
      rw [← Z] at h
      omega
    · intro i
      simp only [E,Fin.lastCases_castSucc]
      have h := demand i.castSucc
      have Z : K/2 = 2^n := by dsimp [K]; omega
      rw [← Z] at h
      omega
  obtain ⟨B,P,eq⟩ := exact_partition_core H p n K m E rfl good.1 good.2.1
    (by have H := good.2.2; change _ < K/4 at H; dsimp [K] at *; nlinarith)
    hm eleg Esum
  refine ⟨B,P,?_,?_⟩
  · intro i; simpa [E] using eq i.castSucc
  · rw [eq, ← VE]
    simp only [E,Fin.lastCases_last]
    omega

/-- Original threshold, with the existence of the least admissible power
    discharged in Lean. -/
theorem punctured_odds_min_cutoff (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ)
    (hH : H ⊆ Finset.range m)
    (demand : ∀ i, 4*(2*2^(minExponent p H.card))^2 ≤ D i)
    (budget : ∑ i, D i ≤ m^2 - ∑ x ∈ H, odd x) :
    ∃ B : Fin (p+1) → List ℕ,
      (List.ofFn B).flatten.Perm (stream H ∅ 0 m) ∧
      (∀ i : Fin p, mass odd (B i.castSucc) = D i.castSucc) ∧
      mass odd (B (Fin.last p)) =
        D (Fin.last p) + (m^2 - ∑ x ∈ H, odd x) - ∑ i, D i :=
  punctured_odds_reduced H m p _ D hH (minExponent_ok p H.card)
    (fun i => le_trans (by nlinarith [demand i]) (demand i)) budget

#print axioms cutoff_exists
#print axioms punctured_odds_reduced
#print axioms punctured_odds_min_cutoff
end BurningPartition
