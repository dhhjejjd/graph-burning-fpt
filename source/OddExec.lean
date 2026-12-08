import ExactExec
import Round6Theorem

namespace BurningPartition
open BurningOrdinary

def oddRun (H : Finset ℕ) (m p n : ℕ) (D : Fin (p+1) → ℕ) :
    Option (Fin (p+1) → List ℕ) :=
  let V := m^2 - ∑ x ∈ H, odd x
  let E : Fin (p+1) → ℕ := Fin.lastCases (D (Fin.last p) + (V-∑ i, D i))
    (fun i => D i.castSucc)
  exactRun H p n (2*2^n) m E

/-- The slack form: the last bin takes exactly the residual mass and all
    other bins meet their targets exactly. No limit on the location of holes. -/
theorem oddRun_ok (H : Finset ℕ) (m p n : ℕ) (D : Fin (p+1) → ℕ)
    (hH : H ⊆ Finset.range m) (good : admissible p H.card n)
    (demand : ∀ i, (2^n)^2 ≤ D i)
    (budget : ∑ i, D i ≤ m^2 - ∑ x ∈ H, odd x) :
    ∃ B : Fin (p+1) → List ℕ,
      oddRun H m p n D = some B ∧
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
  obtain ⟨B,Run,P,eq⟩ := exactRun_ok H p n K m E rfl good.1 good.2.1
    (by have H := good.2.2; change _ < K/4 at H; dsimp [K] at *; nlinarith)
    hm eleg Esum
  refine ⟨B,?_,P,?_,?_⟩
  · unfold oddRun
    rw [← VE]
    exact Run
  · intro i; simpa [E] using eq i.castSucc
  · rw [eq, ← VE]
    simp only [E,Fin.lastCases_last]
    omega

#print axioms oddRun_ok
end BurningPartition
