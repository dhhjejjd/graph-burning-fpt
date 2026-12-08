import BandEnd

namespace BurningVerified.Symbolic

open CapacityList BurningBand
open scoped BigOperators

theorem smallLimit_bound (p q len : ℕ) :
    smallLimit p q len ≤ (4096*(p+q+2)^2)^2 * 64^len := by
  have A := chosen_cutoff_quadratic p q
  have B : 2^findExponent p q ≤ 4096*(p+q+2)^2 := by omega
  have K : (2:ℕ)^(3*len) = 8^len := by
    rw [Nat.pow_mul]
  have L : (8^len : ℕ)^2 = 64^len := by
    rw [← Nat.pow_mul,Nat.mul_comm len 2,Nat.pow_mul]
  unfold smallLimit
  rw [Nat.pow_add,K,Nat.mul_pow,L]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left B 2)

theorem row_uniform {s : ℕ} (d : Profile s) (H : Finset ℕ) (n D : ℕ)
    (top : ∀ i,d i ≤ D) : (rows d H n).length ≤ (D+1)^s := by
  apply (rows_count d H n).trans
  calc
    _ ≤ ∏ _ : Fin s, (D+1) := Finset.prod_le_prod' (fun i _ => Nat.succ_le_succ (top i))
    _ = _ := by simp

theorem band_cap {s : ℕ} (d : Profile s) (D q p n : ℕ)
    (top : ∀ i, d i < smallLimit p q n) (max_eq : D = (List.ofFn d).max?.getD 0) :
    D/2+s+q ≤ (4096*(p+q+2)^2)^2 * 64^n + s + q := by
  have M : D ≤ smallLimit p q n := by
    rw [max_eq]
    cases E : (List.ofFn d).max? with
    | none => exact Nat.zero_le _
    | some z =>
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.max?_mem E)
      exact (top i).le
  exact Nat.add_le_add_right (Nat.add_le_add_right
    ((Nat.div_le_self _ _).trans (M.trans (smallLimit_bound p q n))) _) _

#print axioms smallLimit_bound
#print axioms row_uniform
#print axioms band_cap
end BurningVerified.Symbolic
