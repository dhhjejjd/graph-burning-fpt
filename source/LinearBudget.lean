import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

namespace BurningRound10

/-- Uniform induction step for the wide-regime prefix weight budget. -/
theorem linear_budget_step (A i S u increment : ℕ)
    (hS : S ≤ 129600*A*i) (hi : i≤A) (hu : u*u≤S)
    (hinc : increment≤1936*A+352*u) :
    S+increment≤129600*A*(i+1) := by
  have H : 129600*A*i ≤ 129600*A*A := Nat.mul_le_mul_left _ hi
  have hU : u ≤ 360*A := by
    by_contra! N
    have J : (360*A)*(360*A) < u*u :=
      Nat.mul_lt_mul_of_lt_of_le N N.le (by omega)
    nlinarith
  nlinarith

/-- Prices and baseline capacities needed in the wide-box regime. -/
theorem mirror_quota_headroom (K p N W : ℕ)
    (Nbound : 2*N≤K) (pbound : 16*p≤K) (Wbound : 3*K*K≤W) :
    2*K*(N+p) ≤ W := by
  have H : N+p≤K := by omega
  exact (Nat.mul_le_mul_left (2*K) H).trans (by nlinarith)

#print axioms linear_budget_step
#print axioms mirror_quota_headroom
end BurningRound10
