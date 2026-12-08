import VerifiedPlans
open scoped BigOperators
set_option maxHeartbeats 4000000
namespace BurningVerified.Symbolic.Refute.Transport
open Planar

theorem leavesBudget_le {cap : ℕ→ℕ} (n F : ℕ) (H : ∀ d,0<d → d≤n → cap d+2≤F) :
    leavesBudget cap n≤F^n := by
  induction n generalizing F with
  | zero => simp [leavesBudget]
  | succ n ih =>
    rw [leavesBudget,Nat.pow_succ']
    refine Nat.mul_le_mul (H (n+1) (by omega) le_rfl) (ih F ?_)
    intro d D L
    exact H d D (by omega)

def cubicBudgetBase (c d : ℕ) := (4*c+3)*(max 1 d)^3

theorem cap_le_cubicBudgetBase (c d i : ℕ) (H : i≤d) :
    cubicLevelCap c i+2≤cubicBudgetBase c d := by
  let t := max 1 d
  have M : i^3≤t^3 := Nat.pow_le_pow_left (H.trans (le_max_right _ _)) _
  have N : 1≤t^3 := one_le_pow₀ (le_max_left _ _)
  have A := Nat.mul_le_mul_left (4*c) M
  have B := Nat.mul_le_mul_left 3 N
  change 4*c*i^3+1+2≤(4*c+3)*t^3
  rw [Nat.add_mul]
  omega

theorem cubic_leaves_bound (c d : ℕ) : leavesBudget (cubicLevelCap c) d≤(cubicBudgetBase c d)^d :=
  leavesBudget_le _ _ (fun i _ I=>cap_le_cubicBudgetBase c d i I)

theorem cubicBudgetBase_mono (c : ℕ) {a b : ℕ} (H : a≤b) :
    cubicBudgetBase c a≤cubicBudgetBase c b := by
  unfold cubicBudgetBase
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_left (max_le_max le_rfl H) _

theorem cubicBudgetBase_pos (c d : ℕ) : 0<cubicBudgetBase c d := by
  unfold cubicBudgetBase
  have A : 1≤max 1 d := le_max_left _ _
  have B : 1≤(max 1 d)^3 := one_le_pow₀ A
  exact Nat.mul_pos (by omega) (by omega)

theorem cubic_cert_bound (c n D : ℕ) (H : n≤D) (plan : PlanOracle) (leaf : LeafOracle)
    (base : List Row) (p : Proof)
    (P : boundedTree (cubicLevelCap c) plan leaf n base=some p) :
    checkNumbered ⟨n,base⟩ p=true ∧ purePlanarTree p=true ∧
      (proofShape p).leaves≤(cubicBudgetBase c D)^D ∧
      (proofShape p).nodes+1≤2*(cubicBudgetBase c D)^D := by
  have ⟨A,B,L,N⟩ := boundedTree_checked _ _ _ _ _ _ P
  have Q := (cubic_leaves_bound c n).trans
    ((Nat.pow_le_pow_left (cubicBudgetBase_mono c H) n).trans (Nat.pow_le_pow_right (cubicBudgetBase_pos c D) H))
  exact ⟨A,B,L.trans Q,N.trans (Nat.mul_le_mul_left 2 Q)⟩

#print axioms cubic_cert_bound
end BurningVerified.Symbolic.Refute.Transport
