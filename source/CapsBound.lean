import TreePayload
open scoped BigOperators
set_option maxHeartbeats 4900000
namespace BurningVerified.Symbolic.Refute.Transport

def payloadPolyExponent (D H : ℕ) :=
  D+H+D*(H+1)+(2*D+1)

theorem capsAt_terms (D H n : ℕ) :
    (capsAt D H n).terms≤(max 1 D)^(n+1) := by
  induction n with
  | zero => simp [capsAt,baseCaps]
  | succ n ih =>
    change max D ((capsAt D H n).terms*D)≤_
    rw [Nat.pow_succ]
    apply max_le
    · have T : 0<(max 1 D)^(n+1) := pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) _
      exact (le_max_right 1 D).trans (Nat.le_mul_of_pos_left _ T)
    · exact Nat.mul_le_mul ih (le_max_right 1 D)

theorem capsAt_coeff (D H n : ℕ) :
    (capsAt D H n).coeff≤2^(H+n*D*(H+1)) := by
  induction n with
  | zero => simp [capsAt,baseCaps]
  | succ n ih =>
    change max (2^H) ((capsAt D H n).coeff*2^(D*(H+1)))≤_
    apply max_le
    · exact Nat.pow_le_pow_right (by decide) (by simp)
    · refine (Nat.mul_le_mul_right _ ih).trans_eq ?_
      rw [← Nat.pow_add]
      congr 1
      ring

theorem capsAt_uses (D H n : ℕ) : (capsAt D H n).uses≤D+1+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change max (D+1) ((capsAt D H n).uses+1)≤_
    exact max_le (by omega) (by omega)

theorem capsAt_mult (D H n : ℕ) (K : n≤D) :
    (capsAt D H n).mult≤2^(farkasHeight D H+n*payloadPolyExponent D H) := by
  induction n with
  | zero => simp [capsAt,baseCaps]
  | succ n ih =>
    change max (2^(farkasHeight D H))
      (max (capsAt D H n).mult
      ((capsAt D H n).uses*(2^(D+H+D*(H+1))*(capsAt D H n).mult)))≤_
    have M := ih (by omega)
    apply max_le (Nat.pow_le_pow_right (by decide) (by simp))
    apply max_le
    · exact M.trans (Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul]; omega))
    · have U : (capsAt D H n).uses≤2^(2*D+1) :=
        (capsAt_uses _ _ _).trans ((show D+1+n≤2*D+1 by omega).trans
          ((Nat.le_succ _).trans (pow2_covers_succ _)))
      refine (Nat.mul_le_mul U (Nat.mul_le_mul_left _ M)).trans_eq ?_
      rw [← Nat.pow_add,← Nat.pow_add]
      unfold payloadPolyExponent
      congr 1
      ring

theorem capsAt_level (D H n : ℕ) : (capsAt D H n).level=2^H := by
  induction n with
  | zero => rfl
  | succ n ih => simp [capsAt,growCaps,ih]

theorem capsAt_fields (D H n : ℕ) (K : n≤D) :
    localFields (capsAt D H n)≤max (1+2*(2*D+1)) (2+2*(max 1 D)^(D+1)) := by
  unfold localFields
  have T := capsAt_terms D H n
  have U := capsAt_uses D H n
  have X : (max 1 D)^(n+1)≤(max 1 D)^(D+1) :=
    Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (by omega)
  have Q := T.trans X
  exact max_le_max (by omega) (by omega)

#print axioms capsAt_mult
#print axioms capsAt_fields
end BurningVerified.Symbolic.Refute.Transport
