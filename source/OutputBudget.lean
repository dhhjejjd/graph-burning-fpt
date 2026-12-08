import CertificateBits
set_option maxHeartbeats 5100000
namespace BurningVerified.Symbolic.Refute.Transport

def treeNodeBudget (c D : ℕ) : ℕ := 2*(cubicBudgetBase c D)^D
def nodeFieldBudget (D : ℕ) : ℕ := max (1+2*(2*D+1)) (2+2*(max 1 D)^(D+1))
def payloadHeightBudget (D H : ℕ) : ℕ :=
  1+farkasHeight D H+D*payloadPolyExponent D H+H+D*D*(H+1)
def outputScalarCeiling (c D H rows : ℕ) : ℕ :=
  max (2^(payloadHeightBudget D H)) (max D (rows+treeNodeBudget c D))
def signedBinaryBudget (c D H rows : ℕ) : ℕ :=
  treeNodeBudget c D*nodeFieldBudget D*((outputScalarCeiling c D H rows).log2+2)

theorem log2_monotone_nat {x y : ℕ} (H : x≤y) : x.log2≤y.log2 := by
  by_cases N : x=0
  · simp [N]
  · have P : y≠0 := by omega
    exact (Nat.le_log2 P).mpr ((Nat.log2_self_le N).trans H)

theorem caps_fieldCeiling_bound (c D H n rows nodes : ℕ) (N : n≤D)
    (K : nodes≤treeNodeBudget c D) :
    fieldCeiling (capsAt D H n) rows n nodes≤outputScalarCeiling c D H rows := by
  let I := payloadHeightBudget D H
  let B := outputScalarCeiling c D H rows
  have S : 2^I≤B := le_max_left _ _
  have A : 1≤I := by unfold I payloadHeightBudget;omega
  have M : (capsAt D H n).mult≤2^I := by
    apply (capsAt_mult D H n N).trans
    apply Nat.pow_le_pow_right (by decide)
    have T := Nat.mul_le_mul_right (payloadPolyExponent D H) N
    unfold I payloadHeightBudget
    omega
  have C : (capsAt D H n).coeff≤2^I := by
    apply (capsAt_coeff D H n).trans
    apply Nat.pow_le_pow_right (by decide)
    have T := Nat.mul_le_mul_right (H+1) (Nat.mul_le_mul_right D N)
    unfold I payloadHeightBudget
    omega
  have L : (capsAt D H n).level≤2^I := by
    rw [capsAt_level]
    apply Nat.pow_le_pow_right (by decide)
    unfold I payloadHeightBudget
    omega
  have Two : 2≤2^I := by
    simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) A
  have E : max n (rows+nodes)≤B := by
    exact (max_le_max N (Nat.add_le_add_left K _)).trans (le_max_right _ _)
  unfold fieldCeiling
  exact max_le (Two.trans S) (max_le (M.trans S) (max_le (L.trans S) (max_le (C.trans S) E)))

/-- End-to-end integer-field budget for the *actual* proof returned by the
    bounded-tree generator. Brackets and formatting are not counted as
    integer bits. No successful external status is trusted. -/
theorem boundedTree_signedBinary (c H : ℕ) (plan : PlanOracle) (support : Numbered→Option (List ℕ))
    (A : Numbered) (V : TracePayloadReady plan A H) (p : Proof)
    (E : boundedTree (cubicLevelCap c) plan (smallSupportOracle H support) A.width A.rows=some p) :
    checkNumbered A p=true ∧ Planar.purePlanarTree p=true ∧
      integerBitUnits (proofIntegers p)≤signedBinaryBudget c A.width H A.rows.length := by
  obtain ⟨S,P,_,N⟩ := cubic_cert_bound c A.width A.width le_rfl plan (smallSupportOracle H support) A.rows p E
  have J : (⟨A.width,A.rows⟩ : Numbered)=A := by cases A; rfl
  rw [J] at S
  have T : SliceTrace plan 0 A ⟨A.width,A.rows⟩ := J.symm ▸ SliceTrace.root A
  have B := boundedTree_payload A.width H support (cubicLevelCap c) plan A le_rfl V A.width 0 A.rows p T E
  have X : (proofShape p).nodes≤treeNodeBudget c A.width := by unfold treeNodeBudget;omega
  have Y := capsAt_fields A.width H A.width le_rfl
  have Z := log2_monotone_nat (caps_fieldCeiling_bound c A.width H A.width A.rows.length _ le_rfl X)
  have W := certificate_field_bits (capsAt A.width H A.width) A p B P S
  exact ⟨S,P,W.trans (Nat.mul_le_mul (Nat.mul_le_mul X Y) (by omega))⟩

#print axioms boundedTree_signedBinary
end BurningVerified.Symbolic.Refute.Transport
