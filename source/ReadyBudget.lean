import OutputBudget
set_option maxHeartbeats 5100000
namespace BurningVerified.Symbolic.Refute.Transport

/-- Unlike PlanHeightReady, this also covers the left guard when the window
    is empty: no claim about an in-window level suffices in that case. -/
def PlanPayloadReady (c : ℕ) (plan : PlanOracle) : Prop :=
  PlanHeightReady c plan ∧
  ∀ n base h P, plan n base=some P → matrixHeight ⟨n+1,base⟩ h →
    fitsHeight (c*(h+1)) (P.lo-1)

def rootTraceHeight (c h D : ℕ) : ℕ :=
  c*(((c+2)*(D+1))^D)*(h+1)

theorem SliceTrace.depth_add_width {plan : PlanOracle} {t : ℕ} {A B : Numbered}
    (T : SliceTrace plan t A B) : t+B.width=A.width := by
  induction T with
  | root => simp
  | step n base P B T E J ih =>
    rw [windowChild_width _ _ _ _ B J]
    change _+(n+1)=_ at ih
    omega

theorem tracePayload_of_root (c h : ℕ) (C : 1≤c) (plan : PlanOracle) (A : Numbered)
    (R : matrixHeight A h) (Q : PlanPayloadReady c plan) :
    TracePayloadReady plan A (rootTraceHeight c h A.width) := by
  intro t n base P T E
  obtain ⟨g,G,K⟩ := actual_trace_height c C plan Q.1 h t A _ R T
  have B : t≤A.width := by have X := T.depth_add_width; omega
  have L : (((c+2)*(A.width+1))^t)≤(((c+2)*(A.width+1))^A.width) :=
    Nat.pow_le_pow_right (by positivity) B
  have Y : c*(g+1)≤rootTraceHeight c h A.width := by
    unfold rootTraceHeight
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c (K.trans (Nat.mul_le_mul_right _ L))
  have N : g≤c*(g+1) := (Nat.le_succ _).trans (by
    simpa using Nat.mul_le_mul_right (g+1) C)
  obtain ⟨D,W⟩ := Q.1 n base g P E G
  exact ⟨matrixHeight_mono (N.trans Y) G,fun i=>fitsHeight_mono Y (D i),
    fun j J=>fitsHeight_mono Y (W j J),fitsHeight_mono Y (Q.2 n base g P E G)⟩

theorem boundedTree_signedBinary_from_root (c k h : ℕ) (K : 1≤k)
    (plan : PlanOracle) (support : Numbered→Option (List ℕ)) (A : Numbered) (p : Proof)
    (R : matrixHeight A h) (Q : PlanPayloadReady k plan)
    (E : boundedTree (cubicLevelCap c) plan (smallSupportOracle (rootTraceHeight k h A.width) support)
        A.width A.rows=some p) :
    checkNumbered A p=true ∧ Planar.purePlanarTree p=true ∧
      integerBitUnits (proofIntegers p)≤
        signedBinaryBudget c A.width (rootTraceHeight k h A.width) A.rows.length :=
  boundedTree_signedBinary c _ plan support A (tracePayload_of_root k h K plan A R Q) p E

#print axioms boundedTree_signedBinary_from_root
end BurningVerified.Symbolic.Refute.Transport
