import LLLSteps3
set_option maxHeartbeats 4500000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan

/-- A strict 3/4 potential contraction lowers log2 of the cube, since
    (3/4)^3 < 1/2. Thus one common integer rank handles each swap. -/
def logCube (p : ℕ) : ℕ := (p^3).log2

theorem logCube_swap (x y : ℕ) (X : 0<x) (Y : 0<y) (H : 4*x<3*y) :
    logCube x<logCube y := by
  have U : (4*x)^3<(3*y)^3 := Nat.pow_lt_pow_left H (by decide)
  rw [Nat.mul_pow,Nat.mul_pow] at U
  norm_num at U
  have W : 2*x^3≤y^3 := by omega
  have X3 : x^3≠0 := (pow_pos X _).ne'
  have Y3 : y^3≠0 := (pow_pos Y _).ne'
  apply (Nat.log2_lt X3).2
  have V := (Nat.log2_eq_iff Y3).mp (rfl : (y^3).log2=(y^3).log2)
  have K : y^3<2*2^(y^3).log2 := by simpa only [pow_succ,mul_comm] using V.2
  by_contra! A
  exact (not_lt_of_ge ((Nat.mul_le_mul_left 2 A).trans W)) K

def phaseRank (T : Tet) (second : Bool) (U : Basis3) : ℕ :=
  2*logCube (potentialNat T U)+(if second then 0 else 1)

def PhaseGood (T : Tet) (second : Bool) (U : Basis3) : Prop :=
  U.Unimodular ∧ (second=true → Stable₁₂ (metricOf T U))

def PhaseResult (T : Tet) (second : Bool) (U : Basis3) : Basis3 ⊕ (Bool × Basis3) → Prop
  | .inl v => v.Unimodular ∧ (metricOf T v).Reduced
  | .inr (b,v) => PhaseGood T b v ∧ phaseRank T b v<phaseRank T second U

def lllStep (T : Tet) (second : Bool) (U : Basis3) : Basis3 ⊕ (Bool × Basis3) :=
    if second then
      let R := size₃₁ T (size₃₂ T U)
      let M := metricOf T R
      if M.g₃ < (3/4-M.m₂₃^2)*M.g₂ then .inr (false,swap₂₃ R) else .inl R
    else
      let V := size₂ T U
      let M := metricOf T V
      if M.g₂ < (3/4-M.m₁₂^2)*M.g₁ then .inr (false,swap₁₂ V) else .inr (true,V)

theorem lll_false_valid (T : Tet) (U : Basis3) (D : T.det≠0) (R : U.Unimodular) :
    PhaseResult T false U (lllStep T false U) := by
  let V := size₂ T U
  let m := metricOf T V
  have DV : V.Unimodular := preserved_det _ _ (size₂_det T U) R
  have P := size₂_potential T U
  change potentialNat T V=potentialNat T U at P
  unfold lllStep
  dsimp only
  change PhaseResult T false U
    (if m.g₂ < (3/4-m.m₁₂^2)*m.g₁ then .inr (false,swap₁₂ V) else .inr (true,V))
  split
  · rename_i X
    let S := swap₁₂ V
    have DS : S.Unimodular := negated_det _ _ (det_swap₁₂ V) DV
    have A := logCube_swap _ _ (potentialNat_pos T S D DS) (potentialNat_pos T V D DV)
      (swap₁₂_potential_drop T V D DV X)
    change logCube (potentialNat T S)<logCube (potentialNat T V) at A
    rw [P] at A
    have Z : phaseRank T false S<phaseRank T false U := by
      simp only [phaseRank,Bool.false_eq_true,if_false]
      omega
    exact ⟨⟨DS,by simp⟩,Z⟩
  · rename_i X
    have Y : Stable₁₂ m := ⟨size₂_mu T U D R,le_of_not_gt X⟩
    have Z : phaseRank T true V<phaseRank T false U := by simp [phaseRank,P]
    exact ⟨⟨DV,fun _=>Y⟩,Z⟩

theorem lll_true_valid (T : Tet) (U : Basis3) (D : T.det≠0) (R : U.Unimodular)
    (I : Stable₁₂ (metricOf T U)) :
    PhaseResult T true U (lllStep T true U) := by
  let V := size₃₂ T U
  let W := size₃₁ T V
  let m := metricOf T W
  have DV : V.Unimodular := preserved_det _ _ (size₃₂_det T U) R
  have DW : W.Unimodular := preserved_det _ _ (size₃₁_det T V) DV
  have P : potentialNat T W=potentialNat T U :=
    (size₃₁_potential T V).trans (size₃₂_potential T U)
  obtain ⟨A1,A2,A3,A4⟩ := size₃₂_metric T U D R
  obtain ⟨B1,B2,B3,B4,B5⟩ := size₃₁_metric T V D DV
  have J : Stable₁₂ (metricOf T W) := by
    unfold Stable₁₂ at I ⊢
    rw [B3,B4,B5,A2,A3,A4]
    exact I
  have K : |m.m₂₃|≤1/2 := by change |(metricOf T W).m₂₃|≤_; rw [B2]; exact A1
  unfold lllStep
  dsimp only
  change PhaseResult T true U
    (if m.g₃ < (3/4-m.m₂₃^2)*m.g₂ then .inr (false,swap₂₃ W) else .inl W)
  split
  · rename_i X
    let S := swap₂₃ W
    have DS : S.Unimodular := negated_det _ _ (det_swap₂₃ W) DW
    have A := logCube_swap _ _ (potentialNat_pos T S D DS) (potentialNat_pos T W D DW)
      (swap₂₃_potential_drop T W D DW X)
    change logCube (potentialNat T S)<logCube (potentialNat T W) at A
    rw [P] at A
    have Z : phaseRank T false S<phaseRank T true U := by
      simp only [phaseRank,Bool.false_eq_true,if_false,if_true]
      omega
    exact ⟨⟨DS,by simp⟩,Z⟩
  · rename_i X
    exact ⟨DW,full_stable_reduced T W D DW J B1 K (le_of_not_gt X)⟩

theorem lll_step_valid (T : Tet) (s : Bool) (U : Basis3) (D : T.det≠0)
    (R : PhaseGood T s U) : PhaseResult T s U (lllStep T s U) := by
  cases s
  · exact lll_false_valid T U D R.1
  · exact lll_true_valid T U D R.1 (R.2 rfl)

#print axioms lll_step_valid
end BurningVerified.Symbolic.Refute.Spatial
