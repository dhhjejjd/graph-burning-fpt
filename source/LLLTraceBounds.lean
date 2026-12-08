import LLLSizeBounds
set_option maxHeartbeats 1500000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan

def LLLColumnsBound (T : Tet) (U : Basis3) (M : ℚ) : Prop :=
  (tetDen T:ℚ)^2*sqQ3 (col₁ T U)≤2*M ∧
  (tetDen T:ℚ)^2*sqQ3 (col₂ T U)≤2*M ∧
  (tetDen T:ℚ)^2*sqQ3 (col₃ T U)≤2*M

def LLLStateBound (T : Tet) (U : Basis3) (M : ℚ) : Prop :=
  (potentialNat T U:ℚ)≤M ∧ invariant₃ T≤M ∧ LLLColumnsBound T U M

theorem half_sq_scaled_le (q s M : ℚ) (H : |q|≤1/2) (S : 0≤s) (G : s≤M) :
    q^2*s≤M/4 := by
  have A := mul_le_mul_of_nonneg_right (halfSquare q H) S
  linarith only [A,G]

theorem size₂_bounded (T : Tet) (U : Basis3) (D : T.det≠0) (Q : U.Unimodular)
    (M : ℚ) (H : LLLStateBound T U M) :
    LLLStateBound T (size₂ T U) M := by
  let V := size₂ T U
  let m := metricOf T V
  let s : ℚ := (tetDen T:ℚ)^2
  have Qv : V.Unimodular := preserved_det _ _ (size₂_det T U) Q
  obtain ⟨A,B,_⟩ := scaled_gram_bounds T V D Qv
  have P : (potentialNat T V:ℚ)≤M := by
    change (potentialNat T (size₂ T U):ℚ)≤M
    rw [size₂_potential]
    exact H.1
  have I : 0<M := (show (0:ℚ)<potentialNat T V by exact_mod_cast potentialNat_pos T V D Qv).trans_le P
  have E : sqQ3 (col₂ T V)=m.m₁₂^2*m.g₁+m.g₂ :=
    sqGram_b _ _ _ (cols_volume_ne T V D Qv)
  have J := half_sq_scaled_le m.m₁₂ (s*m.g₁) M (size₂_mu T U D Q)
    (mul_nonneg (sq_nonneg _) (gramRegular _ _ _ (cols_volume_ne T V D Qv)).1.le)
    (A.trans P)
  have Bound : s*sqQ3 (col₂ T V)≤2*M := by
    rw [E]
    nlinarith only [J,B,P,I]
  exact ⟨P,H.2.1,H.2.2.1,Bound,H.2.2.2.2⟩

theorem size₃_bounded (T : Tet) (U : Basis3) (D : T.det≠0) (Q : U.Unimodular)
    (M : ℚ) (H : LLLStateBound T U M) :
    LLLStateBound T (size₃₁ T (size₃₂ T U)) M := by
  let V := size₃₂ T U
  let W := size₃₁ T V
  let m := metricOf T W
  let s : ℚ := (tetDen T:ℚ)^2
  have Qv : V.Unimodular := preserved_det _ _ (size₃₂_det T U) Q
  have Qw : W.Unimodular := preserved_det _ _ (size₃₁_det T V) Qv
  obtain ⟨A,B,C⟩ := scaled_gram_bounds T W D Qw
  have P : (potentialNat T W:ℚ)≤M := by
    change (potentialNat T (size₃₁ T (size₃₂ T U)):ℚ)≤M
    rw [size₃₁_potential,size₃₂_potential]
    exact H.1
  have I : 0<M := (show (0:ℚ)<potentialNat T W by exact_mod_cast potentialNat_pos T W D Qw).trans_le P
  have E : sqQ3 (col₃ T W)=m.m₁₃^2*m.g₁+m.m₂₃^2*m.g₂+m.g₃ :=
    sqGram_c _ _ _ (cols_volume_ne T W D Qw)
  obtain ⟨M₁,M₂,_,_,_⟩ := size₃₁_metric T V D Qv
  have N : |m.m₂₃|≤1/2 := by
    change |(metricOf T W).m₂₃|≤_
    rw [M₂]
    exact (size₃₂_metric T U D Q).1
  have ⟨G₁,G₂,_⟩ := gramRegular _ _ _ (cols_volume_ne T W D Qw)
  have J := half_sq_scaled_le m.m₁₃ (s*m.g₁) M M₁
    (mul_nonneg (sq_nonneg _) G₁.le) (A.trans P)
  have K := half_sq_scaled_le m.m₂₃ (s*m.g₂) M N
    (mul_nonneg (sq_nonneg _) G₂.le) (B.trans P)
  have Bound : s*sqQ3 (col₃ T W)≤2*M := by
    rw [E]
    nlinarith only [J,K,C,H.2.1,I]
  exact ⟨P,H.2.1,H.2.2.1,H.2.2.2.1,Bound⟩

theorem swap₁₂_bounded (T : Tet) (U : Basis3) (M : ℚ) (H : LLLStateBound T U M)
    (D : 4*potentialNat T (swap₁₂ U)<3*potentialNat T U) :
    LLLStateBound T (swap₁₂ U) M := by
  have E : potentialNat T (swap₁₂ U)≤potentialNat T U := by omega
  have F : (potentialNat T (swap₁₂ U):ℚ)≤potentialNat T U := by exact_mod_cast E
  exact ⟨F.trans H.1,H.2.1,H.2.2.2.1,H.2.2.1,H.2.2.2.2⟩

theorem swap₂₃_bounded (T : Tet) (U : Basis3) (M : ℚ) (H : LLLStateBound T U M)
    (D : 4*potentialNat T (swap₂₃ U)<3*potentialNat T U) :
    LLLStateBound T (swap₂₃ U) M := by
  have E : potentialNat T (swap₂₃ U)≤potentialNat T U := by omega
  have F : (potentialNat T (swap₂₃ U):ℚ)≤potentialNat T U := by exact_mod_cast E
  exact ⟨F.trans H.1,H.2.1,H.2.2.1,H.2.2.2.2,H.2.2.2.1⟩

def ChildBound (T : Tet) (M : ℚ) : Basis3 ⊕ (Bool × Basis3) → Prop
  | .inl V => LLLStateBound T V M
  | .inr (_,V) => LLLStateBound T V M

theorem step_column_bounds (T : Tet) (second : Bool) (U : Basis3) (D : T.det≠0) (Q : U.Unimodular)
    (M : ℚ) (H : LLLStateBound T U M) : ChildBound T M (lllStep T second U) := by
  cases second
  · let V := size₂ T U
    let m := metricOf T V
    have Qv : V.Unimodular := preserved_det _ _ (size₂_det T U) Q
    have P := size₂_bounded T U D Q M H
    by_cases E : m.g₂ < (3/4-m.m₁₂^2)*m.g₁
    · have R : lllStep T false U=.inr (false,swap₁₂ V) := by
        change ((if m.g₂ < (3/4-m.m₁₂^2)*m.g₁ then .inr (false,swap₁₂ V) else .inr (true,V)) : Basis3 ⊕ (Bool × Basis3))=_
        rw [if_pos E]
      rw [R]
      exact swap₁₂_bounded T V M P (swap₁₂_potential_drop T V D Qv E)
    · have R : lllStep T false U=.inr (true,V) := by
        change ((if m.g₂ < (3/4-m.m₁₂^2)*m.g₁ then .inr (false,swap₁₂ V) else .inr (true,V)) : Basis3 ⊕ (Bool × Basis3))=_
        rw [if_neg E]
      rw [R]
      exact P
  · let W := size₃₁ T (size₃₂ T U)
    let m := metricOf T W
    have Qv := preserved_det _ _ (size₃₂_det T U) Q
    have Qw : W.Unimodular := preserved_det _ _ (size₃₁_det T (size₃₂ T U)) Qv
    have P := size₃_bounded T U D Q M H
    by_cases E : m.g₃ < (3/4-m.m₂₃^2)*m.g₂
    · have R : lllStep T true U=.inr (false,swap₂₃ W) := by
        change ((if m.g₃ < (3/4-m.m₂₃^2)*m.g₂ then .inr (false,swap₂₃ W) else .inl W) : Basis3 ⊕ (Bool × Basis3))=_
        rw [if_pos E]
      rw [R]
      exact swap₂₃_bounded T W M P (swap₂₃_potential_drop T W D Qw E)
    · have R : lllStep T true U=.inl W := by
        change ((if m.g₃ < (3/4-m.m₂₃^2)*m.g₂ then .inr (false,swap₂₃ W) else .inl W) : Basis3 ⊕ (Bool × Basis3))=_
        rw [if_neg E]
      rw [R]
      exact P

theorem proposer_output_bounded (T : Tet) (fuel : ℕ) (s : Bool) (U : Basis3)
    (D : T.det≠0) (Q : PhaseGood T s U) (M : ℚ) (H : LLLStateBound T U M)
    (V : Basis3) (E : lllPropose T fuel s U=some V) : LLLStateBound T V M := by
  induction fuel generalizing s U with
  | zero => contradiction
  | succ n ih =>
    rw [lllPropose_next] at E
    have B := step_column_bounds T s U D Q.1 M H
    have C := lll_step_valid T s U D Q
    cases S : lllStep T s U with
    | inl W =>
      rw [S] at E B
      have J := Option.some.inj E
      exact J ▸ B
    | inr X =>
      obtain ⟨t,W⟩ := X
      rw [S] at E B C
      exact ih t W C.1 B E

#print axioms step_column_bounds
#print axioms proposer_output_bounded
end BurningVerified.Symbolic.Refute.Spatial
