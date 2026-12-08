import LLLIntegralPotential
set_option maxHeartbeats 3600000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan

def metricOf (T : Tet) (U : Basis3) : Metric3 := (measuredGram T U).metric

def size₂ (T : Tet) (U : Basis3) : Basis3 :=
  {U with v := subZ3 U.v (roundRat (metricOf T U).m₁₂) U.u}

def size₃₂ (T : Tet) (U : Basis3) : Basis3 :=
  {U with w := subZ3 U.w (roundRat (metricOf T U).m₂₃) U.v}

def size₃₁ (T : Tet) (U : Basis3) : Basis3 :=
  {U with w := subZ3 U.w (roundRat (metricOf T U).m₁₃) U.u}

def swap₁₂ (U : Basis3) : Basis3 := ⟨U.v,U.u,U.w⟩
def swap₂₃ (U : Basis3) : Basis3 := ⟨U.u,U.w,U.v⟩

theorem size₂_det (T : Tet) (U : Basis3) : (size₂ T U).det=U.det := det_shear₂ _ _
theorem size₃₂_det (T : Tet) (U : Basis3) : (size₃₂ T U).det=U.det := det_shear₃₂ _ _
theorem size₃₁_det (T : Tet) (U : Basis3) : (size₃₁ T U).det=U.det := det_shear₃₁ _ _

theorem preserved_det (U V : Basis3) (D : V.det=U.det) (H : U.Unimodular) : V.Unimodular := by
  unfold Basis3.Unimodular at *
  rwa [D]

theorem negated_det (U V : Basis3) (D : V.det= -U.det) (H : U.Unimodular) : V.Unimodular := by
  unfold Basis3.Unimodular at *
  rw [D]
  rcases H with H|H <;> simp [H]

theorem size₂_col₂ (T : Tet) (U : Basis3) :
    col₂ T (size₂ T U)=subtractMultiple (col₂ T U) (roundRat (metricOf T U).m₁₂:ℚ) (col₁ T U) := by
  unfold col₂ col₁ size₂
  dsimp only
  rw [subZ3_rat,transposeT_sub]

theorem size₃₂_col₃ (T : Tet) (U : Basis3) :
    col₃ T (size₃₂ T U)=subtractMultiple (col₃ T U) (roundRat (metricOf T U).m₂₃:ℚ) (col₂ T U) := by
  unfold col₃ col₂ size₃₂
  dsimp only
  rw [subZ3_rat,transposeT_sub]

theorem size₃₁_col₃ (T : Tet) (U : Basis3) :
    col₃ T (size₃₁ T U)=subtractMultiple (col₃ T U) (roundRat (metricOf T U).m₁₃:ℚ) (col₁ T U) := by
  unfold col₃ col₁ size₃₁
  dsimp only
  rw [subZ3_rat,transposeT_sub]

theorem size₂_mu (T : Tet) (U : Basis3) (D : T.det≠0) (H : U.Unimodular) :
    |(metricOf T (size₂ T U)).m₁₂|≤1/2 := by
  let r := roundRat (metricOf T U).m₁₂
  have N := cols_volume_ne T U D H
  have S := (reduce₂_spec _ _ _ N (r:ℚ)).1
  change |(exactGram3 (col₁ T U) (col₂ T (size₂ T U)) (col₃ T U)).mu₁₂|≤1/2
  rw [size₂_col₂]
  change |(exactGram3 (col₁ T U) (subtractMultiple (col₂ T U) (r:ℚ) (col₁ T U)) (col₃ T U)).mu₁₂|≤1/2
  rw [S]
  exact nearest_bound _

def Stable₁₂ (m : Metric3) : Prop :=
  |m.m₁₂|≤1/2 ∧ (3/4-m.m₁₂^2)*m.g₁≤m.g₂

theorem size₃₂_metric (T : Tet) (U : Basis3) (D : T.det≠0) (H : U.Unimodular) :
    let a := metricOf T U
    let b := metricOf T (size₃₂ T U)
    |b.m₂₃|≤1/2 ∧ b.m₁₂=a.m₁₂ ∧ b.g₁=a.g₁ ∧ b.g₂=a.g₂ := by
  let x := col₁ T U
  let y := col₂ T U
  let z := col₃ T U
  let r := roundRat (metricOf T U).m₂₃
  let a := metricOf T U
  have N := cols_volume_ne T U D H
  have S := reduce₃₂_spec _ _ _ N (r:ℚ)
  change |(exactGram3 x y (col₃ T (size₃₂ T U))).mu₂₃|≤1/2 ∧ _
  rw [size₃₂_col₃]
  change |(exactGram3 x y (subtractMultiple z (r:ℚ) y)).mu₂₃|≤1/2 ∧ _
  rw [S.1]
  exact ⟨nearest_bound _,rfl,rfl,rfl⟩

theorem size₃₁_metric (T : Tet) (U : Basis3) (D : T.det≠0) (H : U.Unimodular) :
    let a := metricOf T U
    let b := metricOf T (size₃₁ T U)
    |b.m₁₃|≤1/2 ∧ b.m₂₃=a.m₂₃ ∧ b.m₁₂=a.m₁₂ ∧ b.g₁=a.g₁ ∧ b.g₂=a.g₂ := by
  let x := col₁ T U
  let y := col₂ T U
  let z := col₃ T U
  let r := roundRat (metricOf T U).m₁₃
  let a := metricOf T U
  have N := cols_volume_ne T U D H
  have S := reduce₃₁_spec _ _ _ N (r:ℚ)
  change |(exactGram3 x y (col₃ T (size₃₁ T U))).mu₁₃|≤1/2 ∧
    (exactGram3 x y (col₃ T (size₃₁ T U))).mu₂₃=a.m₂₃ ∧ _
  rw [size₃₁_col₃]
  change |(exactGram3 x y (subtractMultiple z (r:ℚ) x)).mu₁₃|≤1/2 ∧
    (exactGram3 x y (subtractMultiple z (r:ℚ) x)).mu₂₃=a.m₂₃ ∧ _
  rw [S.1,S.2.1]
  exact ⟨nearest_bound _,rfl,rfl,rfl,rfl⟩

theorem size₂_potential (T : Tet) (U : Basis3) :
    potentialNat T (size₂ T U)=potentialNat T U := by
  apply integerPotential_same
  rw [size₂_col₂]
  exact potential_shear _ _ _

theorem size₃₂_potential (T : Tet) (U : Basis3) :
    potentialNat T (size₃₂ T U)=potentialNat T U := by
  exact integerPotential_same _ _ _ rfl

theorem size₃₁_potential (T : Tet) (U : Basis3) :
    potentialNat T (size₃₁ T U)=potentialNat T U := by
  exact integerPotential_same _ _ _ rfl

theorem swap₁₂_potential_drop (T : Tet) (U : Basis3) (D : T.det≠0) (H : U.Unimodular)
    (N : let m := metricOf T U; m.g₂ < (3/4-m.m₁₂^2)*m.g₁) :
    4*potentialNat T (swap₁₂ U)<3*potentialNat T U :=
  integerPotential_decreases _ _ _ (swap₁₂_decreases _ _ _ (cols_volume_ne T U D H) N)

theorem swap₂₃_potential_drop (T : Tet) (U : Basis3) (D : T.det≠0) (H : U.Unimodular)
    (N : let m := metricOf T U; m.g₃ < (3/4-m.m₂₃^2)*m.g₂) :
    4*potentialNat T (swap₂₃ U)<3*potentialNat T U :=
  integerPotential_decreases _ _ _ (swap₂₃_decreases _ _ _ (cols_volume_ne T U D H) N)

theorem full_stable_reduced (T : Tet) (U : Basis3) (D : T.det≠0) (H : U.Unimodular)
    (I : Stable₁₂ (metricOf T U)) (M : |(metricOf T U).m₁₃|≤1/2)
    (J : |(metricOf T U).m₂₃|≤1/2)
    (K : let g := metricOf T U; (3/4-g.m₂₃^2)*g.g₂≤g.g₃) :
    (metricOf T U).Reduced := by
  let g := metricOf T U
  have ⟨A,B,_⟩ := gramRegular _ _ _ (cols_volume_ne T U D H)
  change 0<g.g₁ at A
  change 0<g.g₂ at B
  have Y := mul_le_mul_of_nonneg_right (halfSquare _ I.1) A.le
  have Z := mul_le_mul_of_nonneg_right (halfSquare _ J) B.le
  have A2 : g.g₁/2≤g.g₂ := by
    have I2 : (3/4-g.m₁₂^2)*g.g₁≤g.g₂ := I.2
    linarith only [Y,I2]
  have B2 : g.g₂/2≤g.g₃ := by
    change (3/4-g.m₂₃^2)*g.g₂≤g.g₃ at K
    linarith only [Z,K]
  exact ⟨A,A2,by linarith only [A2,B2],I.1,M,J⟩

#print axioms swap₂₃_potential_drop
#print axioms full_stable_reduced
end BurningVerified.Symbolic.Refute.Spatial
