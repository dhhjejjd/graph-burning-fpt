import ReducedCachedScan
set_option maxHeartbeats 1700000
namespace BurningVerified.Symbolic.Refute.ReducedScan

def Metric2.GaussReduced (m : Metric2) : Prop :=
  0<m.g₁ ∧ 3*m.g₁/4≤m.g₂ ∧ |m.m₁₂|≤1/2

theorem Metric2.gauss_scan (m : Metric2) (M : m.GaussReduced) (a b : ℤ)
    (D : m.energy a b<16*m.g₁) : |a|≤5 ∧ |b|≤4 := by
  obtain ⟨G,H,A⟩ := M
  let p := (a:ℚ)+m.m₁₂*b
  have T : p^2*m.g₁+(b:ℚ)^2*m.g₂<16*m.g₁ := D
  have P := mul_nonneg (sq_nonneg p) G.le
  have Q := mul_nonneg (sq_nonneg (b:ℚ)) (show 0≤m.g₂ by linarith only [G,H])
  have U : p^2<16 := (mul_lt_mul_iff_right₀ G).mp (by linarith only [T,Q])
  have V : (b:ℚ)^2<25 := by
    have E : (b:ℚ)^2*m.g₂<16*m.g₁ := by linarith only [T,P]
    have F : m.g₁/(4/3:ℚ)≤m.g₂ := by
      rw [show m.g₁/(4/3:ℚ)=3*m.g₁/4 by ring]
      exact H
    linarith only [normalized_error b m.g₁ m.g₂ (4/3) 16 G (by norm_num) F E]
  have I := abs_lt_sq (b:ℚ) 5 (by norm_num) (by norm_num; exact V)
  have J : |b| < (5:ℤ) := by exact_mod_cast I
  have J' : |b|≤(4:ℤ) := by omega
  have K : |(b:ℚ)|≤4 := by exact_mod_cast J'
  have L : |m.m₁₂*(b:ℚ)|≤2 := by linarith only [mixed_le m.m₁₂ b (1/2) 4 A K (by norm_num)]
  have R := abs_lt_sq p 4 (by norm_num) (by norm_num; exact U)
  have S : |(a:ℚ)|<6 := by
    change |(a:ℚ)+m.m₁₂*(b:ℚ)|<4 at R
    linarith only [sub_case _ _ _ _ L R]
  have Z : |a| < (6:ℤ) := by exact_mod_cast S
  exact ⟨by omega,J'⟩

def gridGauss : List Pair :=
  (coordinates 5).flatMap (fun a=>(coordinates 4).map (fun b=>(a,b)))

theorem gridGauss_size : gridGauss.length=99 := by
  unfold gridGauss
  rw [flat_size _ _ 9]
  · simp [coordinates]
  · intro a _
    simp [coordinates]

def pickGauss (w : Pair→ℚ) : Pair :=
  let e : Pair := (1,0)
  ((gridGauss.filter (fun a=>decide (a≠(0,0)))).foldl (stepCached w) (e,w e)).1

theorem pickGauss_exact (m : Metric2) (M : m.GaussReduced) (w : Pair→ℚ)
    (Nonneg : ∀ z,0≤w z) (Inner : ∀ z,m.energy z.1 z.2≤2*(w z)^2)
    (Outer : (w (1,0))^2≤8*m.g₁) :
    pickGauss w≠(0,0) ∧ ∀ z,z≠(0,0) → w (pickGauss w)≤w z := by
  unfold pickGauss
  dsimp only
  rw [cachedCorrect]
  let xs := gridGauss.filter (fun a=>decide (a≠(0,0)))
  change minIn w xs (1,0)≠(0,0) ∧ ∀ z,z≠(0,0) → w (minIn w xs (1,0))≤w z
  refine ⟨minIn_preserves w xs _ (fun a=>a≠(0,0)) (by decide)
    (fun a A=>of_decide_eq_true (List.mem_filter.mp A).2),?_⟩
  intro z Z
  have H := minIn_min w xs (1,0)
  by_cases D : w z<w (1,0)
  · have E : m.energy z.1 z.2<16*m.g₁ := by
      linarith only [Inner z,Outer,sq_lt_of_nonneg (w z) (w (1,0)) (Nonneg z) D]
    obtain ⟨A,B⟩ := m.gauss_scan M z.1 z.2 E
    have C : z∈gridGauss := List.mem_flatMap.mpr ⟨z.1,coordinate_mem 5 z.1 A,
      List.mem_map.mpr ⟨z.2,coordinate_mem 4 z.2 B,rfl⟩⟩
    exact H.2 z (List.mem_filter.mpr ⟨C,decide_eq_true Z⟩)
  · exact H.1.trans (le_of_not_gt D)

#print axioms pickGauss_exact
end BurningVerified.Symbolic.Refute.ReducedScan
