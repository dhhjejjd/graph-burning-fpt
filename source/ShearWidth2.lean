import ShearModel2
set_option maxHeartbeats 3800000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport ReducedScan _root_.BurningVerified.Symbolic.Refute.Lattice

theorem skew_range (a p : Q2) (X : p.1≤1) (Y : p.2≤1) (S : 0≤p.1+p.2) :
    let c₁ := dotQ a skewCorner₁
    let c₂ := dotQ a skewCorner₂
    let c₃ := dotQ a skewCorner₃
    min c₁ (min c₂ c₃)≤dotQ a (shearChart p) ∧
      dotQ a (shearChart p)≤max c₁ (max c₂ c₃) := by
  let c₁ := dotQ a skewCorner₁
  let c₂ := dotQ a skewCorner₂
  let c₃ := dotQ a skewCorner₃
  let l := min c₁ (min c₂ c₃)
  let u := max c₁ (max c₂ c₃)
  obtain ⟨α,β,γ,A,B,C,H,G⟩ := skew_convex_val a p X Y S
  change l≤dotQ a (shearChart p) ∧ dotQ a (shearChart p)≤u
  change dotQ a (shearChart p)=α*c₁+β*c₂+γ*c₃ at G
  have L₁ : l≤c₁ := min_le_left _ _
  have L₂ : l≤c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have L₃ : l≤c₃ := (min_le_right _ _).trans (min_le_right _ _)
  have U₁ : c₁≤u := le_max_left _ _
  have U₂ : c₂≤u := (le_max_left _ _).trans (le_max_right _ _)
  have U₃ : c₃≤u := (le_max_right _ _).trans (le_max_right _ _)
  have A₀ := mul_le_mul_of_nonneg_left L₁ A
  have B₀ := mul_le_mul_of_nonneg_left L₂ B
  have C₀ := mul_le_mul_of_nonneg_left L₃ C
  have A₁ := mul_le_mul_of_nonneg_left U₁ A
  have B₁ := mul_le_mul_of_nonneg_left U₂ B
  have C₁ := mul_le_mul_of_nonneg_left U₃ C
  have LO := congrArg (fun x : ℚ=>x*l) H
  have HI := congrArg (fun x : ℚ=>x*u) H
  exact ⟨by nlinarith only [G,LO,A₀,B₀,C₀],by nlinarith only [G,HI,A₁,B₁,C₁]⟩

theorem skew_range_sq (a : Q2) :
    let c₁ := dotQ a skewCorner₁
    let c₂ := dotQ a skewCorner₂
    let c₃ := dotQ a skewCorner₃
    (max c₁ (max c₂ c₃)-min c₁ (min c₂ c₃))^2≤(65/16:ℚ)*sqQ a := by
  let c₁ := dotQ a skewCorner₁
  let c₂ := dotQ a skewCorner₂
  let c₃ := dotQ a skewCorner₃
  have U (s t : ℚ) : max s t=s ∨ max s t=t := by
    rcases le_total s t with H|H
    · exact .inr (max_eq_right H)
    · exact .inl (max_eq_left H)
  have L (s t : ℚ) : min s t=s ∨ min s t=t := by
    rcases le_total s t with H|H
    · exact .inl (min_eq_left H)
    · exact .inr (min_eq_right H)
  change (max c₁ (max c₂ c₃)-min c₁ (min c₂ c₃))^2≤_
  rcases U c₁ (max c₂ c₃) with h|h <;> rw [h] <;>
    rcases L c₁ (min c₂ c₃) with j|j <;> rw [j]
  · exact skew_abs_dot a _ _ (Or.inl rfl) (Or.inl rfl)
  · rcases L c₂ c₃ with j|j <;> rw [j]
    · exact skew_abs_dot a _ _ (Or.inl rfl) (Or.inr (Or.inl rfl))
    · exact skew_abs_dot a _ _ (Or.inl rfl) (Or.inr (Or.inr rfl))
  · rcases U c₂ c₃ with h|h <;> rw [h]
    · exact skew_abs_dot a _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl)
    · exact skew_abs_dot a _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl)
  · rcases U c₂ c₃ with h|h <;> rw [h] <;> rcases L c₂ c₃ with j|j <;> rw [j]
    · exact skew_abs_dot a _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    · exact skew_abs_dot a _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    · exact skew_abs_dot a _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    · exact skew_abs_dot a _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))

theorem skew_outer_bound (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) (H : 0<(bestTriangle base).resolving) (a : Z2) :
    (planarWidth (verticesOf base) a)^2≤(65/16:ℚ)*sqQ (transposeQ (shearedTri (bestTriangle base)) a) := by
  let ps := verticesOf base
  let T := bestTriangle base
  let U := shearedTri T
  let t := transposeQ U a
  let c₁ := dotQ t skewCorner₁
  let c₂ := dotQ t skewCorner₂
  let c₃ := dotQ t skewCorner₃
  let l := min c₁ (min c₂ c₃)
  let u := max c₁ (max c₂ c₃)
  have D : triDet T≠0 := tri_det_nz ps H
  have D₁ : triDet U≠0 := by dsimp [U]; rw [sheared_tri_det]; exact mul_ne_zero (by norm_num) D
  have NZ : ps≠[] := fun E=>by
    have X := (maxTriangle_valid ps H).1
    simp [E] at X
  obtain ⟨p,P,q,Q,S⟩ := width_attained ps NZ a
  have aux (x : Q2) (X : x∈ps) : l≤linZQ a x-linZQ a U.first ∧ linZQ a x-linZQ a U.first≤u := by
    have A := triangle_enclosure _ (bounded_points base W B) x (vertex_admissible _ _ X) H
    have J := skew_range t (coordinates T x) (abs_le.mp A.1).2 (abs_le.mp A.2).2 (vertex_nonnegative_sum ps x X H)
    rw [metric_width_form U a x D₁,add_sub_cancel_left]
    change l≤dotQ t (coordinates (shearedTri T) x) ∧ dotQ t (coordinates (shearedTri T) x)≤u
    rw [shear_coordinates _ _ D]
    exact J
  have C : planarWidth ps a≤u-l := by
    linarith only [S,(aux p P).1,(aux q Q).2]
  apply (pow_le_pow_left₀ (width_nonneg ps a) C 2).trans
  exact skew_range_sq t

#print axioms skew_outer_bound
end BurningVerified.Symbolic.Refute.Planar
