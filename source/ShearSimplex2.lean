import PlanarAdjustedSolver
set_option maxHeartbeats 3000000
namespace BurningVerified.Symbolic.Refute.Planar

/-- Rational surrogate of an equilateral chart: fixed map (x,y) ↦ (x+y/2,7y/8). -/
def shearChart (v : Q2) : Q2 := (v.1+v.2/2,7*v.2/8)
def unshearChart (v : Q2) : Q2 := (v.1-4*v.2/7,8*v.2/7)

theorem shear_roundtrip (p : Q2) : unshearChart (shearChart p)=p := by
  apply Prod.ext <;> simp [shearChart,unshearChart] <;> ring

theorem shear_centroid_ball (e : Q2) (E : sqQ e≤1/12) :
    let w := unshearChart e
    0≤1/3+w.1 ∧ 0≤1/3+w.2 ∧ (1/3+w.1)+(1/3+w.2)≤1 := by
  obtain ⟨x,y⟩ := e
  simp only [sqQ] at E
  dsimp [unshearChart]
  have A : (x-4*y/7)^2≤(65/49:ℚ)*(x^2+y^2) := by
    nlinarith only [sq_nonneg (4*x+7*y)]
  have B : (8*y/7)^2≤(64/49:ℚ)*(x^2+y^2) := by
    nlinarith only [sq_nonneg x]
  have C : (x+4*y/7)^2≤(65/49:ℚ)*(x^2+y^2) := by
    nlinarith only [sq_nonneg (4*x-7*y)]
  have minor (s : ℚ) (H : s^2≤(65/49:ℚ)*(x^2+y^2)) : |s|≤1/3 := by
    by_contra! N
    have T := ReducedScan.sq_lt_of_nonneg (1/3) |s| (by norm_num) N
    rw [sq_abs] at T
    linarith only [T,H,E]
  have B' : (8*y/7)^2≤(65/49:ℚ)*(x^2+y^2) := by
    linarith only [B,sq_nonneg x,sq_nonneg y]
  obtain ⟨A',_⟩ := abs_le.mp (minor _ A)
  obtain ⟨B',_⟩ := abs_le.mp (minor _ B')
  obtain ⟨_,C'⟩ := abs_le.mp (minor _ C)
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Images of the three vertices of [-1,1]^2 ∩ {x+y≥0}. -/
def skewCorner₁ : Q2 := shearChart (-1,1)
def skewCorner₂ : Q2 := shearChart (1,-1)
def skewCorner₃ : Q2 := shearChart (1,1)

theorem skew_convex_val (a p : Q2) (X : p.1≤1) (Y : p.2≤1) (S : 0≤p.1+p.2) :
    ∃ α β γ : ℚ, 0≤α ∧ 0≤β ∧ 0≤γ ∧ α+β+γ=1 ∧
      dotQ a (shearChart p)=α*dotQ a skewCorner₁+β*dotQ a skewCorner₂+γ*dotQ a skewCorner₃ := by
  refine ⟨(1-p.1)/2,(1-p.2)/2,(p.1+p.2)/2,by linarith,by linarith,by linarith,by ring,?_⟩
  simp only [dotQ,skewCorner₁,skewCorner₂,skewCorner₃,shearChart]
  ring

theorem skew_abs_dot (a : Q2) (p q : Q2)
    (HP : p=skewCorner₁ ∨ p=skewCorner₂ ∨ p=skewCorner₃)
    (HQ : q=skewCorner₁ ∨ q=skewCorner₂ ∨ q=skewCorner₃) :
    (dotQ a p-dotQ a q)^2 ≤ (65/16:ℚ)*sqQ a := by
  have h (u v : ℚ) (E : u^2+v^2≤(65/16:ℚ)) :
      (a.1*u+a.2*v)^2≤(65/16:ℚ)*sqQ a := by
    have C : (a.1*u+a.2*v)^2≤(u^2+v^2)*sqQ a := by
      unfold sqQ
      nlinarith only [sq_nonneg (a.1*v-a.2*u)]
    exact C.trans (mul_le_mul_of_nonneg_right E (by unfold sqQ; positivity))
  have val (p q : Q2) (E : (p.1-q.1)^2+(p.2-q.2)^2≤(65/16:ℚ)) :=
    (show (dotQ a p-dotQ a q)^2≤(65/16:ℚ)*sqQ a by
      rw [show dotQ a p-dotQ a q=a.1*(p.1-q.1)+a.2*(p.2-q.2) by unfold dotQ; ring]
      exact h _ _ E)
  apply val
  rcases HP with rfl|rfl|rfl <;> rcases HQ with rfl|rfl|rfl <;>
    norm_num [skewCorner₁,skewCorner₂,skewCorner₃,shearChart]

#print axioms shear_centroid_ball
#print axioms skew_abs_dot
end BurningVerified.Symbolic.Refute.Planar
