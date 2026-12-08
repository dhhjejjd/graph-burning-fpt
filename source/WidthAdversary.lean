import SpatialFind
set_option maxHeartbeats 1600000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

def narrowForm (p : Q3) : ℚ := 2*p.1+3*p.2.1+5*p.2.2
def longForm (p : Q3) : ℚ := p.1+p.2.1
def prismPoint (s t z : ℚ) : Q3 := (3*t-s+5*z,s-2*t-5*z,z)
theorem prism_coords (s t z : ℚ) :
    narrowForm (prismPoint s t z)=s ∧ longForm (prismPoint s t z)=t := by
  unfold narrowForm longForm prismPoint
  constructor <;> ring

def Prism (B : ℚ) (p : Q3) : Prop :=
  0≤longForm p ∧ longForm p≤4*B*narrowForm p-B ∧
    longForm p≤3*B-4*B*narrowForm p ∧ 0≤p.2.2 ∧ p.2.2≤B

theorem prismPoint_intro (B s t z : ℚ)
    (A : 0≤t) (D : t≤4*B*s-B) (E : t≤3*B-4*B*s) (F : 0≤z) (G : z≤B) :
    Prism B (prismPoint s t z) := by
  obtain ⟨H,I⟩ := prism_coords s t z
  unfold Prism
  rw [H,I]
  exact ⟨A,D,E,F,G⟩

theorem prism_bounds (B : ℚ) (K : 0<B) (p : Q3) (P : Prism B p) :
    (1/4:ℚ)≤narrowForm p ∧ narrowForm p≤(3/4:ℚ) ∧ longForm p≤B := by
  obtain ⟨T,A,C,_,_⟩ := P
  have KB : 0<(4:ℚ)*B := by positivity
  have L : (4*B)*(1/4:ℚ)≤(4*B)*narrowForm p := by linarith only [T,A]
  have U : (4*B)*narrowForm p≤(4*B)*(3/4:ℚ) := by linarith only [T,C]
  exact ⟨(mul_le_mul_iff_right₀ KB).mp L,(mul_le_mul_iff_right₀ KB).mp U,by linarith only [A,C]⟩

theorem prism_no_int (B : ℚ) (K : 0<B) (a : Fin 3→ℤ) : ¬Prism B (castQ a) := by
  intro P
  obtain ⟨L,U,_⟩ := prism_bounds B K _ P
  let n : ℤ := 2*a 0+3*a 1+5*a 2
  have H : (n:ℚ)=narrowForm (castQ a) := by simp [n,narrowForm,castQ]
  rw [← H] at L U
  have I : (0:ℤ)<n := by exact_mod_cast (show (0:ℚ)<(n:ℚ) by linarith only [L])
  have J : n<(1:ℤ) := by exact_mod_cast (show (n:ℚ)<(1:ℚ) by linarith only [U])
  omega

def PrismNarrow (B : ℚ) (a : Fin 3→ℤ) : Prop :=
  ∀ p q, Prism B p → Prism B q → |dotQ (castQ a) p-dotQ (castQ a) q|<4

theorem prism_objective (a : Fin 3→ℤ) (s t z : ℚ) :
    dotQ (castQ a) (prismPoint s t z) =
      ((a 1:ℚ)-a 0)*s + (3*(a 0:ℚ)-2*(a 1:ℚ))*t + (5*(a 0:ℚ)-5*(a 1:ℚ)+a 2)*z := by
  unfold dotQ castQ prismPoint
  ring

theorem int_slope_zero (B : ℚ) (K : 4≤B) (n : ℤ) (H : |(n:ℚ)*B|<4) : n=0 := by
  by_contra N
  have P : (1:ℤ)≤|n| := by have := abs_pos.mpr N; omega
  have R : (1:ℚ)≤|(n:ℚ)| := by exact_mod_cast P
  have U := mul_le_mul_of_nonneg_right R (show 0≤B by linarith only [K])
  rw [abs_mul,abs_of_nonneg (show 0≤B by linarith only [K])] at H
  linarith only [U,H,K]

/-- The only sub-four width directions, without any bound on their input
    coefficients, are multiples of (2,3,5). In particular all three axis
    directions and all five facet directions fail. -/
theorem prism_short_only (B : ℚ) (K : 4≤B) (a : Fin 3→ℤ) (N : PrismNarrow B a) :
    a 0=2*(a 1-a 0) ∧ a 1=3*(a 1-a 0) ∧ a 2=5*(a 1-a 0) := by
  have P0 : Prism B (prismPoint (1/2) 0 0) :=
    prismPoint_intro _ _ _ _ (by norm_num) (by linarith only [K]) (by linarith only [K])
      (by norm_num) (by linarith only [K])
  have P1 : Prism B (prismPoint (1/2) B 0) :=
    prismPoint_intro _ _ _ _ (by linarith only [K]) (by linarith only [K]) (by linarith only [K])
      (by norm_num) (by linarith only [K])
  have P2 : Prism B (prismPoint (1/2) 0 B) :=
    prismPoint_intro _ _ _ _ (by norm_num) (by linarith only [K]) (by linarith only [K])
      (by linarith only [K]) le_rfl
  have A := N _ _ P1 P0
  have C := N _ _ P2 P0
  simp only [prism_objective,mul_zero,add_zero,add_sub_cancel_left] at A C
  have T : 3*a 0-2*a 1=0 :=
    int_slope_zero B K _ (by push_cast; exact A)
  have Z : 5*a 0-5*a 1+a 2=0 :=
    int_slope_zero B K _ (by push_cast; exact C)
  omega

theorem prism_short_exists (B : ℚ) (K : 4≤B) : PrismNarrow B (![2,3,5] : Fin 3→ℤ) := by
  intro p q P Q
  obtain ⟨Lp,Up,_⟩ := prism_bounds B (by linarith only [K]) _ P
  obtain ⟨Lq,Uq,_⟩ := prism_bounds B (by linarith only [K]) _ Q
  change |narrowForm p-narrowForm q|<4
  exact abs_lt.mpr ⟨by linarith only [Lp,Uq],by linarith only [Up,Lq]⟩

#print axioms prism_no_int
#print axioms prism_short_only
end BurningVerified.Symbolic.Refute.Spatial
