import LLLRegular3
import TetraPlacement
set_option maxHeartbeats 4100000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan

theorem subtract_compose (p a : Q3) (x y : ℚ) :
    subtractMultiple (subtractMultiple p x a) y a = subtractMultiple p (x+y) a := by
  apply extQ <;> unfold subtractMultiple <;> ring

theorem quotient_shift (x y k : ℚ) (Y : y≠0) : (x-k*y)/y=x/y-k := by
  rw [sub_div]
  have J : k*y/y=k := by rw [mul_div_assoc,div_self Y,mul_one]
  rw [J]

theorem reduce₂_spec (a b c : Q3) (D : volume a b c≠0) (k : ℚ) :
    let s := exactGram3 a b c
    let t := exactGram3 a (subtractMultiple b k a) c
    t.mu₁₂=s.mu₁₂-k ∧ t.metric.g₁=s.metric.g₁ ∧ t.metric.g₂=s.metric.g₂ := by
  let s := exactGram3 a b c
  let t := exactGram3 a (subtractMultiple b k a) c
  have G := (gramRegular a b c D).1
  change 0<sqQ3 a at G
  rw [square_dot] at G
  have L : t.mu₁₂=s.mu₁₂-k := by
    change dotQ a (subtractMultiple b k a)/dotQ a a = dotQ a b/dotQ a a-k
    rw [dot_subtract,quotient_shift _ _ _ G.ne']
  have Q : t.q=s.q := by
    change subtractMultiple (subtractMultiple b k a) t.mu₁₂ a=subtractMultiple b s.mu₁₂ a
    rw [L,subtract_compose,show k+(s.mu₁₂-k)=s.mu₁₂ by ring]
  exact ⟨L,rfl,congrArg sqQ3 Q⟩

theorem reduce₃₂_spec (a b c : Q3) (D : volume a b c≠0) (k : ℚ) :
    let s := exactGram3 a b c
    let t := exactGram3 a b (subtractMultiple c k b)
    t.mu₂₃=s.mu₂₃-k ∧ t.mu₁₂=s.mu₁₂ ∧ t.metric.g₁=s.metric.g₁ ∧ t.metric.g₂=s.metric.g₂ := by
  let s := exactGram3 a b c
  let t := exactGram3 a b (subtractMultiple c k b)
  have G := (gramRegular a b c D).2.1
  change 0<sqQ3 s.q at G
  rw [square_dot] at G
  have A : dotQ a s.q=0 := (gram_orth_regular a b c D).1
  have B : dotQ s.q b=dotQ s.q s.q := by
    have E := dot_subtract s.q b s.mu₁₂ a
    change dotQ s.q s.q=dotQ s.q b-s.mu₁₂*dotQ s.q a at E
    rw [dot_comm s.q a,A,mul_zero,sub_zero] at E
    exact E.symm
  have L : t.mu₂₃=s.mu₂₃-k := by
    change dotQ s.q (subtractMultiple c k b)/dotQ s.q s.q=dotQ s.q c/dotQ s.q s.q-k
    rw [dot_subtract,B,quotient_shift _ _ _ G.ne']
  exact ⟨L,rfl,rfl,rfl⟩

theorem reduce₃₁_spec (a b c : Q3) (D : volume a b c≠0) (k : ℚ) :
    let s := exactGram3 a b c
    let t := exactGram3 a b (subtractMultiple c k a)
    t.mu₁₃=s.mu₁₃-k ∧ t.mu₂₃=s.mu₂₃ ∧ t.mu₁₂=s.mu₁₂ ∧
      t.metric.g₁=s.metric.g₁ ∧ t.metric.g₂=s.metric.g₂ := by
  let s := exactGram3 a b c
  let t := exactGram3 a b (subtractMultiple c k a)
  have G := (gramRegular a b c D).1
  change 0<sqQ3 a at G
  rw [square_dot] at G
  have A : dotQ a s.q=0 := (gram_orth_regular a b c D).1
  have L : t.mu₁₃=s.mu₁₃-k := by
    change dotQ a (subtractMultiple c k a)/dotQ a a=dotQ a c/dotQ a a-k
    rw [dot_subtract,quotient_shift _ _ _ G.ne']
  have M : t.mu₂₃=s.mu₂₃ := by
    change dotQ s.q (subtractMultiple c k a)/dotQ s.q s.q=dotQ s.q c/dotQ s.q s.q
    rw [dot_subtract,dot_comm s.q a,A,mul_zero,sub_zero]
  exact ⟨L,M,rfl,rfl,rfl⟩

theorem nearest_bound (q : ℚ) : |q-(roundRat q:ℚ)|≤1/2 := by
  rw [abs_sub_comm]
  exact dot_rounded q

theorem posOrZero (x : ℚ) : 0≤x^2 := sq_nonneg x

theorem halfSquare (x : ℚ) (X : |x|≤1/2) : x^2≤1/4 := by
  have A := mul_le_mul X X (abs_nonneg x) (by norm_num : (0:ℚ)≤1/2)
  rw [← sq,sq_abs] at A
  linarith only [A]

#print axioms reduce₂_spec
#print axioms reduce₃₂_spec
#print axioms reduce₃₁_spec
end BurningVerified.Symbolic.Refute.Spatial
