import RoundedEnergy3
set_option maxHeartbeats 3100000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan

def correction3 (s : Gram3) (e : Q3) : Q3 :=
  let y := inverseTransposed s.metric e
  qsum3 s.p s.q s.r (y.1/s.metric.g₁,y.2.1/s.metric.g₂,y.2.2/s.metric.g₃)

theorem gram_metric_pos (s : Gram3) (R : s.metric.Reduced) :
    0<s.metric.g₁ ∧ 0<s.metric.g₂ ∧ 0<s.metric.g₃ := by
  have A := R.1
  have B := R.2.1
  have C := R.2.2.1
  exact ⟨A,by linarith only [A,B],by linarith only [A,C]⟩

theorem div_square_energy (a b : ℚ) (B : b≠0) : (a/b)^2*b=a^2/b := by
  rw [pow_two,mul_assoc,div_mul_cancel₀ _ B,mul_comm,← mul_div_assoc,← pow_two]

theorem correction3_energy (a b c e : Q3) (R : (exactGram3 a b c).metric.Reduced) :
    sqQ3 (correction3 (exactGram3 a b c) e)=inverseEnergy (exactGram3 a b c).metric e := by
  let s := exactGram3 a b c
  have ⟨A,B,C⟩ := gram_orthogonal a b c R
  have ⟨P,Q,T⟩ := gram_metric_pos s R
  let y := inverseTransposed s.metric e
  let z : Q3 := (y.1/s.metric.g₁,y.2.1/s.metric.g₂,y.2.2/s.metric.g₃)
  change sqQ3 (qsum3 s.p s.q s.r z)=_
  rw [orthogonal_energy _ _ _ z A B C]
  change (y.1/s.metric.g₁)^2*s.metric.g₁+
     (y.2.1/s.metric.g₂)^2*s.metric.g₂+(y.2.2/s.metric.g₃)^2*s.metric.g₃=_
  rw [div_square_energy _ _ P.ne',div_square_energy _ _ Q.ne',div_square_energy _ _ T.ne']
  rfl

theorem dot_comb_left (a b c z d : Q3) :
    dotQ (qsum3 a b c z) d=z.1*dotQ a d+z.2.1*dotQ b d+z.2.2*dotQ c d := by
  unfold qsum3 dotQ
  ring

theorem dot_comb_right (a b c z d : Q3) :
    dotQ d (qsum3 a b c z)=z.1*dotQ d a+z.2.1*dotQ d b+z.2.2*dotQ d c := by
  unfold qsum3 dotQ
  ring

theorem correction3_dots (a b c e : Q3) (R : (exactGram3 a b c).metric.Reduced) :
    let x := correction3 (exactGram3 a b c) e
    dotQ a x=e.1 ∧ dotQ b x=e.2.1 ∧ dotQ c x=e.2.2 := by
  let s := exactGram3 a b c
  let x := correction3 s e
  have ⟨A,B,C⟩ := gram_orthogonal a b c R
  have ⟨P,Q,T⟩ := gram_metric_pos s R
  let y := inverseTransposed s.metric e
  let z : Q3 := (y.1/s.metric.g₁,y.2.1/s.metric.g₂,y.2.2/s.metric.g₃)
  have PA : dotQ s.p x=y.1 := by
    change dotQ s.p (qsum3 s.p s.q s.r z)=_
    rw [dot_comb_right,A,B,← square_dot]
    change y.1/s.metric.g₁*s.metric.g₁+z.2.1*0+z.2.2*0=y.1
    rw [div_mul_cancel₀ _ P.ne',mul_zero,mul_zero,add_zero,add_zero]
  have QA : dotQ s.q x=y.2.1 := by
    change dotQ s.q (qsum3 s.p s.q s.r z)=_
    rw [dot_comb_right,dot_comm s.q s.p,A,C,← square_dot]
    change z.1*0+y.2.1/s.metric.g₂*s.metric.g₂+z.2.2*0=y.2.1
    rw [div_mul_cancel₀ _ Q.ne',mul_zero,mul_zero,zero_add,add_zero]
  have RA : dotQ s.r x=y.2.2 := by
    change dotQ s.r (qsum3 s.p s.q s.r z)=_
    rw [dot_comb_right,dot_comm s.r s.p,dot_comm s.r s.q,B,C,← square_dot]
    change z.1*0+z.2.1*0+y.2.2/s.metric.g₃*s.metric.g₃=y.2.2
    rw [div_mul_cancel₀ _ T.ne',mul_zero,mul_zero,zero_add,zero_add]
  have J : dotQ b x=dotQ s.q x+s.mu₁₂*dotQ a x := by
    have E := dot_subtract x b s.mu₁₂ a
    change dotQ x s.q=dotQ x b-s.mu₁₂*dotQ x a at E
    rw [dot_comm x s.q,dot_comm x b,dot_comm x a] at E
    linarith only [E]
  have K : dotQ c x=dotQ s.r x+s.mu₁₃*dotQ a x+s.mu₂₃*dotQ s.q x := by
    have E : dotQ x s.r=dotQ x c-s.mu₁₃*dotQ x a-s.mu₂₃*dotQ x s.q := by
      change dotQ x (subtractMultiple (subtractMultiple c s.mu₁₃ a) s.mu₂₃ s.q)=_
      rw [dot_subtract,dot_subtract]
    rw [dot_comm x s.r,dot_comm x c,dot_comm x a,dot_comm x s.q] at E
    linarith only [E]
  change dotQ a x=e.1 ∧ dotQ b x=e.2.1 ∧ dotQ c x=e.2.2
  have E : dotQ a x=e.1 := PA
  refine ⟨E,?_⟩
  rw [J,K,E,RA,QA]
  change e.2.1-s.mu₁₂*e.1+s.mu₁₂*e.1=e.2.1 ∧
    e.2.2-s.mu₁₃*e.1-s.mu₂₃*(e.2.1-s.mu₁₂*e.1)+s.mu₁₃*e.1+s.mu₂₃*(e.2.1-s.mu₁₂*e.1)=e.2.2
  constructor <;> ring

#print axioms correction3_energy
#print axioms correction3_dots
end BurningVerified.Symbolic.Refute.Spatial
