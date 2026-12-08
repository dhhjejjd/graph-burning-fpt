import GramCorrection3
import SpatialLLLProposer
set_option maxHeartbeats 3400000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan

theorem sqQ3_nonnegative (a : Q3) : 0≤sqQ3 a :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem sqQ3_pos (a : Q3) (A : a≠(0,0,0)) : 0<sqQ3 a := by
  by_contra! H
  unfold sqQ3 at H
  have Q : a.1^2=0 := by linarith only [H,sq_nonneg a.1,sq_nonneg a.2.1,sq_nonneg a.2.2]
  have R : a.2.1^2=0 := by linarith only [H,sq_nonneg a.1,sq_nonneg a.2.1,sq_nonneg a.2.2]
  have S : a.2.2^2=0 := by linarith only [H,sq_nonneg a.1,sq_nonneg a.2.1,sq_nonneg a.2.2]
  rw [pow_two] at Q R S
  exact A (extQ ((mul_eq_zero.mp Q).elim id id) ((mul_eq_zero.mp R).elim id id) ((mul_eq_zero.mp S).elim id id))

theorem cross_sq_identity (a b : Q3) :
    sqQ3 (cross a b)=sqQ3 a*sqQ3 b-(dotQ a b)^2 := by
  unfold sqQ3 cross dotQ
  ring

theorem volume_shear₂ (a b c : Q3) (x : ℚ) :
    volume a (subtractMultiple b x a) c=volume a b c := by
  unfold volume dotQ cross subtractMultiple
  ring

theorem volume_shear₃ (a b c : Q3) (x y : ℚ) :
    volume a b (subtractMultiple (subtractMultiple c x a) y b)=volume a b c := by
  unfold volume dotQ cross subtractMultiple
  ring

theorem exactGram_volume (a b c : Q3) :
    let s := exactGram3 a b c
    volume s.p s.q s.r=volume a b c := by
  let m := dotQ a b/dotQ a a
  let q := subtractMultiple b m a
  let n := dotQ a c/dotQ a a
  let k := dotQ q c/dotQ q q
  change volume a q (subtractMultiple (subtractMultiple c n a) k q)=_
  rw [volume_shear₃,volume_shear₂]

theorem gramRegular (a b c : Q3) (D : volume a b c≠0) :
    let s := exactGram3 a b c
    0<s.metric.g₁ ∧ 0<s.metric.g₂ ∧ 0<s.metric.g₃ := by
  let s := exactGram3 a b c
  have P : volume s.p s.q s.r≠0 := fun E=>D ((exactGram_volume a b c).symm.trans E)
  have A : s.p≠(0,0,0) := fun E=>P (by rw [E]; simp [volume,dotQ,cross])
  have B : s.q≠(0,0,0) := fun E=>P (by rw [E]; simp [volume,dotQ,cross])
  have C : s.r≠(0,0,0) := fun E=>P (by rw [E]; simp [volume,dotQ,cross])
  exact ⟨sqQ3_pos _ A,sqQ3_pos _ B,sqQ3_pos _ C⟩

theorem gram_orth_regular (a b c : Q3) (D : volume a b c≠0) :
    let s := exactGram3 a b c
    dotQ s.p s.q=0 ∧ dotQ s.p s.r=0 ∧ dotQ s.q s.r=0 := by
  let μ := dotQ a b/dotQ a a
  let q := subtractMultiple b μ a
  let ν := dotQ a c/dotQ a a
  let ξ := dotQ q c/dotQ q q
  let r := subtractMultiple (subtractMultiple c ν a) ξ q
  obtain ⟨A,B,_⟩ := gramRegular a b c D
  change 0<sqQ3 a at A
  change 0<sqQ3 q at B
  rw [square_dot] at A B
  have Aq : dotQ a q=0 := by
    unfold q
    rw [dot_subtract]
    change dotQ a b-dotQ a b/dotQ a a*dotQ a a=0
    rw [div_mul_cancel₀ _ A.ne',sub_self]
  have Ar : dotQ a r=0 := by
    unfold r
    rw [dot_subtract,dot_subtract,Aq,mul_zero,sub_zero]
    change dotQ a c-dotQ a c/dotQ a a*dotQ a a=0
    rw [div_mul_cancel₀ _ A.ne',sub_self]
  have Qr : dotQ q r=0 := by
    unfold r
    rw [dot_subtract,dot_subtract,dot_comm q a,Aq,mul_zero,sub_zero]
    change dotQ q c-dotQ q c/dotQ q q*dotQ q q=0
    rw [div_mul_cancel₀ _ B.ne',sub_self]
  exact ⟨Aq,Ar,Qr⟩

theorem gram_energy_regular (a b c : Q3) (D : volume a b c≠0) (z : Q3) :
    let s := exactGram3 a b c
    sqQ3 (qsum3 a b c z)=
      (z.1+s.mu₁₂*z.2.1+s.mu₁₃*z.2.2)^2*s.metric.g₁+
      (z.2.1+s.mu₂₃*z.2.2)^2*s.metric.g₂+z.2.2^2*s.metric.g₃ := by
  let s := exactGram3 a b c
  obtain ⟨A,B,C⟩ := gram_orth_regular a b c D
  let w : Q3 := (z.1+s.mu₁₂*z.2.1+s.mu₁₃*z.2.2,z.2.1+s.mu₂₃*z.2.2,z.2.2)
  have R : qsum3 a b c z=qsum3 s.p s.q s.r w :=
    gram_coordinates a b c s.mu₁₂ s.mu₁₃ s.mu₂₃ z
  dsimp only
  rw [R,orthogonal_energy _ _ _ w A B C]
  rfl

theorem sqGram_b (a b c : Q3) (D : volume a b c≠0) :
    let s := exactGram3 a b c
    sqQ3 b=s.mu₁₂^2*s.metric.g₁+s.metric.g₂ := by
  have H := gram_energy_regular a b c D (0,1,0)
  simpa [qsum3] using H

theorem sqGram_c (a b c : Q3) (D : volume a b c≠0) :
    let s := exactGram3 a b c
    sqQ3 c=s.mu₁₃^2*s.metric.g₁+s.mu₂₃^2*s.metric.g₂+s.metric.g₃ := by
  have H := gram_energy_regular a b c D (0,0,1)
  simpa [qsum3] using H

theorem dotGram_b (a b c : Q3) (D : volume a b c≠0) :
    let s := exactGram3 a b c
    dotQ a b=s.mu₁₂*s.metric.g₁ := by
  have G := (gramRegular a b c D).1
  change 0<sqQ3 a at G
  rw [square_dot] at G
  change _=dotQ a b/dotQ a a*sqQ3 a
  rw [square_dot,div_mul_cancel₀ _ G.ne']

theorem dotGram_c (a b c : Q3) (D : volume a b c≠0) :
    let s := exactGram3 a b c
    dotQ a c=s.mu₁₃*s.metric.g₁ := by
  have G := (gramRegular a b c D).1
  change 0<sqQ3 a at G
  rw [square_dot] at G
  change _=dotQ a c/dotQ a a*sqQ3 a
  rw [square_dot,div_mul_cancel₀ _ G.ne']

theorem crossGram₂ (a b c : Q3) (D : volume a b c≠0) :
    let s := exactGram3 a b c
    sqQ3 (cross a b)=s.metric.g₁*s.metric.g₂ := by
  let s := exactGram3 a b c
  change _=s.metric.g₁*s.metric.g₂
  rw [cross_sq_identity,sqGram_b a b c D,dotGram_b a b c D]
  change s.metric.g₁*(s.mu₁₂^2*s.metric.g₁+s.metric.g₂)-
    (s.mu₁₂*s.metric.g₁)^2=_
  ring

theorem crossGram₃ (a b c : Q3) (D : volume a b c≠0) :
    let s := exactGram3 a b c
    sqQ3 (cross a c)=s.metric.g₁*(s.metric.g₃+s.mu₂₃^2*s.metric.g₂) := by
  let s := exactGram3 a b c
  change _=s.metric.g₁*(s.metric.g₃+s.mu₂₃^2*s.metric.g₂)
  rw [cross_sq_identity,sqGram_c a b c D,dotGram_c a b c D]
  change s.metric.g₁*(s.mu₁₃^2*s.metric.g₁+s.mu₂₃^2*s.metric.g₂+s.metric.g₃)-
    (s.mu₁₃*s.metric.g₁)^2=_
  ring

#print axioms gramRegular
#print axioms crossGram₂
#print axioms crossGram₃
end BurningVerified.Symbolic.Refute.Spatial
