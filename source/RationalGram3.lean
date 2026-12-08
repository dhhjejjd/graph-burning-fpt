import SpatialIntegerBasis
import ReducedCachedScan
set_option maxHeartbeats 4100000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan

def subtractMultiple (a : Q3) (r : ℚ) (b : Q3) : Q3 :=
  (a.1-r*b.1,a.2.1-r*b.2.1,a.2.2-r*b.2.2)

theorem dot_subtract (u a : Q3) (r : ℚ) (b : Q3) :
    dotQ u (subtractMultiple a r b)=dotQ u a-r*dotQ u b := by
  unfold dotQ subtractMultiple
  ring

theorem square_dot (u : Q3) : sqQ3 u=dotQ u u := by unfold dotQ sqQ3; ring

structure Gram3 where
  p : Q3
  q : Q3
  r : Q3
  mu₁₂ : ℚ
  mu₁₃ : ℚ
  mu₂₃ : ℚ

def exactGram3 (a b c : Q3) : Gram3 :=
  let μ := dotQ a b/dotQ a a
  let q := subtractMultiple b μ a
  let ν := dotQ a c/dotQ a a
  let ξ := dotQ q c/dotQ q q
  let r := subtractMultiple (subtractMultiple c ν a) ξ q
  ⟨a,q,r,μ,ν,ξ⟩

def Gram3.metric (G : Gram3) : Metric3 :=
  ⟨sqQ3 G.p,sqQ3 G.q,sqQ3 G.r,G.mu₁₂,G.mu₁₃,G.mu₂₃⟩

theorem gram_orthogonal (a b c : Q3) (G : (exactGram3 a b c).metric.Reduced) :
    let s := exactGram3 a b c
    dotQ s.p s.q=0 ∧ dotQ s.p s.r=0 ∧ dotQ s.q s.r=0 := by
  let μ := dotQ a b/dotQ a a
  let q := subtractMultiple b μ a
  let ν := dotQ a c/dotQ a a
  let ξ := dotQ q c/dotQ q q
  let r := subtractMultiple (subtractMultiple c ν a) ξ q
  obtain ⟨A,B,_,_,_,_⟩ := G
  change 0<sqQ3 a at A
  change sqQ3 a/2≤sqQ3 q at B
  have C : 0<sqQ3 q := by linarith only [A,B]
  rw [square_dot] at A C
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
    rw [div_mul_cancel₀ _ C.ne',sub_self]
  exact ⟨Aq,Ar,Qr⟩

theorem gram_coordinates (p b c : Q3) (m n s : ℚ) (z : Q3) :
    let q := subtractMultiple b m p
    let r := subtractMultiple (subtractMultiple c n p) s q
    qsum3 p b c z=qsum3 p q r (z.1+m*z.2.1+n*z.2.2,z.2.1+s*z.2.2,z.2.2) := by
  dsimp only
  apply extQ <;> unfold qsum3 subtractMultiple <;> ring

theorem orthogonal_energy (a b c z : Q3) (A : dotQ a b=0) (B : dotQ a c=0) (C : dotQ b c=0) :
    sqQ3 (qsum3 a b c z) = z.1^2*sqQ3 a+z.2.1^2*sqQ3 b+z.2.2^2*sqQ3 c := by
  calc
    _ = z.1^2*sqQ3 a+z.2.1^2*sqQ3 b+z.2.2^2*sqQ3 c+
          2*z.1*z.2.1*dotQ a b+2*z.1*z.2.2*dotQ a c+2*z.2.1*z.2.2*dotQ b c := by
      unfold sqQ3 qsum3 dotQ
      ring
    _ = _ := by rw [A,B,C]; ring

theorem gram_energy (a b c : Q3) (G : (exactGram3 a b c).metric.Reduced) (z : Z3) :
    (exactGram3 a b c).metric.energy z.1 z.2.1 z.2.2=sqQ3 (qsum3 a b c (rat3 z)) := by
  let s := exactGram3 a b c
  obtain ⟨A,B,C⟩ := gram_orthogonal a b c G
  let v : Q3 := rat3 z
  let w : Q3 := (v.1+s.mu₁₂*v.2.1+s.mu₁₃*v.2.2,v.2.1+s.mu₂₃*v.2.2,v.2.2)
  have R : qsum3 a b c v=qsum3 s.p s.q s.r w :=
    gram_coordinates a b c s.mu₁₂ s.mu₁₃ s.mu₂₃ v
  change _=sqQ3 (qsum3 a b c v)
  rw [R,orthogonal_energy _ _ _ w A B C]
  rfl

#print axioms gram_energy
end BurningVerified.Symbolic.Refute.Spatial
