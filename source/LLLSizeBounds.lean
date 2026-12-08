import LLLTotal3
set_option maxHeartbeats 5000000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan

/-- Classical Gram identity in dimension three, proved over exact rationals. -/
theorem square_volume_gram (a b c : Q3) :
    (volume a b c)^2=
      sqQ3 a*sqQ3 b*sqQ3 c+2*dotQ a b*dotQ a c*dotQ b c-
        sqQ3 a*(dotQ b c)^2-sqQ3 b*(dotQ a c)^2-sqQ3 c*(dotQ a b)^2 := by
  unfold volume sqQ3 dotQ cross
  ring

theorem ortho_gram_product (a b c : Q3) (D : volume a b c≠0) :
    (volume a b c)^2=(exactGram3 a b c).metric.g₁*(exactGram3 a b c).metric.g₂*
      (exactGram3 a b c).metric.g₃ := by
  let s := exactGram3 a b c
  obtain ⟨A,B,C⟩ := gram_orth_regular a b c D
  change _=sqQ3 s.p*sqQ3 s.q*sqQ3 s.r
  rw [← exactGram_volume a b c,square_volume_gram,A,B,C]
  ring

def prefix₁ (T : Tet) (U : Basis3) : ℤ := sqInt3 (actualCol T U.u)
def prefix₂ (T : Tet) (U : Basis3) : ℤ := sqInt3 (crossInt3 (actualCol T U.u) (actualCol T U.v))
def invariant₃ (T : Tet) : ℚ := (tetDen T:ℚ)^6*T.det^2

theorem prefix₁_cast (T : Tet) (U : Basis3) :
    (prefix₁ T U:ℚ)=(tetDen T:ℚ)^2*(metricOf T U).g₁ := by
  unfold prefix₁
  rw [sqInt3_cast,actualCol_cast,sq_scale]
  rfl

theorem prefix₂_cast (T : Tet) (U : Basis3) (D : T.det≠0) (H : U.Unimodular) :
    (prefix₂ T U:ℚ)= (tetDen T:ℚ)^4*((metricOf T U).g₁*(metricOf T U).g₂) := by
  unfold prefix₂
  rw [sqInt3_cast,crossInt3_cast,actualCol_cast,actualCol_cast,cross_scale,sq_scale]
  change ((tetDen T:ℚ)^2)^2 * sqQ3 (cross (col₁ T U) (col₂ T U))=_
  rw [crossGram₂ (col₁ T U) (col₂ T U) (col₃ T U) (cols_volume_ne T U D H)]
  change ((tetDen T:ℚ)^2)^2*((metricOf T U).g₁*(metricOf T U).g₂)=_
  ring

theorem scaled_last_identity (T : Tet) (U : Basis3) (D : T.det≠0) (H : U.Unimodular) :
    (prefix₂ T U:ℚ)*((tetDen T:ℚ)^2*(metricOf T U).g₃)=invariant₃ T := by
  have G := ortho_gram_product (col₁ T U) (col₂ T U) (col₃ T U) (cols_volume_ne T U D H)
  change (volume (transposeT T (rat3 U.u)) (transposeT T (rat3 U.v)) (transposeT T (rat3 U.w)))^2=
          (metricOf T U).g₁*(metricOf T U).g₂*(metricOf T U).g₃ at G
  rw [transpose_vol,← det3_rat,mul_pow] at G
  have X : (U.det:ℚ)^2=1 := by
    rcases H with H|H <;> rw [H] <;> norm_num
  change T.det^2*(U.det:ℚ)^2=_ at G
  rw [X,mul_one] at G
  rw [prefix₂_cast T U D H]
  unfold invariant₃
  calc
    _=(tetDen T:ℚ)^6*((metricOf T U).g₁*(metricOf T U).g₂*(metricOf T U).g₃) := by ring
    _=(tetDen T:ℚ)^6*T.det^2 := by rw [G]

theorem prefix_integer_lower (T : Tet) (U : Basis3) (D : T.det≠0) (H : U.Unimodular) :
    (1:ℚ)≤prefix₁ T U ∧ (1:ℚ)≤prefix₂ T U := by
  have F : (0:ℚ)<tetDen T := by exact_mod_cast tetDen_pos T
  obtain ⟨A,B,C⟩ := gramRegular _ _ _ (cols_volume_ne T U D H)
  change 0<(metricOf T U).g₁ at A
  change 0<(metricOf T U).g₂ at B
  have L : (0:ℚ)<(prefix₁ T U:ℚ) := by rw [prefix₁_cast]; exact mul_pos (pow_pos F _) A
  have R : (0:ℚ)<(prefix₂ T U:ℚ) := by rw [prefix₂_cast T U D H]; exact mul_pos (pow_pos F _) (mul_pos A B)
  have L' : (0:ℤ)<prefix₁ T U := by exact_mod_cast L
  have R' : (0:ℤ)<prefix₂ T U := by exact_mod_cast R
  exact ⟨by exact_mod_cast (show (1:ℤ)≤prefix₁ T U by omega),
    by exact_mod_cast (show (1:ℤ)≤prefix₂ T U by omega)⟩

theorem scaled_gram_bounds (T : Tet) (U : Basis3) (D : T.det≠0) (H : U.Unimodular) :
    let s : ℚ := (tetDen T:ℚ)^2
    let m := metricOf T U
    s*m.g₁≤(potentialNat T U:ℚ) ∧ s*m.g₂≤(potentialNat T U:ℚ) ∧
      s*m.g₃≤ invariant₃ T := by
  let s : ℚ := (tetDen T:ℚ)^2
  let m := metricOf T U
  have S : 0≤s := sq_nonneg _
  obtain ⟨A,B,C⟩ := gramRegular _ _ _ (cols_volume_ne T U D H)
  change 0<m.g₁ at A
  change 0<m.g₂ at B
  change 0<m.g₃ at C
  obtain ⟨L,R⟩ := prefix_integer_lower T U D H
  have X : (prefix₁ T U:ℚ)=s*m.g₁ := prefix₁_cast T U
  have Y : (prefix₂ T U:ℚ)=(prefix₁ T U:ℚ)*(s*m.g₂) := by
    rw [prefix₂_cast T U D H,X]
    unfold s m
    ring
  have Z := scaled_last_identity T U D H
  have E : (potentialNat T U:ℚ)=(prefix₁ T U:ℚ)*(prefix₂ T U:ℚ) := by
    have X : (0:ℤ)≤prefix₁ T U := by exact_mod_cast ((by norm_num : (0:ℚ)≤1).trans L)
    have Y : (0:ℤ)≤prefix₂ T U := by exact_mod_cast ((by norm_num : (0:ℚ)≤1).trans R)
    exact_mod_cast Int.toNat_of_nonneg (mul_nonneg X Y)
  have U1 := mul_le_mul_of_nonneg_left R (show 0≤(prefix₁ T U:ℚ) by linarith only [L])
  have U2 := mul_le_mul_of_nonneg_right L (mul_nonneg S B.le)
  have U3 := mul_le_mul_of_nonneg_right R (mul_nonneg S C.le)
  refine ⟨?_,?_,?_⟩
  · change s*m.g₁≤(potentialNat T U:ℚ)
    rw [← X,E]
    simpa only [mul_one] using U1
  · change s*m.g₂≤(potentialNat T U:ℚ)
    rw [one_mul,← Y] at U2
    exact U2.trans (by rw [E]; simpa only [one_mul] using
      mul_le_mul_of_nonneg_right L (show (0:ℚ)≤prefix₂ T U by linarith only [R]))
  · change s*m.g₃≤ invariant₃ T
    rw [one_mul] at U3
    exact U3.trans (by exact Z.le)

#print axioms scaled_gram_bounds
end BurningVerified.Symbolic.Refute.Spatial
