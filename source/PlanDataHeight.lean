import TraceHeight
open scoped BigOperators
set_option maxHeartbeats 4800000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

theorem abs_cast_bound {a : ℤ} {h : ℕ} (H : |(a:ℚ)|≤((2^h:ℕ):ℚ)) :
    fitsHeight h a := by
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at H
  exact_mod_cast H

theorem rational_dot_bound {d : ℕ} (a x : QVec d) (A B : ℚ)
    (Q : 0≤A) (H : ∀ i,|a i|≤A) (S : ∀ i,|x i|≤B) :
    |qdotN a x|≤(d:ℚ)*(A*B) := by
  unfold qdotN
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have T : (∑ i,|a i*x i|)≤∑ _i : Fin d,A*B := by
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul (H j) (S j) (abs_nonneg _) Q
  simpa using T

theorem aux_normal_height {n : ℕ} (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ)
    (T I J : ℕ) (R : checkInverse C.generators C.inverse=true)
    (H : checkAuxDirection C a T=true)
    (U : ∀ i j,|C.inverse i j|≤((2^I:ℕ):ℚ))
    (V : T≤2^J) :
    ∀ i,fitsHeight ((n+1)+I+J) (primitiveNormal a i) := by
  intro i
  apply abs_cast_bound
  let b := castNormal (primitiveNormal a)
  have S (j : Fin (n+1)) : |qdotN b (C.generators j)|≤((2^J:ℕ):ℚ) :=
    ((checkAuxDirection_sound C a T H).2 j).trans (by exact_mod_cast V)
  change |b i|≤_
  rw [checkInverse_dual b _ _ R i]
  have A := rational_dot_bound (fun j=> C.inverse j i) (fun j=>qdotN b (C.generators j))
    ((2^I:ℕ):ℚ) ((2^J:ℕ):ℚ) (by positivity) (fun j=>U j i) S
  refine A.trans ?_
  rw [Nat.pow_add,Nat.pow_add]
  have D : (((n+1:ℕ):ℚ))≤((2^(n+1):ℕ):ℚ) := by
    exact_mod_cast (Nat.le_succ (n+1)).trans (pow2_covers_succ (n+1))
  push_cast
  have F := mul_le_mul_of_nonneg_right D (show (2:ℚ)^I*(2:ℚ)^J≥0 by positivity)
  push_cast at F
  simpa only [Nat.cast_ofNat,Nat.cast_succ,mul_assoc] using F

theorem chart_data_level_height {n : ℕ} (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ)
    (T A O J : ℕ) (H : checkAuxDirection C a T=true)
    (Z : ∀ i,fitsHeight A (primitiveNormal a i))
    (U : ∀ i,|C.origin i|≤((2^O:ℕ):ℚ)) (V : T≤2^J) :
    let l := ceilR (chartRange C (primitiveNormal a)).1
    let s := windowCount l (chartRange C (primitiveNormal a)).2.floor
    ∀ j : ℕ, j<s → fitsHeight ((n+1)+A+O+J+2) (l+(j:ℤ)) := by
  let b := primitiveNormal a
  let l := ceilR (chartRange C b).1
  let u := (chartRange C b).2.floor
  dsimp only
  intro j J'
  change j<windowCount l u at J'
  let k := l+(j:ℤ)
  apply abs_cast_bound
  have L : l≤k := by dsimp [k]; omega
  have P : k≤u := by unfold windowCount at J'; dsimp [k]; omega
  have L' := (ceilR_le_iff _ _).mp L
  have U' := (le_floorR_iff _ _).mp P
  change qdotN (castNormal b) C.origin-projectionRadius C b≤(k:ℚ) at L'
  change (k:ℚ)≤qdotN (castNormal b) C.origin+projectionRadius C b at U'
  have X : |(k:ℚ)|≤|qdotN (castNormal b) C.origin|+projectionRadius C b := by
    rw [abs_le]
    obtain ⟨G,F⟩ := abs_le.mp (le_refl |qdotN (castNormal b) C.origin|)
    constructor <;> linarith only [L',U',G,F]
  have Q (i : Fin (n+1)) : |castNormal b i|≤((2^A:ℕ):ℚ) := by
    change |(b i:ℚ)|≤_
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact_mod_cast Z i
  have G := rational_dot_bound (castNormal b) C.origin _ _ (show 0≤((2^A:ℕ):ℚ) by positivity) Q U
  have R : projectionRadius C b≤2*((n+1:ℕ):ℚ)*((2^J:ℕ):ℚ) := by
    have F (i : Fin (n+1)) : |qdotN (castNormal b) (C.generators i)|≤((2^J:ℕ):ℚ) :=
      ((checkAuxDirection_sound C a T H).2 i).trans (by exact_mod_cast V)
    unfold projectionRadius
    have E := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ:Finset (Fin (n+1))))=>F i)
    exact (mul_le_mul_of_nonneg_left E (by norm_num)).trans_eq (by simp;ring)
  refine X.trans ((add_le_add G R).trans ?_)
  have N : (((n+1:ℕ):ℚ))≤((2^(n+1):ℕ):ℚ) :=
    by exact_mod_cast (Nat.le_succ (n+1)).trans (pow2_covers_succ (n+1))
  have G₁ : (1:ℚ)≤2^A := one_le_pow₀ (by norm_num)
  have G₂ : (1:ℚ)≤2^O := one_le_pow₀ (by norm_num)
  have G₃ : (1:ℚ)≤2^J := one_le_pow₀ (by norm_num)
  have T₁ := mul_le_mul_of_nonneg_left G₃ (show 0≤(2:ℚ)^A*2^O by positivity)
  have T₂ := mul_le_mul G₁ G₂ (by norm_num : (0:ℚ)≤1) (by positivity : (0:ℚ)≤2^A)
  have T₃ := mul_le_mul_of_nonneg_right T₂ (show 0≤(2:ℚ)^J by positivity)
  have P0 : 0≤(2:ℚ)^A*2^O*2^J := by positivity
  have S₁ : (2:ℚ)^A*2^O+2*2^J≤4*(2^A*2^O*2^J) := by linarith only [T₁,T₃,P0]
  have W := mul_le_mul N S₁ (by positivity : (0:ℚ)≤2^A*2^O+2*2^J)
    (by positivity : (0:ℚ)≤((2^(n+1):ℕ):ℚ))
  push_cast at W ⊢
  simp only [pow_add,pow_one] at W ⊢
  linarith only [W]

#print axioms aux_normal_height
#print axioms chart_data_level_height
end BurningVerified.Symbolic.Refute.Transport
