import ChartExists
open scoped BigOperators
set_option maxHeartbeats 5800000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

theorem chart_radius_origin_height {n : ℕ} (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ)
    (T A O J : ℕ) (H : checkAuxDirection C a T=true)
    (Z : ∀ i,fitsHeight A (primitiveNormal a i))
    (U : ∀ i,|C.origin i|≤((2^O:ℕ):ℚ)) (V : T≤2^J) :
    |qdotN (castNormal (primitiveNormal a)) C.origin|+projectionRadius C (primitiveNormal a)≤
      ((2^((n+1)+A+O+J+2):ℕ):ℚ) := by
  let b := primitiveNormal a
  change |qdotN (castNormal b) C.origin|+projectionRadius C b≤_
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
  refine (add_le_add G R).trans ?_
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

theorem fullPlan_guard_data {n : ℕ} (base : List Row) (C : AffineBoxUse (n+1)) (T : ℕ)
    (oracle : Numbered→Option (List ℤ)) (P : SplitPlan n) (I O J : ℕ)
    (E : fullPlan base C T oracle=some P)
    (U : ∀ i j,|C.inverse i j|≤((2^I:ℕ):ℚ))
    (V : ∀ i,|C.origin i|≤((2^O:ℕ):ℚ)) (W : T≤2^J) :
    fitsHeight (2*(n+1)+I+O+2*J+3) (P.lo-1) := by
  unfold fullPlan at E
  split at E
  · rename_i S
    obtain ⟨a,R,A⟩ := Option.bind_eq_some_iff.mp E
    dsimp only at A
    cases A
    have H := proposeAuxDirection_sound oracle C T a R
    simp only [checkSimplexBox,Bool.and_eq_true,checkAffineBox] at S
    have X := aux_normal_height C a T I J S.1.1.2.1 H U W
    let b := primitiveNormal a
    let l := (chartRange C b).1
    let u := (chartRange C b).2
    have Y := chart_radius_origin_height C a T ((n+1)+I+J) O J H X V W
    have Rad : 0≤projectionRadius C b := by unfold projectionRadius; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _=>abs_nonneg _))
    have L : |l|≤((2^((n+1)+((n+1)+I+J)+O+J+2):ℕ):ℚ) := by
      change |qdotN (castNormal b) C.origin-projectionRadius C b|≤_
      exact (abs_sub _ _).trans (by rwa [abs_of_nonneg Rad])
    have F : |u|≤((2^((n+1)+((n+1)+I+J)+O+J+2):ℕ):ℚ) := by
      change |qdotN (castNormal b) C.origin+projectionRadius C b|≤_
      exact (abs_add_le _ _).trans (by rwa [abs_of_nonneg Rad])
    have K := (rationalBound_to_tail_height l u _ L F).1
    exact fitsHeight_mono (by omega) K
  · contradiction

theorem fullPlan_height_with_guard {n h c : ℕ} (base : List Row) (C : AffineBoxUse (n+1))
    (oracle : Numbered→Option (List ℤ)) (P : SplitPlan n)
    (S : wellScoped (n+1) base) (B : matrixHeight ⟨n+1,base⟩ h)
    (H : ∀ j,ActivePoint base (chartPoints C j))
    (E : fullPlan base C (c*(n+1)^2) oracle=some P) :
    let L := (levelFactor c (n+1)+1)*(h+1)
    (∀ i,fitsHeight L (P.dir i)) ∧
    (∀ k<P.levels,fitsHeight L (P.lo+(k:ℤ))) ∧ fitsHeight L (P.lo-1) := by
  let d := n+1
  have G : checkSimplexBox base C=true := by
    have Y := E
    unfold fullPlan at Y
    split at Y
    · assumption
    · contradiction
  simp only [checkSimplexBox,checkAffineBox,Bool.and_eq_true] at G
  obtain ⟨U,V⟩ := activeChart_data base C h S B G.1.1.2.1 H
  have Q : c*d^2≤2^(c+2*d) := by
    have P1 : c≤(2:ℕ)^c := (Nat.le_succ _).trans (pow2_covers_succ _)
    have P2 : d≤(2:ℕ)^d := (Nat.le_succ _).trans (pow2_covers_succ _)
    calc
      _ ≤ 2^c*(2^d)^2 := Nat.mul_le_mul P1 (Nat.pow_le_pow_left P2 _)
      _ = _ := by rw [← Nat.pow_mul,← Nat.pow_add,Nat.mul_comm d 2]
  obtain ⟨X,Y⟩ := fullPlan_height_from_active base C oracle P S B H E
  have N : levelFactor c d*(h+1)+1≤(levelFactor c d+1)*(h+1) := by
    rw [Nat.add_mul,one_mul];omega
  have Z := level_height_arithmetic c d h
  have T := fullPlan_guard_data base C _ oracle P _ _ (c+2*d) E V U Q
  dsimp [d] at N Z T
  exact ⟨fun i=>fitsHeight_mono (by omega) (X i),
    fun k K=>fitsHeight_mono (by omega) (Y k K),fitsHeight_mono (by omega) T⟩

#print axioms fullPlan_height_with_guard
end BurningVerified.Symbolic.Refute.Transport
