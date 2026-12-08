import CramerHeight
open scoped BigOperators
set_option maxHeartbeats 5400000
namespace BurningVerified.Symbolic.Refute.Transport

theorem rationalHeight_abs {h : ℕ} {q : ℚ} (H : rationalHeight h q) : |q|≤((2^h:ℕ):ℚ) := by
  have J : (1:ℚ)≤(q.den:ℚ) := by exact_mod_cast q.den_pos
  have X : q*(q.den:ℚ)=(q.num:ℚ) := by
    nth_rw 1 [← Rat.num_div_den q]
    exact div_mul_cancel₀ _ (by exact_mod_cast q.den_pos.ne')
  have S : |q| * (q.den:ℚ)=|(q.num:ℚ)| := by
    rw [← X,abs_mul,abs_of_nonneg (show 0≤(q.den:ℚ) by positivity)]
  have K : |(q.num:ℚ)|≤((2^h:ℕ):ℚ) := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact_mod_cast H.1
  have D : |q|≤|q| * (q.den:ℚ) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left J (abs_nonneg q)
  exact D.trans (S.le.trans K)

def chartPoints {d : ℕ} (C : AffineBoxUse d) : Fin (d+1)→QVec d :=
  Fin.cons C.origin (fun j=>C.origin+C.generators j)

def chartCommonDen {d : ℕ} (C : AffineBoxUse d) : ℕ :=
  ∏ j : Fin (d+1), vectorDen (chartPoints C j)

theorem chartCommonDen_pos {d : ℕ} (C : AffineBoxUse d) : 0<chartCommonDen C := by
  classical
  unfold chartCommonDen
  induction (Finset.univ : Finset (Fin (d+1))) using Finset.induction_on with
  | empty => simp
  | insert a s H ih =>
    rw [Finset.prod_insert H]
    exact Nat.mul_pos (vectorDen_pos _) ih

theorem chartCommonDen_div {d : ℕ} (C : AffineBoxUse d) (j : Fin (d+1)) (i : Fin d) :
    (chartPoints C j i).den∣chartCommonDen C :=
  (Finset.dvd_prod_of_mem (fun k=>(chartPoints C j k).den) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun l=>vectorDen (chartPoints C l)) (Finset.mem_univ j))

theorem vectorDen_height {d h : ℕ} (p : QVec d) (H : ∀ i,rationalHeight h (p i)) :
    vectorDen p≤2^(h*d) := by
  unfold vectorDen
  have Q : (∏ i,(p i).den)≤∏ _i : Fin d,(2:ℕ)^h := by
    exact Finset.prod_le_prod' (fun i _=> (H i).2)
  simpa [Nat.pow_mul] using Q

theorem chartCommonDen_height {d h : ℕ} (C : AffineBoxUse d)
    (H : ∀ j i,rationalHeight h (chartPoints C j i)) :
    chartCommonDen C≤2^(h*d*(d+1)) := by
  unfold chartCommonDen
  have Q : (∏ j : Fin (d+1),vectorDen (chartPoints C j))≤
      ∏ _j : Fin (d+1),2^(h*d) := by
    exact Finset.prod_le_prod' (fun i _=>vectorDen_height _ (H i))
  simpa [Nat.pow_mul] using Q

def scaledChartPoint {d : ℕ} (C : AffineBoxUse d) (j : Fin (d+1)) (i : Fin d) : ℤ :=
  Planar.scaleQ (chartCommonDen C) (chartPoints C j i)

theorem scaledChartPoint_cast {d : ℕ} (C : AffineBoxUse d) (j : Fin (d+1)) (i : Fin d) :
    (scaledChartPoint C j i:ℚ)=((chartCommonDen C):ℚ)*chartPoints C j i :=
  Planar.scaleQ_exact _ _ (chartCommonDen_div C j i)

theorem scaledChartPoint_height {d h : ℕ} (C : AffineBoxUse d)
    (H : ∀ j i,rationalHeight h (chartPoints C j i)) (j : Fin (d+1)) (i : Fin d) :
    fitsHeight (h*d*(d+1)+h) (scaledChartPoint C j i) := by
  apply abs_cast_bound
  rw [scaledChartPoint_cast,abs_mul,abs_of_nonneg (by positivity : 0≤(chartCommonDen C:ℚ)),Nat.pow_add]
  push_cast
  have P : (chartCommonDen C:ℚ)≤((2^(h*d*(d+1)):ℕ):ℚ) := by exact_mod_cast chartCommonDen_height C H
  have Q := rationalHeight_abs (H j i)
  push_cast at P Q
  exact mul_le_mul P Q (abs_nonneg _) (by positivity)

def integerChart {d : ℕ} (C : AffineBoxUse d) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j=>scaledChartPoint C j.succ i-scaledChartPoint C 0 i

theorem integerChart_cast {d : ℕ} (C : AffineBoxUse d) (i j : Fin d) :
    (integerChart C i j:ℚ)=(chartCommonDen C:ℚ)*C.generators j i := by
  unfold integerChart
  rw [Int.cast_sub,scaledChartPoint_cast,scaledChartPoint_cast]
  change (chartCommonDen C:ℚ)*(C.origin i+C.generators j i)-
    (chartCommonDen C:ℚ)*C.origin i=_
  ring

def chartIntHeight (d h : ℕ) := h*d*(d+1)+h+1

theorem integerChart_height {d h : ℕ} (C : AffineBoxUse d)
    (H : ∀ j i,rationalHeight h (chartPoints C j i)) (i j : Fin d) :
    fitsHeight (chartIntHeight d h) (integerChart C i j) := by
  have J := Int.natAbs_sub_le (scaledChartPoint C j.succ i) (scaledChartPoint C 0 i)
  have A := scaledChartPoint_height C H j.succ i
  have B := scaledChartPoint_height C H 0 i
  unfold fitsHeight at *
  unfold integerChart chartIntHeight
  rw [Nat.pow_succ]
  omega

theorem integerChart_invertible {d : ℕ} (C : AffineBoxUse d)
    (H : checkInverse C.generators C.inverse=true) :
    (integerChart C).det≠0 := by
  let U : Matrix (Fin d) (Fin d) ℚ := fun i j=>C.inverse i j
  let D : ℚ := chartCommonDen C
  have P : 0<D := by dsimp [D];exact_mod_cast chartCommonDen_pos C
  have E : qMatrix (integerChart C) * U = D • (1 : Matrix (Fin d) (Fin d) ℚ) := by
    ext i j
    have K := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp H i (List.mem_finRange i)) j (List.mem_finRange j))
    change (∑ k,(integerChart C i k:ℚ)*C.inverse k j)=D*(if i=j then 1 else 0)
    simp only [integerChart_cast,mul_assoc]
    rw [← Finset.mul_sum,K]
  have A := congrArg Matrix.det E
  rw [Matrix.det_mul,qMatrix_det,Matrix.det_smul,Matrix.det_one,mul_one] at A
  intro Z
  rw [Z,Int.cast_zero,zero_mul] at A
  exact (pow_ne_zero _ P.ne') A.symm

theorem chartInverse_height {d h : ℕ} (C : AffineBoxUse d)
    (S : checkInverse C.generators C.inverse=true)
    (H : ∀ j i,rationalHeight h (chartPoints C j i)) :
    ∀ j i,rationalHeight (determinantHeight d (chartIntHeight d h)) (C.inverse i j) := by
  intro j
  let b : Fin d→ℤ := fun i=>if i=j then (chartCommonDen C:ℤ) else 0
  have B : ∀ i,fitsHeight (chartIntHeight d h) (b i) := by
    intro i
    by_cases I : i=j
    · simp only [b,I,if_true,fitsHeight,Int.natAbs_natCast]
      exact (chartCommonDen_height C H).trans (Nat.pow_le_pow_right (by decide) (by unfold chartIntHeight;omega))
    · simp [b,I,fitsHeight]
  apply cramer_height (integerChart C) b (C.inverse · j) (integerChart_invertible C S) _ (integerChart_height C H) B
  intro i
  have K := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp S i (List.mem_finRange i)) j (List.mem_finRange j))
  simp only [integerChart_cast,mul_assoc]
  rw [← Finset.mul_sum,K]
  by_cases E : i=j <;> simp [E,b]

#print axioms chartInverse_height
end BurningVerified.Symbolic.Refute.Transport
