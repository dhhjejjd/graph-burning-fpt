import ActualPlanHeight
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
open scoped BigOperators
set_option maxHeartbeats 4500000
namespace BurningVerified.Symbolic.Refute.Transport

def rationalHeight (h : ℕ) (q : ℚ) : Prop := q.num.natAbs≤2^h ∧ q.den≤2^h

theorem rationalHeight_from_ratio (h : ℕ) (q : ℚ) (p r : ℤ)
    (R : r≠0) (E : q=(p:ℚ)/(r:ℚ)) (H : fitsHeight h p) (J : fitsHeight h r) :
    rationalHeight h q := by
  have Z : q=Rat.divInt p r := E.trans (Rat.divInt_eq_div _ _).symm
  obtain ⟨k,P,D⟩ := Rat.num_den_mk R Z
  have K : k≠0 := by
    intro X
    apply R
    simp [D,X]
  have Pos : 0<k.natAbs := Int.natAbs_pos.mpr K
  have A := congrArg Int.natAbs P
  have B := congrArg Int.natAbs D
  rw [Int.natAbs_mul] at A
  rw [Int.natAbs_mul,Int.natAbs_natCast] at B
  exact ⟨(Nat.le_mul_of_pos_left _ Pos).trans (A.symm.le.trans H),
    (Nat.le_mul_of_pos_left _ Pos).trans (B.symm.le.trans J)⟩

def determinantHeight (n h : ℕ) := n*(n+h)

theorem intDet_height {n h : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (H : ∀ i j,fitsHeight h (M i j)) : fitsHeight (determinantHeight n h) M.det := by
  have C : ((AbsoluteValue.abs : AbsoluteValue ℤ ℤ) M.det)≤
      (Fintype.card (Fin n)).factorial • ((2^h:ℕ):ℤ)^(Fintype.card (Fin n)) :=
    Matrix.det_le (abv:=AbsoluteValue.abs) (fun i j=>
      show |M i j|≤((2^h:ℕ):ℤ) by rw [Int.abs_eq_natAbs];exact_mod_cast H i j)
  change |M.det|≤_ at C
  rw [Int.abs_eq_natAbs,Fintype.card_fin,nsmul_eq_mul] at C
  have D : M.det.natAbs≤n.factorial*(2^h)^n := by exact_mod_cast C
  have S : n≤(2:ℕ)^n := (Nat.le_succ _).trans (pow2_covers_succ _)
  have P : n.factorial≤(2^n)^n :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left S n)
  apply D.trans
  apply (Nat.mul_le_mul_right _ P).trans_eq
  unfold determinantHeight
  rw [Nat.mul_add,Nat.pow_add,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm n h]

def qMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  M.map (Int.castRingHom ℚ)

theorem qMatrix_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (qMatrix M).det=(M.det:ℚ) := ((Int.castRingHom ℚ).map_det M).symm

theorem qMatrix_updateCol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (b : Fin n→ℤ) (i : Fin n) :
    (qMatrix M).updateCol i (fun j=>(b j:ℚ))=qMatrix (M.updateCol i b) := by
  ext r c
  by_cases E : c=i <;> simp [qMatrix,Matrix.updateCol,E]

theorem cramer_ratio {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (b : Fin n→ℤ)
    (x : Fin n→ℚ) (D : M.det≠0)
    (S : ∀ i, (∑ j,((M i j:ℤ):ℚ)*x j)=(b i:ℚ)) (j : Fin n) :
    x j=((M.updateCol j b).det:ℚ)/(M.det:ℚ) := by
  let N := M.updateCol j b
  have Z : (qMatrix M).updateCol j (fun k=>∑ i,x i • qMatrix M k i)=qMatrix N := by
    have F : (fun k=>∑ i,x i • qMatrix M k i)=(fun k=>(b k:ℚ)) := by
      funext k
      simp only [smul_eq_mul]
      change (∑ i,x i*(M k i:ℚ))=(b k:ℚ)
      simpa only [mul_comm] using S k
    rw [F,qMatrix_updateCol]
  have E := Matrix.det_updateCol_sum (qMatrix M) j x
  rw [Z,qMatrix_det,qMatrix_det,smul_eq_mul] at E
  exact (eq_div_iff (by exact_mod_cast D)).mpr E.symm

/-- The determinant bound applies to any independent set of integer
    active rows. It bounds actual reduced rational coordinates, rather
    than an unnormalized fraction supplied by an oracle. -/
theorem cramer_height {n h : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (b : Fin n→ℤ)
    (x : Fin n→ℚ)
    (D : M.det≠0)
    (S : ∀ i, (∑ j,((M i j:ℤ):ℚ)*x j)=(b i:ℚ))
    (A : ∀ i j,fitsHeight h (M i j)) (B : ∀ i,fitsHeight h (b i)) :
    ∀ j,rationalHeight (determinantHeight n h) (x j) := by
  intro j
  let N := M.updateCol j b
  have Q : x j=(N.det:ℚ)/(M.det:ℚ) := cramer_ratio M b x D S j
  refine rationalHeight_from_ratio _ _ _ _ D Q (intDet_height N ?_) (intDet_height M A)
  intro i k
  by_cases F : k=j <;> simp [N,Matrix.updateCol,F,A,B]

#print axioms intDet_height
#print axioms cramer_height
end BurningVerified.Symbolic.Refute.Transport
