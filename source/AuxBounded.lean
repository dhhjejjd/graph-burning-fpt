import AuxFind
open scoped BigOperators
set_option maxHeartbeats 3900000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

theorem checkInverse_dual {n : ℕ} (a : QVec n) (V U : Fin n→QVec n)
    (H : checkInverse V U=true) (i : Fin n) :
    a i=∑ j, U j i*qdotN a (V j) := by
  have M (i j : Fin n) : (∑ k,V k i*U k j)=(if i=j then 1 else 0) :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp H i (List.mem_finRange i)) j (List.mem_finRange j))
  symm
  calc
    _ = ∑ k, a k * (∑ j,V j k*U j i) := by
      unfold qdotN
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by simp [M,mul_ite,Finset.sum_ite_eq']

def auxGlobalBound {n : ℕ} (C : AffineBoxUse n) (T : ℕ) : ℚ :=
  (T:ℚ)*∑ i,∑ j,|C.inverse j i|

theorem auxMatrix_bounded {n : ℕ} (C : AffineBoxUse n) (T : ℕ)
    (i : Fin n) (positive : Bool) (H : checkInverse C.generators C.inverse=true) :
    BoundedRelaxation (auxMatrix C T i positive) := by
  have S (k : Fin n) : 0≤∑ j,|C.inverse j k| := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have T0 : 0≤(T:ℚ) := by positivity
  refine ⟨auxGlobalBound C T,mul_nonneg T0 (Finset.sum_nonneg fun k _=>S k),?_⟩
  intro v V j J
  let a : QVec n := fun i=>v i.val
  let k : Fin n := ⟨j,J⟩
  have B := (auxMatrix_rational_exact C T i positive v).mp V
  change |a k|≤_
  rw [checkInverse_dual a _ _ H k,auxGlobalBound]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have Q : (∑ r, |C.inverse r k*qdotN a (C.generators r)|)≤(T:ℚ)*∑ r,|C.inverse r k| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [abs_mul,mul_comm (T:ℚ)]
    exact mul_le_mul_of_nonneg_left (B.2 r) (abs_nonneg _)
  exact Q.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _=>S j) (Finset.mem_univ k)) T0)

#print axioms auxMatrix_bounded
end BurningVerified.Symbolic.Refute.Transport
