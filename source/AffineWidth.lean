import ActualWidth
open scoped BigOperators
set_option maxHeartbeats 2300000
namespace BurningVerified.Symbolic.Refute.Transport

abbrev QVec (n : Nat) := Fin n → ℚ

def qdotN {n : Nat} (a x : QVec n) : ℚ := ∑ i,a i*x i

def qchart {n : Nat} (o : QVec n) (v : Fin n → QVec n) (y : QVec n) : QVec n :=
  fun i => o i+∑ j,y j*v j i

theorem qdotN_chart {n : Nat} (a o : QVec n) (v : Fin n → QVec n) (y : QVec n) :
    qdotN a (qchart o v y)=qdotN a o+∑ j,y j*qdotN a (v j) := by
  unfold qdotN qchart
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem chart_width_bound {n : Nat} (a o : QVec n) (V : Fin n → QVec n)
    (y z : QVec n) (T : ℚ)
    (Y : ∀ i,|y i|≤2) (Z : ∀ i,|z i|≤2)
    (D : ∀ i,|qdotN a (V i)|≤T) :
    |qdotN a (qchart o V y)-qdotN a (qchart o V z)|≤4*(n:ℚ)*T := by
  rw [qdotN_chart,qdotN_chart]
  have E : (qdotN a o+∑ j,y j*qdotN a (V j))-(qdotN a o+∑ j,z j*qdotN a (V j))=
      ∑ j,(y j-z j)*qdotN a (V j) := by
    simp [sub_mul,Finset.sum_sub_distrib]
  rw [E]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n,4*T := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have A : |y j-z j|≤4 := by
        have R := abs_sub (y j) (z j)
        linarith only [R,Y j,Z j]
      exact mul_le_mul A (D j) (abs_nonneg _) (by norm_num)
    _ = _ := by simp; ring

#print axioms chart_width_bound
end BurningVerified.Symbolic.Refute.Transport
