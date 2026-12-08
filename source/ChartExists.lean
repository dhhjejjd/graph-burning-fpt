import RatBound
import AffineFull
open scoped BigOperators
set_option maxHeartbeats 5700000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

theorem full_checked_chart {d : ℕ} {base : List Row} (W : wellScoped d base)
    (B : BoundedRelaxation ⟨d,base⟩) (F : SpansFull (d:=d) base) :
    ∃ C : AffineBoxUse d,checkSimplexBox base C=true ∧ ∀ j,ActivePoint base (chartPoints C j) := by
  classical
  obtain ⟨o,p,O,A,P,D,U⟩ := full_active_simplex W B F
  let M := anchoredMatrix o p
  let gen (j : Fin d) : QVec d := p j-o
  let inverse : Fin d→QVec d := (M⁻¹ : Matrix (Fin d) (Fin d) ℚ)
  have V (j : Fin d) : o+gen j=p j := by unfold gen; abel
  have R (j : Fin d) (x : QVec d) :
      qdotN (inverse j) x-qdotN (inverse j) o=(M⁻¹.mulVec (x-o)) j := by
    simp [qdotN, inverse,Matrix.mulVec,dotProduct,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have Sp (j : Fin d) (x : QVec d) (X : System (extendRat x) base) :
      qdotN (inverse j) x≤2+qdotN (inverse j) o := by
    have H := (abs_le.mp (U x X j)).2
    rw [← R] at H
    linarith only [H]
  have Sm (j : Fin d) (x : QVec d) (X : System (extendRat x) base) :
      qdotN (-inverse j) x≤2-qdotN (inverse j) o := by
    have H := (abs_le.mp (U x X j)).1
    rw [← R] at H
    rw [qdotN_neg_left]
    linarith only [H]
  choose pos Pos using fun j=>rationalBoundUse_exists base (inverse j) (2+qdotN (inverse j) o) W ⟨o,O⟩ (Sp j)
  choose neg Neg using fun j=>rationalBoundUse_exists base (-inverse j) (2-qdotN (inverse j) o) W ⟨o,O⟩ (Sm j)
  let C : AffineBoxUse d := ⟨o,gen,inverse,pos,neg⟩
  have I : checkInverse gen inverse=true := by
    simp only [checkInverse,List.all_eq_true,decide_eq_true_eq]
    intro i _ j _
    change (M*M⁻¹) i j=if i=j then 1 else 0
    rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr D),Matrix.one_apply]
  refine ⟨C,?_,?_⟩
  · simp only [checkSimplexBox,checkAffineBox,Bool.and_eq_true,List.all_eq_true,C]
    exact ⟨⟨⟨(scoped_exact _ _).mpr W,⟨I,fun j _=>⟨Pos j,Neg j⟩⟩⟩,
      (checkVertex_exact _ _).mpr O⟩,fun j _=>(checkVertex_exact _ _).mpr (V j ▸ (P j).1)⟩
  · intro j
    refine Fin.cases A (fun k=>?_) j
    change ActivePoint base (o+gen k)
    rw [V]
    exact (P k).2

#print axioms full_checked_chart
end BurningVerified.Symbolic.Refute.Transport
