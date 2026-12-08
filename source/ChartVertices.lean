import AffineBoundCheck
open scoped BigOperators
set_option maxHeartbeats 3200000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def extendRat {n : ℕ} (x : QVec n) (i : ℕ) : ℚ :=
  if H : i<n then x ⟨i,H⟩ else 0

theorem extendRat_fin {n : ℕ} (x : QVec n) (i : Fin n) : extendRat x i.val=x i := by
  simp [extendRat,i.isLt]

def checkVertex {n : ℕ} (base : List Row) (x : QVec n) : Bool :=
  base.all (fun r=>decide (lin (extendRat x) r.terms ≤ (r.rhs:ℚ)))

theorem checkVertex_exact {n : ℕ} (base : List Row) (x : QVec n) :
    checkVertex base x=true ↔ System (extendRat x) base := by
  simp [checkVertex,System,Holds]

def checkSimplexBox {n : ℕ} (base : List Row) (C : AffineBoxUse n) : Bool :=
  scopeCheck n base && checkAffineBox base C && checkVertex base C.origin &&
    (List.finRange n).all (fun j=>checkVertex base (C.origin+C.generators j))

theorem checked_vertex_origin {n : ℕ} (base : List Row) (C : AffineBoxUse n)
    (H : checkSimplexBox base C=true) : RationalFeasible base := by
  simp only [checkSimplexBox,Bool.and_eq_true] at H
  exact ⟨extendRat C.origin,(checkVertex_exact _ _).mp H.1.2⟩

theorem qdotN_add {n : ℕ} (a x y : QVec n) :
    qdotN a (x+y)=qdotN a x+qdotN a y := by
  simp [qdotN,mul_add,Finset.sum_add_distrib]

/-- A true prime-direction width bound supplies a feasible auxiliary box direction.
    This uses feasibility of all the listed vertices, not merely the enclosure. -/
theorem width_to_aux {n : ℕ} (base : List Row) (C : AffineBoxUse n)
    (H : checkSimplexBox base C=true) (a : QVec n) (T : ℚ)
    (W : ∀ v w : ℕ→ℚ, System v base → System w base →
      |qdotN a (fun i=>v i.val)-qdotN a (fun i=>w i.val)|≤T) :
    ∀ j, |qdotN a (C.generators j)|≤T := by
  simp only [checkSimplexBox,Bool.and_eq_true] at H
  intro j
  have G := (checkVertex_exact _ _).mp (List.all_eq_true.mp H.2 j (List.mem_finRange j))
  have O := (checkVertex_exact _ _).mp H.1.2
  have A := W _ _ G O
  simpa only [extendRat_fin,qdotN_add,add_sub_cancel_left] using A

def chartGlobalBound {n : ℕ} (C : AffineBoxUse n) : ℚ :=
  ∑ i, (|C.origin i|+2*∑ j,|C.generators j i|)

theorem checked_bound_relaxation {n : ℕ} (base : List Row) (C : AffineBoxUse n)
    (H : checkAffineBox base C=true) : BoundedRelaxation ⟨n,base⟩ := by
  have A (i : Fin n) : 0≤|C.origin i|+2*∑ j,|C.generators j i| :=
    add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _=>abs_nonneg _)))
  refine ⟨chartGlobalBound C,Finset.sum_nonneg (fun i _=>A i),?_⟩
  intro v V j J
  obtain ⟨y,Y,E⟩ := checkAffineBox_sound base C H v V
  let i : Fin n := ⟨j,J⟩
  have U := congrFun E i
  change C.origin i+(∑ l,y l*C.generators l i)=v j at U
  rw [← U]
  refine (abs_add_le _ _).trans ?_
  have X : |∑ l,y l*C.generators l i|≤2*∑ l,|C.generators l i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Y l) (abs_nonneg _)
  exact (add_le_add le_rfl X).trans
    (Finset.single_le_sum (fun l _=>A l) (Finset.mem_univ i))

#print axioms width_to_aux
#print axioms checked_bound_relaxation
end BurningVerified.Symbolic.Refute.Transport
