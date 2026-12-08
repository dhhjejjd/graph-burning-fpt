import ChartVertices
open scoped BigOperators
set_option maxHeartbeats 3400000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

def castNormal {n : ℕ} (a : Fin n→ℤ) : QVec n := fun j=>(a j:ℚ)

theorem castNormal_scale {n : ℕ} (a : Fin (n+1)→ℤ) (x : QVec (n+1)) :
    qdotN (castNormal a) x=(divisor a:ℚ)*qdotN (castNormal (primitiveNormal a)) x := by
  unfold qdotN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have H : a j=(divisor a:ℤ)*primitiveNormal a j := by
    simpa only [form_basis] using divide_form a (Pi.single j 1)
  have X : (a j:ℚ)=(divisor a:ℚ)*(primitiveNormal a j:ℚ) := by exact_mod_cast H
  change (a j:ℚ)*x j=(divisor a:ℚ)*((primitiveNormal a j:ℚ)*x j)
  rw [X,mul_assoc]

def checkAuxDirection {n : ℕ} (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ) (T : ℕ) : Bool :=
  (List.finRange (n+1)).any (fun j=>decide (a j≠0)) &&
    (List.finRange (n+1)).all (fun j=>decide (|qdotN (castNormal a) (C.generators j)|≤(T:ℚ)))

theorem checkAuxDirection_sound {n : ℕ} (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ)
    (T : ℕ) (H : checkAuxDirection C a T=true) :
    divisor (primitiveNormal a)=1 ∧
      ∀ j, |qdotN (castNormal (primitiveNormal a)) (C.generators j)| ≤ (T:ℚ) := by
  have F := Bool.and_eq_true_iff.mp H
  obtain ⟨i,_,I⟩ := List.any_eq_true.mp F.1
  have N : ∃ j,a j≠0 := ⟨i,of_decide_eq_true I⟩
  refine ⟨primitiveNormal_primitive a N,?_⟩
  intro j
  have Q : |qdotN (castNormal a) (C.generators j)| ≤ (T:ℚ) :=
    of_decide_eq_true (List.all_eq_true.mp F.2 j (List.mem_finRange j))
  rw [castNormal_scale,abs_mul,abs_of_nonneg (by positivity : 0≤(divisor a:ℚ))] at Q
  have D : (1:ℚ)≤(divisor a:ℚ) := by exact_mod_cast divisor_pos_of_nonzero a N
  have U : |qdotN (castNormal (primitiveNormal a)) (C.generators j)| ≤
      (divisor a:ℚ)*|qdotN (castNormal (primitiveNormal a)) (C.generators j)| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right D
      (abs_nonneg (qdotN (castNormal (primitiveNormal a)) (C.generators j)))
  exact U.trans Q

def projectionRadius {n : ℕ} (C : AffineBoxUse n) (a : Fin n→ℤ) : ℚ :=
  2*∑ i,|qdotN (castNormal a) (C.generators i)|

def chartRange {n : ℕ} (C : AffineBoxUse n) (a : Fin n→ℤ) : ℚ×ℚ :=
  let center := qdotN (castNormal a) C.origin
  let r := projectionRadius C a
  (center-r,center+r)

theorem projectionRadius_nonneg {n : ℕ} (C : AffineBoxUse n) (a : Fin n→ℤ) :
    0≤projectionRadius C a := by
  unfold projectionRadius
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _=>abs_nonneg _))

theorem chartRange_covers {n : ℕ} (base : List Row) (C : AffineBoxUse n) (a : Fin n→ℤ)
    (H : checkAffineBox base C=true) (v : ℕ→ℚ) (V : System v base) :
    (chartRange C a).1≤lin v (denseTerms a) ∧ lin v (denseTerms a)≤(chartRange C a).2 := by
  obtain ⟨y,Y,E⟩ := checkAffineBox_sound base C H v V
  have U : lin v (denseTerms a)=qdotN (castNormal a) (fun i=>v i.val) := lin_dense _ _
  rw [U,← E,qdotN_chart]
  have R : |∑ i,y i*qdotN (castNormal a) (C.generators i)|≤projectionRadius C a := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold projectionRadius
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Y j) (abs_nonneg _)
  obtain ⟨L,U⟩ := abs_le.mp R
  unfold chartRange
  dsimp only
  exact ⟨by linarith only [L],by linarith only [U]⟩

theorem chartRange_count {n : ℕ} (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ) (T : ℕ)
    (H : checkAuxDirection C a T=true) :
    let l := (chartRange C (primitiveNormal a)).1
    let u := (chartRange C (primitiveNormal a)).2
    windowCount (ceilR l) u.floor≤4*(n+1)*T+1 := by
  let b := primitiveNormal a
  let l := (chartRange C b).1
  let u := (chartRange C b).2
  have K := (checkAuxDirection_sound C a T H).2
  have R : projectionRadius C b≤2*((n+1:ℕ):ℚ)*(T:ℚ) := by
    unfold projectionRadius
    have F : (∑ j,|qdotN (castNormal b) (C.generators j)|)≤∑ _j : Fin (n+1),(T:ℚ) :=
      Finset.sum_le_sum (fun j _=>K j)
    calc
      _ ≤ 2*∑ _j : Fin (n+1),(T:ℚ) := mul_le_mul_of_nonneg_left F (by norm_num)
      _ = _ := by simp;ring
  have Lu : l≤u := by
    unfold l u chartRange
    dsimp only
    linarith only [projectionRadius_nonneg C b]
  have U : u-l<((4*(n+1)*T+1:ℕ):ℚ) := by
    unfold l u chartRange
    dsimp only
    push_cast
    push_cast at R
    linarith only [R]
  exact levels_lt_width l u Lu _ U

theorem interval_tails {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row)
    (l u : ℚ) (L : l≤u)
    (T : ∀ v,System v base → l≤lin v (denseTerms a) ∧ lin v (denseTerms a)≤u) :
    ¬RationalFeasible (low (denseTerms a) (ceilR l-1)::base) ∧
      ¬RationalFeasible (windowEnd a base (ceilR l) (windowCount (ceilR l) u.floor)) := by
  have J : ceilR l-1≤u.floor := (le_floorR_iff _ _).mpr (by
    rw [Int.cast_sub,Int.cast_one]
    exact (ceilR_sandwich _).1.le.trans L)
  have tails (v : ℕ→ℚ) (V : System v base) :
      (ceilR l:ℚ)-1<lin v (denseTerms a) ∧ lin v (denseTerms a)<(u.floor:ℚ)+1 :=
    ⟨(ceilR_sandwich _).1.trans_le (T v V).1,(T v V).2.trans_lt (floorR_sandwich _).2⟩
  constructor
  · rintro ⟨v,V⟩
    have B : System v base := fun r R=>V r (List.mem_cons_of_mem _ R)
    have L := V (low (denseTerms a) (ceilR l-1)) (by simp)
    change lin v (denseTerms a)≤((ceilR l-1:ℤ):ℚ) at L
    rw [Int.cast_sub,Int.cast_one] at L
    exact not_lt_of_ge L (tails v B).1
  · rintro ⟨v,V⟩
    have B : System v base := fun r R=>V r (end_mem a base (ceilR l) _ r R)
    have M := V _ (end_head a base (ceilR l) (windowCount (ceilR l) u.floor))
    rw [windowCount_end _ _ J,before_rat,Int.cast_add,Int.cast_one] at M
    exact not_lt_of_ge M (tails v B).2

#print axioms chartRange_covers
#print axioms chartRange_count
#print axioms interval_tails
end BurningVerified.Symbolic.Refute.Transport
