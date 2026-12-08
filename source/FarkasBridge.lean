import ConeSupport
open scoped BigOperators
set_option maxHeartbeats 5000000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def augmentedRow (n : ℕ) (r : Row) : Fin (n+1)→ℚ :=
  Fin.cons (r.rhs:ℚ) (fun i=>(coeffOf n r.terms i:ℚ))

def contradictionVector (n : ℕ) : Fin (n+1)→ℚ :=
  Fin.cons (-1) 0

def useWeight (i : ℕ) : List Use→ℚ
  | [] => 0
  | u::us => (if u.1=i then (u.2:ℚ) else 0)+useWeight i us

theorem useWeight_nonnegative (i : ℕ) (us : List Use) : 0≤useWeight i us := by
  induction us with
  | nil => exact le_rfl
  | cons a us ih =>
    unfold useWeight
    exact add_nonneg (by split <;> positivity) ih

theorem augmentedRow_plusScaled (n k : ℕ) (r s : Row) :
    augmentedRow n (plusScaled k r s)=(k:ℚ) • augmentedRow n r+augmentedRow n s := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [augmentedRow,plusScaled]
  · change (coeff j.val (scale (k:ℤ) r.terms++s.terms):ℚ)=
      (k:ℚ)*(coeff j.val r.terms:ℚ)+(coeff j.val s.terms:ℚ)
    rw [coeff_append,coeff_scale]
    push_cast
    rfl

theorem combine_augmented (n : ℕ) (rs : List Row) (us : List Use) (r : Row)
    (H : combine rs us=some r) :
    ∑ i : Fin rs.length, useWeight i.val us • augmentedRow n (rs.get i)=augmentedRow n r := by
  classical
  induction us generalizing r with
  | nil => cases H; funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [useWeight,augmentedRow,coeffOf,coeff]
  | cons u us ih =>
    obtain ⟨j,k⟩ := u
    cases E : rs[j]? with
    | none => simp [combine,E] at H
    | some a =>
      cases F : combine rs us with
      | none => simp [combine,E,F] at H
      | some b =>
        have P : plusScaled k a b=r := by simpa [combine,E,F] using H
        subst r
        have J : j<rs.length := by
          by_contra! Q
          rw [List.getElem?_eq_none_iff.mpr Q] at E
          contradiction
        let z : Fin rs.length := ⟨j,J⟩
        have Z : rs.get z=a := by
          change rs[j]'J=a
          rw [List.getElem?_eq_getElem J] at E
          exact Option.some.inj E
        rw [augmentedRow_plusScaled,← ih b F]
        simp only [useWeight,add_smul,Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single z]
        · change (if j=j then (k:ℚ) else 0) • augmentedRow n (rs.get z)=(k:ℚ) • augmentedRow n a
          rw [if_pos rfl,Z]
        · intro j' _ Q
          have I : j≠j'.val := fun E=>Q (Fin.ext E.symm)
          simp [I]
        · simp

theorem coeff_dot_delta (i : ℕ) (ts : List (Term ℕ)) :
    coeff i ts=dot (fun j=>if j=i then 1 else 0) ts := by
  simp [coeff,dot,mul_ite]

theorem closes_augmented (n : ℕ) (r : Row) (C : closes r=true) :
    r.rhs<0 ∧ augmentedRow n r=(-(r.rhs:ℚ)) • contradictionVector n := by
  obtain ⟨H,K⟩ := Bool.and_eq_true_iff.mp C
  refine ⟨of_decide_eq_true H,?_⟩
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [augmentedRow,contradictionVector]
  · change (coeffOf n r.terms j:ℚ)= (-(r.rhs:ℚ))*0
    rw [mul_zero]
    unfold coeffOf
    rw [coeff_dot_delta,← dot_normalize]
    rw [dot_zero_coeff _ _ (fun t T=>of_decide_eq_true (List.all_eq_true.mp K t T))]
    simp

theorem checked_close_yields_cone (A : Numbered) (us : List Use) (C : checkNumbered A (.close us)=true) :
    ∃ s x,PositiveSpan (fun i : Fin A.rows.length=>augmentedRow A.width (A.rows.get i))
      (contradictionVector A.width) s x := by
  classical
  have H := (Bool.and_eq_true_iff.mp C).2
  change (match combine A.rows us with | none=>false | some r=>closes r)=true at H
  cases E : combine A.rows us with
  | none => simp [E] at H
  | some r =>
    have Cl : closes r=true := by simpa [E] using H
    obtain ⟨R,Q⟩ := closes_augmented A.width r Cl
    let c : ℚ := -(r.rhs:ℚ)
    have P : 0<c := by unfold c;exact neg_pos.mpr (by exact_mod_cast R)
    let x := fun i : Fin A.rows.length=> c⁻¹*useWeight i.val us
    let s := Finset.univ.filter (fun i=>0<x i)
    have Non (i : Fin A.rows.length) : 0≤x i := mul_nonneg (inv_nonneg.mpr P.le) (useWeight_nonnegative _ _)
    refine ⟨s,x,fun i I=>(Finset.mem_filter.mp I).2,?_⟩
    have Z : ∑ i ∈ s,x i • augmentedRow A.width (A.rows.get i)=
        ∑ i : Fin A.rows.length,x i • augmentedRow A.width (A.rows.get i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ I
      have B : ¬0<x i := fun K=>I (Finset.mem_filter.mpr ⟨Finset.mem_univ _,K⟩)
      rw [le_antisymm (le_of_not_gt B) (Non i),zero_smul]
    rw [Z]
    dsimp [x]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum]
    change c⁻¹ • (∑ i : Fin A.rows.length,useWeight i.val us • augmentedRow A.width (A.rows.get i))=_
    rw [combine_augmented _ _ _ _ E,Q]
    change c⁻¹ • (c • contradictionVector A.width)=_
    rw [← mul_smul,inv_mul_cancel₀ P.ne',one_smul]

theorem rational_false_sparse_cone (A : Numbered) (W : wellScoped A.width A.rows)
    (N : ¬RationalFeasible A.rows) :
    ∃ (s : Finset (Fin A.rows.length)) (x : Fin A.rows.length→ℚ),s.card≤A.width+1 ∧
      PositiveSpan (fun i : Fin A.rows.length=>augmentedRow A.width (A.rows.get i))
        (contradictionVector A.width) s x ∧
      LinearIndependent ℚ (fun i : s=>augmentedRow A.width (A.rows.get i.val)) := by
  obtain ⟨us,U⟩ := rational_false_close A W N
  exact exists_posSpan_sparse _ _ (checked_close_yields_cone A us U)

#print axioms rational_false_sparse_cone
end BurningVerified.Symbolic.Refute.Transport
