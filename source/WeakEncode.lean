import WeakFarkas
open scoped BigOperators
set_option maxHeartbeats 5700000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def natUseWeight (i : ℕ) : List Use→ℕ
  | [] => 0
  | u::us => (if u.1=i then u.2 else 0)+natUseWeight i us

theorem natUseWeight_cast (i : ℕ) (us : List Use) : (natUseWeight i us:ℚ)=useWeight i us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    unfold natUseWeight useWeight
    rw [Nat.cast_add,ih]
    split <;> simp_all

theorem dualTest_augmented (d : ℕ) (base : List Row) (target : Row) (us : List Use)
    (C : checkNumbered ⟨d+1,dualTest d base target⟩ (.close us)=true) :
    let k := natUseWeight 0 us
    let l := natUseWeight 1 us
    0<k ∧
      (∑ i : Fin base.length,(natUseWeight (i.val+2) us:ℚ) • augmentedRow d (base.get i)) =
        (k:ℚ) • augmentedRow d target-(l:ℚ) • (-contradictionVector d) := by
  let A := dualTest d base target
  have C' := (Bool.and_eq_true_iff.mp C).2
  change (match combine A us with | none=>false | some r=>closes r)=true at C'
  cases E : combine A us with
  | none => simp [E] at C'
  | some r =>
    have Cl : closes r=true := by simpa [E] using C'
    obtain ⟨Neg,Z⟩ := closes_augmented (d+1) r Cl
    have S := (combine_augmented (d+1) A us r E).trans Z
    have len : A.length=base.length+2 := by simp [A,dualTest]
    let e : Fin (base.length+2) ≃ Fin A.length := finCongr len.symm
    have H : (∑ i : Fin (base.length+2),useWeight (e i).val us • augmentedRow (d+1) (A.get (e i))) =
        (-(r.rhs:ℚ)) • contradictionVector (d+1) := by
      exact (e.sum_comp _).trans S
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at H
    have G₀ : A.get (e 0)=⟨denseTerms (homogeneousNormal d target),-1⟩ := rfl
    have G₁ : A.get (e (Fin.succ 0))=
        ⟨denseTerms (Fin.cons (-1:ℤ) (0:Fin d→ℤ)),0⟩ := rfl
    have G₂ (i : Fin base.length) : A.get (e i.succ.succ)=
        ⟨denseTerms (-homogeneousNormal d (base.get i)),0⟩ := by
      change (_ :: _ :: (base.map _))[i.val.succ.succ] = _
      simp
    have Hv := congrFun H 0
    have P : (natUseWeight 0 us:ℚ)=-(r.rhs:ℚ) := by
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,G₀,G₁,G₂,
        augmentedRow,contradictionVector,Fin.cons_zero,Int.cast_zero,Int.cast_neg,Int.cast_one,
        mul_zero,Finset.sum_const_zero,add_zero,mul_neg,mul_one] at Hv
      change -(useWeight 0 us)= -(-(r.rhs:ℚ)) at Hv
      rw [natUseWeight_cast]
      linarith only [Hv]
    dsimp only
    refine ⟨?_,?_⟩
    · have N : (r.rhs:ℚ)<0 := by exact_mod_cast Neg
      exact_mod_cast (show (0:ℚ)<(natUseWeight 0 us:ℚ) by linarith only [N,P])
    · funext j
      have Q := congrFun H j.succ
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,G₀,G₁,G₂,
        augmentedRow,contradictionVector,Fin.cons_succ,Pi.zero_apply,coeff_dense,
        Pi.neg_apply,Int.cast_neg,mul_zero] at Q
      have X (r : Row) : ((homogeneousNormal d r j):ℚ)=augmentedRow d r j := by
        refine Fin.cases ?_ (fun i=>?_) j <;> rfl
      have Y : ((((Fin.cons (-1:ℤ) (0:Fin d→ℤ)) : Fin (d+1)→ℤ) j):ℚ)=contradictionVector d j := by
        refine Fin.cases ?_ (fun i=>?_) j <;> simp [contradictionVector]
      simp only [X,Y,mul_neg,Finset.sum_neg_distrib] at Q
      have I (i : Fin base.length) : (e i.succ.succ).val=i.val+2 := rfl
      simp only [I] at Q
      change useWeight 0 us * augmentedRow d target j+
        (useWeight 1 us * contradictionVector d j+
        -(∑ i : Fin base.length,useWeight (i.val+2) us*augmentedRow d (base.get i) j))=0 at Q
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.neg_apply,natUseWeight_cast]
      ring_nf at Q ⊢
      linarith only [Q]

theorem integerBoundUse_exists {d : ℕ} (base : List Row) (target : Row)
    (W : wellScoped d base)
    (F : ∃ x : QVec d,System (extendRat x) base)
    (K : ∀ x : QVec d,System (extendRat x) base → rationalRow target x≤target.rhs) :
    ∃ C : BoundUse,checkBoundUse base (fun i : Fin d=>(coeffOf d target.terms i:ℚ)) target.rhs C=true := by
  obtain ⟨us,U⟩ := rational_false_close ⟨d+1,dualTest d base target⟩ (dualTest_scoped _ _ _)
    (dualTest_infeasible base target W F K)
  obtain ⟨P,J⟩ := dualTest_augmented d base target us U
  let w : Fin base.length→ℕ := fun i=>natUseWeight (i.val+2) us
  let n := natUseWeight 0 us
  let C : BoundUse := ⟨n,encodedUses id w⟩
  obtain ⟨r,R,E⟩ := combine_encoded d (rs:=base) id w
  have V : augmentedRow d r=(n:ℚ) • augmentedRow d target-
      (natUseWeight 1 us:ℚ) • (-contradictionVector d) := E.trans J
  have S : scopeCheck d [r]=true := (scoped_exact _ _).mpr
    (fun a A=>by obtain rfl := List.mem_singleton.mp A; exact combine_scope _ _ _ _ W R)
  have H (i : Fin d) : (coeffOf d r.terms i:ℚ)=(n:ℚ)*(coeffOf d target.terms i:ℚ) := by
    have A := congrFun V i.succ
    simpa only [augmentedRow,contradictionVector,Fin.cons_succ,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Pi.neg_apply,Pi.zero_apply,neg_zero,mul_zero,sub_zero] using A
  have B : (r.rhs:ℚ)≤(n:ℚ)*target.rhs := by
    have A := congrFun V 0
    simp only [augmentedRow,contradictionVector,Fin.cons_zero,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Pi.neg_apply,neg_neg,mul_one] at A
    linarith only [A,show (0:ℚ)≤(natUseWeight 1 us:ℚ) by positivity]
  refine ⟨C,?_⟩
  change (match combine base (encodedUses id w) with | none=>false | some r=>_) = true
  rw [R]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨⟨P,S⟩,fun j _=>H j⟩,B⟩

#print axioms integerBoundUse_exists
end BurningVerified.Symbolic.Refute.Transport
