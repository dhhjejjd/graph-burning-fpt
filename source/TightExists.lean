import ChartExists
open scoped BigOperators
set_option maxHeartbeats 5700000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

theorem qdot_basis_repr {d : ℕ} (a : QVec d→ₗ[ℚ] ℚ) (x : QVec d) :
    a x=qdotN (fun i=>a (Pi.single i 1)) x := by
  classical
  have T : (∑ i : Fin d,x i • Pi.single i (1:ℚ))=x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  nth_rw 1 [← T]
  simp only [map_sum,map_smul,smul_eq_mul,qdotN,mul_comm]

theorem primitiveNormal_scale_rat {n : ℕ} (a : Fin (n+1)→ℤ) (x : QVec (n+1)) :
    qdotN (castNormal a) x=(divisor a:ℚ)*qdotN (castNormal (primitiveNormal a)) x := by
  unfold qdotN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  congr 1
  have E := Int.ediv_mul_cancel (divisor_dvd_coeff a i)
  have Z : (a i:ℚ)=((divisor a:ℕ):ℚ)*((primitiveNormal a i:ℤ):ℚ) := by
    exact_mod_cast (by rw [mul_comm];exact E.symm)
  exact Z

theorem nonfull_checked_tight {n : ℕ} {base : List Row} (W : wellScoped (n+1) base)
    (F : ∃ o : QVec (n+1),System (extendRat o) base)
    (H : ¬SpansFull (d:=n+1) base) :
    ∃ D : TightUse n,∃ P,tightPlan base D=some P := by
  classical
  obtain ⟨o,O⟩ := F
  let L := Submodule.span ℚ (displacementSet base o)
  have R : L<⊤ := lt_of_le_of_ne le_top (fun E=>H ⟨o,O,E⟩)
  obtain ⟨f,N,K⟩ := L.exists_le_ker_of_lt_top R
  let u : QVec (n+1) := fun i=>f (Pi.single i 1)
  let a : Fin (n+1)→ℤ := fun i=>coeffOf (n+1) (boundIntRow u 0).terms i
  have M : 0<(boundDen u 0:ℚ) := by exact_mod_cast boundDen_pos u 0
  have A (i : Fin (n+1)) : (a i:ℚ)=(boundDen u 0:ℚ)*u i := boundInt_coeff u 0 i
  have N' : ∃ i,a i≠0 := by
    by_contra Z
    push Not at Z
    have V (i : Fin (n+1)) : u i=0 := by
      have Q := A i
      rw [Z i,Int.cast_zero] at Q
      exact (mul_eq_zero.mp Q.symm).resolve_left M.ne'
    apply N
    apply LinearMap.ext
    intro x
    change f x=0
    rw [qdot_basis_repr]
    change qdotN u x=0
    simp [qdotN,V]
  have Q (x : QVec (n+1)) :
      qdotN (castNormal a) x = (boundDen u 0:ℚ)*f x := by
    rw [qdot_basis_repr f x]
    unfold qdotN
    simp only [Finset.mul_sum,castNormal,A, u, mul_assoc]
  let b := primitiveNormal a
  let value := qdotN (castNormal b) o
  have Eq (x : QVec (n+1)) (X : System (extendRat x) base) : qdotN (castNormal b) x=value := by
    have E : f (x-o)=0 := K (Submodule.subset_span ⟨x,X,rfl⟩)
    rw [map_sub,sub_eq_zero] at E
    apply mul_left_cancel₀ (show (divisor a:ℚ)≠0 by exact_mod_cast (divisor_pos_of_nonzero a N').ne')
    rw [← primitiveNormal_scale_rat a x]
    unfold value
    rw [← primitiveNormal_scale_rat a o,Q,Q,E]
  obtain ⟨pos,P⟩ := rationalBoundUse_exists base (castNormal b) value W ⟨o,O⟩
    (fun x X=>(Eq x X).le)
  obtain ⟨neg,G⟩ := rationalBoundUse_exists base (-castNormal b) (-value) W ⟨o,O⟩ (fun x X=>by
    rw [qdotN_neg_left,Eq x X])
  let D : TightUse n := ⟨a,value,pos,neg⟩
  have T : divisor b=1 := primitiveNormal_primitive a N'
  refine ⟨D,⟨b,ceilR value,windowCount (ceilR value) value.floor⟩,?_⟩
  dsimp [b] at T P G
  simp [tightPlan,D,b,T,P,G]

#print axioms nonfull_checked_tight
end BurningVerified.Symbolic.Refute.Transport
