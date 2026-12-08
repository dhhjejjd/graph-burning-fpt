import ActiveMove
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
open scoped BigOperators
set_option maxHeartbeats 5300000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

noncomputable def activeIndices {d : ℕ} (base : List Row) (x : QVec d) : Finset (Fin base.length) :=
  Finset.univ.filter (fun i=>rationalRow (base.get i) x=(base.get i).rhs)

theorem active_kernel_zero {d : ℕ} {base : List Row} (W : wellScoped d base)
    (B : BoundedRelaxation ⟨d,base⟩) (R : ∃ x : QVec d, System (extendRat x) base) :
    ∃ x : QVec d,System (extendRat x) base ∧
      ∀ v : QVec d,(∀ i∈activeIndices base x,rationalRow (base.get i) v=0)→v=0 := by
  classical
  let P (m : ℕ) := ∃ x : QVec d,System (extendRat x) base ∧ base.length-(activeIndices base x).card=m
  have E : ∃ m,P m := by
    obtain ⟨x,F⟩ := R
    exact ⟨_,x,F,rfl⟩
  obtain ⟨x,F,J⟩ := Nat.find_spec E
  refine ⟨x,F,fun v V=>?_⟩
  by_contra N
  obtain ⟨y,Y,H,j,A,C⟩ := bounded_active_step W B x v F N (fun i I=>V i (by simpa only [activeIndices,Finset.mem_filter,Finset.mem_univ,true_and] using I))
  have S : activeIndices base x ⊆ activeIndices base y := by
    intro i I
    simp only [activeIndices,Finset.mem_filter,Finset.mem_univ,true_and] at I ⊢
    exact H i I
  have T : activeIndices base x ⊂ activeIndices base y := (Finset.ssubset_iff_of_subset S).mpr
    ⟨j,by simpa only [activeIndices,Finset.mem_filter,Finset.mem_univ,true_and] using C,by simpa only [activeIndices,Finset.mem_filter,Finset.mem_univ,true_and] using A.ne⟩
  have L := Finset.card_lt_card T
  have U : (activeIndices base y).card≤base.length := by
    simpa using Finset.card_le_univ (activeIndices base y)
  have Q := Nat.find_min' E (show P (base.length-(activeIndices base y).card) from ⟨y,Y,rfl⟩)
  omega

def rowVector {d : ℕ} (r : Row) : QVec d := fun j=>(coeffOf d r.terms j:ℚ)
def rowDot {d : ℕ} (v : QVec d) : QVec d →ₗ[ℚ] ℚ where
  toFun a := ∑ j,a j*v j
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    simp only [mul_assoc]

theorem active_selection_of_kernel {d : ℕ} (base : List Row) (x : QVec d)
    (W : wellScoped d base)
    (K : ∀ v : QVec d,(∀ i∈activeIndices base x,rationalRow (base.get i) v=0)→v=0) :
    ActivePoint base x := by
  classical
  let t := (fun i : ↑(activeIndices base x)=>rowVector (base.get i.val) : ↑(activeIndices base x)→QVec d)
  obtain ⟨s,S,Span,I⟩ := exists_linearIndependent ℚ (Set.range t)
  let _ : Fintype s := ((Set.finite_range t).subset S).fintype
  let L : QVec d →ₗ[ℚ] (s→ℚ) :=
    LinearMap.pi (fun k : s=> rationalRow (base.get (Classical.choose (S k.prop)).val))
  let j : s→↑(activeIndices base x) := fun k=>Classical.choose (S k.prop)
  have E (k : s) : t (j k)=k.val := Classical.choose_spec (S k.prop)
  have Z (v : QVec d) (H : ∀ k : s,rowDot v k.val=0) : v=0 := by
    apply K v
    intro i U
    change rowDot v (rowVector (base.get i))=0
    have F : rowVector (base.get i)∈Submodule.span ℚ s := by
      rw [Span]
      exact Submodule.subset_span ⟨⟨i,U⟩,rfl⟩
    exact Submodule.span_induction
      (p:=fun a _=>rowDot v a=0) (fun a J=>H ⟨a,J⟩) (map_zero _)
      (fun a b _ _ U V=>by simp [U,V])
      (fun c a _ U=>by simp [U]) F
  have Inj : Function.Injective L := by
    intro v w H
    have J : v-w=0 := by
      apply Z
      intro k
      rw [← E k]
      have Q := congrFun H k
      change rowDot v (t (j k))=rowDot w (t (j k)) at Q
      simp only [rowDot,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] at Q ⊢
      linarith only [Q]
    exact sub_eq_zero.mp J
  have Lower : d≤Fintype.card s := by
    simpa [Module.finrank_fintype_fun_eq_card] using L.finrank_le_finrank_of_injective Inj
  have Upper : Fintype.card s≤d := by
    simpa [Module.finrank_fintype_fun_eq_card] using I.fintype_card_le_finrank
  let eq := (Fintype.equivFinOfCardEq (le_antisymm Upper Lower)).symm
  let sel : Fin d→Fin base.length := fun k=>(j (eq k)).val
  refine ⟨sel,?_,?_⟩
  · have M : Function.Injective (qMatrix (activeMat sel)).mulVec := by
      intro v w H
      apply Inj
      funext k
      have A := congrFun H (eq.symm k)
      have F : sel (eq.symm k)=(j k).val := by simp [sel]
      change (∑ u,(coeffOf d (base.get (sel (eq.symm k))).terms u:ℚ)*v u)=
        ∑ u,(coeffOf d (base.get (sel (eq.symm k))).terms u:ℚ)*w u at A
      rw [F] at A
      exact A
    have U := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp M)
    rw [qMatrix_det] at U
    intro H
    simp [H] at U
  · intro k
    have H := (j (eq k)).prop
    change sel k∈activeIndices base x at H
    simp only [activeIndices,Finset.mem_filter,Finset.mem_univ,true_and] at H
    rw [rationalRow_eq_lin _ (W _ (List.get_mem _ _))] at H
    exact ⟨le_of_eq H,H⟩

theorem bounded_has_activePoint {d : ℕ} {base : List Row} (W : wellScoped d base)
    (B : BoundedRelaxation ⟨d,base⟩) (R : ∃ x : QVec d, System (extendRat x) base) :
    ∃ x : QVec d,System (extendRat x) base ∧ ActivePoint base x := by
  obtain ⟨x,F,K⟩ := active_kernel_zero W B R
  exact ⟨x,F,active_selection_of_kernel base x W K⟩

#print axioms bounded_has_activePoint
end BurningVerified.Symbolic.Refute.Transport
