import ChartExists
open scoped BigOperators
set_option maxHeartbeats 5800000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

theorem all_slack_point {d : ℕ} {base : List Row} (W : wellScoped d base)
    (o : QVec d) (O : System (extendRat o) base) :
    ∃ x : QVec d,System (extendRat x) base ∧
      ∀ i : Fin base.length,
        (∃ y : QVec d,System (extendRat y) base ∧ rationalRow (base.get i) y<(base.get i).rhs) →
        rationalRow (base.get i) x<(base.get i).rhs := by
  classical
  let slack (i : Fin base.length) (x : QVec d) : Prop :=
    System (extendRat x) base ∧ rationalRow (base.get i) x<(base.get i).rhs
  let y (i : Fin base.length) : QVec d :=
    if E : ∃ x,slack i x then Classical.choose E else o
  have Y (i : Fin base.length) : System (extendRat (y i)) base := by
    unfold y
    split
    · exact (Classical.choose_spec ‹∃ x,slack i x›).1
    · exact O
  let m : ℚ := (base.length:ℚ)+1
  have M : 0<m := by positivity
  let x := m⁻¹ • (o+∑ i,y i)
  have q (z : QVec d) (Z : System (extendRat z) base) (r : Row) (R : r∈base) :
      rationalRow r z≤r.rhs := by
    rw [rationalRow_eq_lin _ (W _ R)]
    exact Z _ R
  have P (r : Row) : m*rationalRow r x=rationalRow r o+∑ i,rationalRow r (y i) := by
    simp only [x,map_smul,map_add,map_sum,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ M.ne',one_mul]
  have E (r : Row) : (∑ _ : Fin base.length,(r.rhs:ℚ))+(r.rhs:ℚ)=m*(r.rhs:ℚ) := by
    simp [m,add_mul]
  refine ⟨x,?_,?_⟩
  · intro r R
    change lin (extendRat x) r.terms≤_
    rw [← rationalRow_eq_lin _ (W _ R),← mul_le_mul_iff_of_pos_left M,P,← E]
    exact (add_le_add (q o O r R) (Finset.sum_le_sum (fun i _=>q (y i) (Y i) r R))).trans_eq (add_comm _ _)
  · intro i H
    let r := base.get i
    have R : r∈base := List.get_mem _ _
    have T : rationalRow r (y i)<r.rhs := by
      have J : ∃ z,slack i z := H
      unfold y
      rw [dif_pos J]
      exact (Classical.choose_spec J).2
    have L : (∑ j,rationalRow r (y j))<∑ _j : Fin base.length,(r.rhs:ℚ) := by
      exact Finset.sum_lt_sum (fun j _=>q _ (Y j) r R) ⟨i,Finset.mem_univ _,T⟩
    change rationalRow r x<_
    rw [← mul_lt_mul_iff_of_pos_left M,P,← E]
    linarith only [L,q o O r R]

theorem nofull_has_original_tight {d : ℕ} {base : List Row} (W : wellScoped d base)
    (B : BoundedRelaxation ⟨d,base⟩)
    (F : ∃ x : QVec d,System (extendRat x) base)
    (N : ¬SpansFull (d:=d) base) :
    ∃ r∈base,(∃ j : Fin d,coeffOf d r.terms j≠0) ∧
      ∀ x : QVec d,System (extendRat x) base → rationalRow r x=r.rhs := by
  classical
  by_contra A
  push Not at A
  obtain ⟨o,O⟩ := F
  obtain ⟨x,X,S⟩ := all_slack_point W o O
  let L := Submodule.span ℚ (displacementSet base x)
  obtain ⟨f,Nf,K⟩ := L.exists_le_ker_of_lt_top (lt_of_le_of_ne le_top (fun E=>N ⟨x,X,E⟩))
  obtain ⟨v,V⟩ := DFunLike.ne_iff.mp Nf
  have NV : v≠0 := by rintro rfl; simp at V
  have Z (i : Fin base.length) (I : i∈activeIndices base x) : rationalRow (base.get i) v=0 := by
    by_contra C
    have E : ∃ j : Fin d,coeffOf d (base.get i).terms j≠0 := by
      by_contra T
      push Not at T
      apply C
      change (∑ j,(coeffOf d (base.get i).terms j:ℚ)*v j)=0
      simp only [T,Int.cast_zero,zero_mul,Finset.sum_const_zero]
    obtain ⟨z,Z,H⟩ := A _ (List.get_mem _ _) E
    have T : rationalRow (base.get i) z≤(base.get i).rhs := by
      rw [rationalRow_eq_lin _ (W _ (List.get_mem _ i))]
      exact Z _ (List.get_mem _ i)
    have C' := S i ⟨z,Z,lt_of_le_of_ne T H⟩
    have I' : rationalRow (base.get i) x=(base.get i).rhs := by
      simpa only [activeIndices,Finset.mem_filter,Finset.mem_univ,true_and] using I
    exact C'.ne I'
  obtain ⟨t,T,Y,_⟩ := firstActiveHit_data W B x v X NV Z
  have E : f ((x+t•v)-x)=0 := K (Submodule.subset_span ⟨x+t•v,Y,rfl⟩)
  simp only [add_sub_cancel_left,map_smul,smul_eq_mul] at E
  exact V (by simpa using (mul_eq_zero.mp E).resolve_left T.ne')

#print axioms nofull_has_original_tight
end BurningVerified.Symbolic.Refute.Transport
