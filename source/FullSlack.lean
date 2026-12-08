import GraphBound
open scoped BigOperators
set_option maxHeartbeats 5200000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

theorem full_row_slack {d : ℕ} {base : List Row} (W : wellScoped d base)
    (F : SpansFull (d:=d) base) (r : Row) (R : r∈base) (I : ∃ j : Fin d,coeffOf d r.terms j≠0) :
    ∃ x : QVec d,System (extendRat x) base ∧ rationalRow r x<r.rhs := by
  classical
  obtain ⟨o,O,T⟩ := F
  by_contra N
  push Not at N
  have E (x : QVec d) (X : System (extendRat x) base) : rationalRow r x=r.rhs := by
    have S := N x X
    have Q : rationalRow r x≤r.rhs := by
      rw [rationalRow_eq_lin _ (W _ R)]
      exact X _ R
    exact le_antisymm Q S
  have Z : Submodule.span ℚ (displacementSet base o)≤(rationalRow r).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,X,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub,E x X,E o O,sub_self]
  rw [T] at Z
  obtain ⟨j,J⟩ := I
  have A : rationalRow (d:=d) r (Pi.single j 1)=0 := Z (Submodule.mem_top)
  change (∑ i,(coeffOf d r.terms i:ℚ)*((Pi.single j (1:ℚ) : QVec d) i))=0 at A
  have P : (coeffOf d r.terms j:ℚ)=0 := by
    simpa [Pi.single_apply,mul_ite] using A
  exact J (by exact_mod_cast P)

theorem full_strict_point {d : ℕ} {base : List Row} (W : wellScoped d base) (F : SpansFull (d:=d) base) :
    ∃ x : QVec d,System (extendRat x) base ∧
      ∀ i : Fin base.length,(∃ j : Fin d,coeffOf d (base.get i).terms j≠0) →
        rationalRow (base.get i) x<(base.get i).rhs := by
  have F' := F
  obtain ⟨o,O,_⟩ := F'
  obtain ⟨x,X,S⟩ := all_slack_point W o O
  exact ⟨x,X,fun i I=>S i (full_row_slack W F _ (List.get_mem _ _) I)⟩

#print axioms full_strict_point
end BurningVerified.Symbolic.Refute.Transport
