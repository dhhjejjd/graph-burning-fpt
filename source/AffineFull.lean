import ChartMax
open scoped BigOperators
set_option maxHeartbeats 5600000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def displacementSet {d : ℕ} (base : List Row) (o : QVec d) : Set (QVec d) :=
  {v | ∃ x : QVec d,System (extendRat x) base ∧ x-o=v}

def SpansFull {d : ℕ} (base : List Row) : Prop :=
  ∃ o : QVec d,System (extendRat o) base ∧ Submodule.span ℚ (displacementSet base o)=⊤

theorem full_change_origin {d : ℕ} (base : List Row) (x o : QVec d)
    (F : System (extendRat x) base) (_G : System (extendRat o) base)
    (U : Submodule.span ℚ (displacementSet base x)=⊤) :
    Submodule.span ℚ (displacementSet base o)=⊤ := by
  apply top_le_iff.mp
  rw [← U]
  apply Submodule.span_le.mpr
  rintro v ⟨y,Y,rfl⟩
  have H : y-x=(y-o)-(x-o) := by
    abel
  rw [H]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨y,Y,rfl⟩) (Submodule.subset_span ⟨x,F,rfl⟩)

theorem det_for_full_origin {d : ℕ} (base : List Row) (o : QVec d)
    (U : Submodule.span ℚ (displacementSet base o)=⊤) :
    ∃ p : Fin d→QVec d,(∀ i,System (extendRat (p i)) base) ∧ (anchoredMatrix o p).det≠0 := by
  classical
  obtain ⟨s,S,Sp,I⟩ := exists_linearIndependent ℚ (displacementSet base o)
  let _ : Finite s := I.finite
  let _ : Fintype s := Fintype.ofFinite s
  have Z : (Set.range (fun i : s=>i.val))=s := by ext; simp
  let B := Module.Basis.mk I (by rw [Z,Sp,U])
  have K : Fintype.card s=d := by
    simpa [Module.finrank_fintype_fun_eq_card] using (Module.finrank_eq_card_basis B).symm
  let eq := (Fintype.equivFinOfCardEq K).symm
  let p (i : Fin d) := Classical.choose (S (eq i).prop)
  have P i : System (extendRat (p i)) base ∧ p i-o=(eq i).val := Classical.choose_spec (S (eq i).prop)
  refine ⟨p,fun i=>(P i).1,?_⟩
  have J := I.comp eq eq.injective
  have Inj : Function.Injective (anchoredMatrix o p).mulVec := by
    intro v w E
    have G : (∑ j,(v-w) j • (fun k=>anchoredMatrix o p k j))=0 := by
      funext i
      have D := congrFun E i
      simp only [Matrix.mulVec,dotProduct] at D
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.zero_apply,
        sub_mul,Finset.sum_sub_distrib]
      simpa only [mul_comm] using sub_eq_zero.mpr D
    have F (j : Fin d) : (fun k=>anchoredMatrix o p k j)=(eq j).val := (P j).2
    simp only [F] at G
    have V := Fintype.linearIndependent_iff.mp J _ G
    exact sub_eq_zero.mp (funext V)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp Inj))

theorem full_active_simplex {d : ℕ} {base : List Row} (W : wellScoped d base)
    (B : BoundedRelaxation ⟨d,base⟩) (F : SpansFull (d:=d) base) :
    ∃ o p,System (extendRat o) base ∧ ActivePoint base o ∧
      (∀ j,System (extendRat (p j)) base ∧ ActivePoint base (p j)) ∧
      (anchoredMatrix o p).det≠0 ∧ ∀ x,System (extendRat x) base →
        ∀ j : Fin d,|((anchoredMatrix o p)⁻¹.mulVec (x-o)) j|≤1 := by
  obtain ⟨x,X,U⟩ := F
  obtain ⟨o,O,A⟩ := bounded_has_activePoint W B ⟨x,X⟩
  obtain ⟨q,Q,D⟩ := det_for_full_origin base o (full_change_origin base x o X O U)
  obtain ⟨p,P,M⟩ := exists_anchored_max o W B O
  have N : (anchoredMatrix o p).det≠0 := by
    intro Z
    have V := (abs_pos.mpr D).trans_le (M q Q)
    rw [Z,abs_zero] at V
    exact (lt_irrefl _ ) V
  exact ⟨o,p,O,A,P,N,fun x X j=>max_anchored_replacement o p (fun i=>(P i).1) N M x X j⟩

#print axioms full_active_simplex
end BurningVerified.Symbolic.Refute.Transport
