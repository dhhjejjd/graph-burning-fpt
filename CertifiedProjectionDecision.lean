import IntegerProjectionDecision
import RelaxationDecision
import ChartWindow

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

inductive ProjectionCertificate where
  | rationalEmpty (cert : Proof)
  | integerEmpty (splitAt : ℤ) (cert : Proof)
  | levels (lo hi : ℤ)
  | invalid

def certifiedProjection (A : Numbered) (a : Fin A.width → ℤ) : ProjectionCertificate :=
  let u := castNormal a
  match findActiveRange A.rows u with
  | none =>
      match findClosure A with
      | some p => .rationalEmpty (.close p)
      | none => .invalid
  | some (lo,hi) =>
      match integerSlice (qdotN u lo.x) (qdotN u hi.x) with
      | some (l,r) => .levels l r
      | none =>
          let bound := ⌊qdotN u hi.x⌋
          match proposeSplit A (denseTerms a) bound with
          | some p => .integerEmpty bound p
          | none => .invalid

private theorem rescope (d : ℕ) (v : ℕ→ℚ) (ts : List (Term ℕ))
    (W : ∀ t∈ts,t.1<d) :
    lin (extendRat (fun i : Fin d => v i.val)) ts=lin v ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have s := W t (by simp)
    have T := extendRat_fin (fun i : Fin d => v i.val) ⟨t.1,s⟩
    change (t.2:ℚ)*extendRat (fun i : Fin d=>v i.val) t.1+
      lin (extendRat (fun i : Fin d=>v i.val)) ts =
      (t.2:ℚ)*v t.1+lin v ts
    rw [T,ih (fun u U => W u (List.mem_cons_of_mem _ U))]

theorem certifiedProjection_exact (A : Numbered) (a : Fin A.width→ℤ)
    (W : wellScoped A.width A.rows) (B : BoundedRelaxation A) :
    match certifiedProjection A a with
    | .rationalEmpty cert => checkNumbered A cert=true ∧ ¬ RationalFeasible A.rows
    | .integerEmpty _ cert => checkNumbered A cert=true ∧ RationalFeasible A.rows ∧
        ¬ ∃ (z : ℤ) (x : QVec A.width), System (extendRat x) A.rows ∧
          qdotN (castNormal a) x=(z:ℚ)
    | .levels l r => ∀ z : ℤ, (∃ x, findActiveSlice A.rows (castNormal a) (z:ℚ)=some x) ↔ l≤z ∧ z≤r
    | .invalid => False := by
  classical
  let u := castNormal a
  cases E : findActiveRange A.rows u with
  | none =>
    have NF : ¬ RationalFeasible A.rows :=
      fun x => ((findActiveRange_none_iff u W B).mp E) ((finite_rational_feasible A W).mp x)
    cases EY : findClosure A with
    | none => exact (NF ((findClosure_exact A W).mp EY)).elim
    | some y =>
      have E' : findActiveRange A.rows (castNormal a)=none := E
      simpa only [certifiedProjection,E',EY] using
        And.intro (findClosure_sound A y EY).1 NF
  | some lr =>
    obtain ⟨lo,hi⟩ := lr
    have E' : findActiveRange A.rows (castNormal a)=some (lo,hi) := E
    cases J : integerSlice (qdotN u lo.x) (qdotN u hi.x) with
    | some lr =>
      obtain ⟨l,r⟩ := lr
      have J' : integerSlice (qdotN (castNormal a) lo.x) (qdotN (castNormal a) hi.x)=some (l,r) := J
      have eq : integerProjectionDecision A.rows u=some (some (l,r)) := by
        simp [integerProjectionDecision,E,J]
      simpa only [certifiedProjection,E',J'] using
        (fun z => projectionDecision_interval u W B eq z)
    | none =>
      have J' : integerSlice (qdotN (castNormal a) lo.x) (qdotN (castNormal a) hi.x)=none := J
      have eq : integerProjectionDecision A.rows u=some none := by
        simp [integerProjectionDecision,E,J]
      obtain ⟨feas,noLevel⟩ := (projectionDecision_some_none_iff u W B).mp eq
      have bounds (v : ℕ→ℚ) (V : System v A.rows) :
          qdotN u lo.x ≤ lin v (denseTerms a) ∧ lin v (denseTerms a) ≤ qdotN u hi.x := by
        apply (findActiveRange_interval u W B lo hi E _).mp
        refine ⟨fun i => v i.val, ?_, (lin_dense a v).symm⟩
        intro r hr
        unfold Holds
        rw [rescope _ _ _ (W r hr)]
        exact V r hr
      obtain ⟨cert,C⟩ := split_of_integer_slice_none A (denseTerms a) _ _ W
        (dense_scope a) bounds J
      have C' : proposeSplit A (denseTerms a) ⌊qdotN (castNormal a) hi.x⌋=some cert := C
      simpa only [certifiedProjection,E',J',C'] using
        And.intro (proposeSplit_sound A (denseTerms a) _ cert C)
          (And.intro ((finite_rational_feasible A W).mpr feas) noLevel)

end BurningVerified.Symbolic.Refute.Transport
#print axioms BurningVerified.Symbolic.Refute.Transport.certifiedProjection_exact
