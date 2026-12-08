import AdaptiveNormal
set_option maxHeartbeats 1600000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

/-- Close rationally infeasible systems before scoring directions.
    This does not change the adaptive proof on any rationally feasible input. -/
def fastAdaptiveProof (A : Numbered) : Option Proof :=
  if scopeCheck A.width A.rows then
    (completeProducer A).orElse (fun _=>adaptiveProof A)
  else none

theorem fastAdaptiveProof_sound (A : Numbered) (p : Proof) (H : fastAdaptiveProof A=some p) :
    checkNumbered A p=true := by
  unfold fastAdaptiveProof at H
  split at H
  · rename_i S
    cases E : completeProducer A with
    | none => exact adaptiveProof_sound A p (by simpa [E] using H)
    | some q =>
      have K : q=p := by simpa [E] using H
      subst p
      exact completeProducer_sound A ((scoped_exact _ _).mp S) q E
  · contradiction

theorem fastAdaptiveProof_feasible_eq (A : Numbered) (W : wellScoped A.width A.rows)
    (F : RationalFeasible A.rows) : fastAdaptiveProof A=adaptiveProof A := by
  have E : completeProducer A=none := by
    cases H : completeProducer A with
    | none => rfl
    | some p => exact (((completeProducer_exact A W).mp ⟨p,H⟩) F).elim
  simp [fastAdaptiveProof,(scoped_exact _ _).mpr W,E]

theorem fastAdaptiveProof_exact (A : Numbered) (W : wellScoped A.width A.rows)
    (B : BoundedRelaxation A) :
    (∃ p,fastAdaptiveProof A=some p) ↔ ¬∃ xs,check A xs=true := by
  constructor
  · rintro ⟨p,P⟩
    exact checkNumbered_sound A p (fastAdaptiveProof_sound A p P)
  · intro N
    cases E : completeProducer A with
    | some p => exact ⟨p,by simp [fastAdaptiveProof,(scoped_exact _ _).mpr W,E]⟩
    | none =>
      obtain ⟨p,P⟩ := (adaptiveProof_exact A W B).mpr N
      exact ⟨p,by simp [fastAdaptiveProof,(scoped_exact _ _).mpr W,E,P]⟩

#print axioms fastAdaptiveProof_exact
end BurningVerified.Symbolic.Refute.Transport
