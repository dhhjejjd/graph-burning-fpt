import FastMatrixBisect

namespace BurningVerified.Named
open Lean

/-- A certified optimum is attained by an actual legal history of precisely
    the displayed length, as opposed to merely an upper horizon bound. -/
theorem FastOpt.checked_world (A : RawInput) (W : FastOpt) (H : W.check A=true) :
    (∃ history, Legal A.edge W.rounds history ∧ ∀ v, Burned A.edge W.rounds history v) ∧
      ∀ d<W.rounds, ¬burns A d := by
  obtain ⟨⟨t,T,history,L,C⟩,N⟩ := W.check_sound A H
  have E : t=W.rounds := by
    by_contra! E
    exact N t (by omega) ⟨t,le_rfl,history,L,C⟩
  exact ⟨⟨history,E ▸ L,E ▸ C⟩,N⟩

#print axioms FastOpt.checked_world
#print axioms fastOptimizeBin_certified
#print axioms checkFastOptText_sound
end BurningVerified.Named
