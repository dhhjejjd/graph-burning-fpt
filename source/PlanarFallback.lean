import PlanarProposer
import FastAdaptive

namespace BurningVerified.Symbolic.Refute.Planar
open Transport

/-- A certified planar attempt never weakens the complete existing fallback. -/
def planarFirst (A : Numbered) : Option Proof :=
  match solvePlanar A with
  | some (.inr p) => some p
  | some (.inl _) => none
  | none => fastAdaptiveProof A

theorem planarFirst_sound (A : Numbered) (p : Proof) (H : planarFirst A=some p) :
    checkNumbered A p=true := by
  unfold planarFirst at H
  cases E : solvePlanar A with
  | none => exact fastAdaptiveProof_sound A p (by simpa [E] using H)
  | some r =>
    cases r with
    | inl xs => simp [E] at H
    | inr q =>
      have S : q=p := by simpa [E] using H
      exact S ▸ solvePlanar_checked A (.inr q) E

theorem planarFirst_exact (A : Numbered) (W : wellScoped A.width A.rows)
    (G : BoundedRelaxation A) :
    (∃ p,planarFirst A=some p) ↔ ¬∃ xs,check A xs=true := by
  constructor
  · rintro ⟨p,P⟩
    exact checkNumbered_sound A p (planarFirst_sound A p P)
  · intro H
    cases E : solvePlanar A with
    | none =>
      obtain ⟨p,P⟩ := (fastAdaptiveProof_exact A W G).mpr H
      exact ⟨p,by simp [planarFirst,E,P]⟩
    | some r =>
      cases r with
      | inl xs => exact (H ⟨xs,solvePlanar_checked A (.inl xs) E⟩).elim
      | inr p => exact ⟨p,by simp [planarFirst,E]⟩

#print axioms planarFirst_exact
end BurningVerified.Symbolic.Refute.Planar
