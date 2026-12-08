import NativeMinimum3
import AdjustedSolver6
set_option maxHeartbeats 2900000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

/-- Three-column graph branches use the unconditionally terminating
    elementary producer, without a sharp-flatness pre-pass. -/
def certifiedFirst6 (A : Numbered) : Option Proof :=
  if A.width=3 then
    match adjustedNative6 A.rows with
    | some (.inr p) => some p
    | _ => none
  else sharpFirst A

theorem certifiedFirst6_sound (A : Numbered) (p : Proof) (H : certifiedFirst6 A=some p) :
    checkNumbered A p=true := by
  unfold certifiedFirst6 at H
  split at H
  · rename_i W
    have J : (⟨3,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
    split at H
    · rename_i q E
      rw [← Option.some.inj H]
      exact J ▸ (adjustedNative6_checked A.rows (.inr q) E).1
    · contradiction
  · exact sharpFirst_sound A p H

theorem certifiedFirst6_exact (A : Numbered) (W : wellScoped A.width A.rows)
    (G : BoundedRelaxation A) :
    (∃ p,certifiedFirst6 A=some p) ↔ ¬∃ xs,Symbolic.check A xs=true := by
  constructor
  · rintro ⟨p,P⟩
    exact checkNumbered_sound A p (certifiedFirst6_sound A p P)
  · intro N
    by_cases D : A.width=3
    · have J : (⟨3,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
      have W' : wellScoped 3 A.rows := by simpa [D] using W
      obtain ⟨p,P,_⟩ := adjustedNative6_refutes A.rows W' (J.symm ▸ G) (J.symm ▸ N)
      exact ⟨p,by simp [certifiedFirst6,D,P]⟩
    · obtain ⟨p,P⟩ := (sharpFirst_exact A W G).mpr N
      exact ⟨p,by simp [certifiedFirst6,D,P]⟩

#print axioms certifiedFirst6_exact
end BurningVerified.Symbolic.Refute.Spatial
