import NativeMinimum3
import AdjustedSolver3
set_option maxHeartbeats 2900000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

def certifiedFirst (A : Numbered) : Option Proof :=
  if A.width=3 then
    match solveCertified67 A.rows with
    | some p => some p
    | none =>
      match adjustedNative A.rows with
      | some (.inr p) => some p
      | _ => none
  else sharpFirst A

theorem certifiedFirst_sound (A : Numbered) (p : Proof) (H : certifiedFirst A=some p) :
    checkNumbered A p=true := by
  unfold certifiedFirst at H
  split at H
  · rename_i W
    have J : (⟨3,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
    cases E : solveCertified67 A.rows with
    | some q =>
      have K : q=p := by simpa [E] using H
      subst p
      exact J ▸ (solveCertified67_checked A.rows q E).1
    | none =>
      cases E' : adjustedNative A.rows with
      | none => simp [E,E'] at H
      | some q =>
        cases q with
        | inl xs => simp [E,E'] at H
        | inr r =>
          have P : r=p := by simpa [E,E'] using H
          subst p
          exact J ▸ (adjustedNative_checked A.rows (.inr r) E').1
  · exact sharpFirst_sound A p H

theorem certifiedFirst_exact (A : Numbered) (W : wellScoped A.width A.rows)
    (G : BoundedRelaxation A) :
    (∃ p,certifiedFirst A=some p) ↔ ¬∃ xs,Symbolic.check A xs=true := by
  constructor
  · rintro ⟨p,P⟩
    exact checkNumbered_sound A p (certifiedFirst_sound A p P)
  · intro N
    by_cases D : A.width=3
    · cases E : solveCertified67 A.rows with
      | some p => exact ⟨p,by simp [certifiedFirst,D,E]⟩
      | none =>
        have J : (⟨3,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
        have W' : wellScoped 3 A.rows := by simpa [D] using W
        have G' : BoundedRelaxation ⟨3,A.rows⟩ := J.symm ▸ G
        obtain ⟨r,R,Q⟩ := adjustedNative_total A.rows W' G'
        cases r with
        | inl xs =>
          have K : Symbolic.check ⟨3,A.rows⟩ xs=true := Q
          exact (N ⟨xs,J ▸ K⟩).elim
        | inr p => exact ⟨p,by simp [certifiedFirst,D,E,R]⟩
    · obtain ⟨p,P⟩ := (sharpFirst_exact A W G).mpr N
      exact ⟨p,by simp [certifiedFirst,D,P]⟩

#print axioms certifiedFirst_exact
end BurningVerified.Symbolic.Refute.Spatial
