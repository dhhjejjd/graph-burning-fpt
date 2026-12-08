import FastSharp
import AffineSpatialSolver
set_option maxHeartbeats 1900000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

def acceleratedFirst (A : Numbered) : Option Proof :=
  if A.width=3 then
    match solveFast67 128 A.rows with
    | some p => some p
    | none =>
      match elementaryAll3 128 A.rows with
      | some (.inr p) => some p
      | some (.inl _) => none
      | none => sharpFirst A
  else sharpFirst A

theorem acceleratedFirst_sound (A : Numbered) (p : Proof) (H : acceleratedFirst A=some p) :
    checkNumbered A p=true := by
  unfold acceleratedFirst at H
  split at H
  · rename_i W
    have J : (⟨3,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
    cases E : solveFast67 128 A.rows with
    | some q =>
      have K : q=p := by simpa [E] using H
      subst p
      exact J ▸ (solveFast67_checked 128 A.rows q E).1
    | none =>
      cases E' : elementaryAll3 128 A.rows with
      | none => exact sharpFirst_sound _ _ (by simpa [E,E'] using H)
      | some q =>
        cases q with
        | inl xs => simp [E,E'] at H
        | inr r =>
          have P : r=p := by simpa [E,E'] using H
          subst p
          exact J ▸ (elementaryAll3_checked 128 A.rows (.inr r) E').1
  · exact sharpFirst_sound A p H

theorem acceleratedFirst_exact (A : Numbered) (W : wellScoped A.width A.rows)
    (G : BoundedRelaxation A) :
    (∃ p,acceleratedFirst A=some p) ↔ ¬∃ xs,Symbolic.check A xs=true := by
  constructor
  · rintro ⟨p,P⟩
    exact checkNumbered_sound A p (acceleratedFirst_sound A p P)
  · intro N
    by_cases D : A.width=3
    · cases E : solveFast67 128 A.rows with
      | some p => exact ⟨p,by simp [acceleratedFirst,D,E]⟩
      | none =>
        cases F : elementaryAll3 128 A.rows with
        | some q =>
          cases q with
          | inl xs =>
            have K : Symbolic.check ⟨3,A.rows⟩ xs=true := elementaryAll3_checked 128 A.rows (.inl xs) F
            have J : (⟨3,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
            exact (N ⟨xs,J ▸ K⟩).elim
          | inr p => exact ⟨p,by simp [acceleratedFirst,D,E,F]⟩
        | none =>
          obtain ⟨p,P⟩ := (sharpFirst_exact A W G).mpr N
          exact ⟨p,by simp [acceleratedFirst,D,E,F,P]⟩
    · obtain ⟨p,P⟩ := (sharpFirst_exact A W G).mpr N
      exact ⟨p,by simp [acceleratedFirst,D,P]⟩

#print axioms acceleratedFirst_exact
end BurningVerified.Symbolic.Refute.Spatial
