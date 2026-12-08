import SpatialFind
import GraphSpatial
set_option maxHeartbeats 1800000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

/-- Only install the full width oracle in the trivariate subroutine. All other
    dimensions and systems outside the target width retain the previous solver. -/
def widthFirst (A : Numbered) : Option Proof :=
  if A.width=3 then
    match solveByWidth 4 A.rows with
    | some (.inr p) => some p
    | some (.inl _) => none
    | none => spatialFirst A
  else spatialFirst A

theorem widthFirst_sound (A : Numbered) (p : Proof) (H : widthFirst A=some p) :
    checkNumbered A p=true := by
  unfold widthFirst at H
  split at H
  · rename_i W
    cases E : solveByWidth 4 A.rows with
    | none => exact spatialFirst_sound _ _ (by simpa [E] using H)
    | some q =>
      cases q with
      | inl xs => simp [E] at H
      | inr r =>
        have T : r=p := by simpa [E] using H
        subst p
        have K := (solveByWidth_checked 4 A.rows (.inr r) E).1
        have J : (⟨3,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
        exact J ▸ K
  · exact spatialFirst_sound A p H

theorem widthFirst_exact (A : Numbered) (W : wellScoped A.width A.rows)
    (G : BoundedRelaxation A) :
    (∃ p,widthFirst A=some p) ↔ ¬∃ xs,check A xs=true := by
  constructor
  · rintro ⟨p,P⟩
    exact checkNumbered_sound A p (widthFirst_sound A p P)
  · intro H
    by_cases D : A.width=3
    · cases E : solveByWidth 4 A.rows with
      | none =>
        obtain ⟨p,P⟩ := (spatialFirst_exact A W G).mpr H
        exact ⟨p,by simp [widthFirst,D,E,P]⟩
      | some r =>
        cases r with
        | inl xs =>
          have K : check ⟨3,A.rows⟩ xs=true := solveByWidth_checked 4 A.rows (.inl xs) E
          have J : (⟨3,A.rows⟩ : Numbered)=A := by cases A; subst_vars; rfl
          exact (H ⟨xs,J ▸ K⟩).elim
        | inr p => exact ⟨p,by simp [widthFirst,D,E]⟩
    · obtain ⟨p,P⟩ := (spatialFirst_exact A W G).mpr H
      exact ⟨p,by simp [widthFirst,D,P]⟩

#print axioms widthFirst_exact
end BurningVerified.Symbolic.Refute.Spatial
