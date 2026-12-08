import ProofHeight
set_option maxHeartbeats 2900000
namespace BurningVerified.Symbolic.Refute.Transport
open Planar

def ContextIndices (rows width : ℕ) : Proof→Prop
  | .close us => ∀ u∈us,u.1<rows
  | .split ts _ l r =>
    (∀ t∈ts,t.1<width) ∧ ContextIndices (rows+1) width l ∧ ContextIndices (rows+1) width r
  | _ => False

theorem combine_use_in_scope (rs : List Row) (us : List Use) (r : Row)
    (H : combine rs us=some r) : ∀ u∈us,u.1<rs.length := by
  induction us generalizing r with
  | nil => simp
  | cons u us ih =>
    obtain ⟨i,m⟩ := u
    cases E : rs[i]? with
    | none => simp [combine,E] at H
    | some t =>
      cases G : combine rs us with
      | none => simp [combine,E,G] at H
      | some q =>
        intro u U
        rcases List.mem_cons.mp U with rfl|U
        · change i<rs.length
          by_contra! K
          have Q := List.getElem?_eq_none_iff.mpr K
          rw [Q] at E
          contradiction
        · exact ih q G u U

theorem pure_check_context (width : ℕ) (rs : List Row) (p : Proof)
    (P : purePlanarTree p=true) (H : checkTree width rs p=true) :
    ContextIndices rs.length width p := by
  induction p generalizing rs with
  | close us =>
    unfold checkTree at H
    split at H
    · contradiction
    · rename_i r E
      exact combine_use_in_scope rs us r E
  | cut us d p ih => contradiction
  | point u us => contradiction
  | split ts k l r ihl ihr =>
    simp only [checkTree,Bool.and_eq_true] at H
    simp only [purePlanarTree,Bool.and_eq_true] at P
    have T (t : Term ℕ) (R : t∈ts) : t.1<width :=
      of_decide_eq_true (List.all_eq_true.mp H.1.1 t R)
    exact ⟨T,ihl _ P.1 H.1.2,ihr _ P.2 H.2⟩

#print axioms pure_check_context
end BurningVerified.Symbolic.Refute.Transport
