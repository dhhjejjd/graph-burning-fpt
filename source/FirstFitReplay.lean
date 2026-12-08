import Mathlib.Data.ZMod.Basic

namespace BurningVerified.FirstFit

abbrev Space := Nat → Nat

def Eligible (S : Space) (i w : Nat) : Prop :=
  w ≤ S i ∧ ∀ j < i, S j<w

def debit (S : Space) (i w : Nat) : Space :=
  Function.update S i (S i-w)

inductive Replay : Space → List Nat → Space → Prop
  | nil (s : Space) : Replay s [] s
  | one {S R : Space} {i w : Nat} {ws : List Nat} :
      Eligible S i w → Replay (debit S i w) ws R → Replay S (w::ws) R

theorem uniqueGroup {S : Space} {i j w : Nat}
    (A : Eligible S i w) (B : Eligible S j w) : i=j := by
  by_contra N
  rcases lt_or_gt_of_ne N with H | H
  · exact (not_lt_of_ge A.1) (B.2 _ H)
  · exact (not_lt_of_ge B.1) (A.2 _ H)

theorem debit_add (S : Space) (i a b : Nat) :
    debit (debit S i a) i b = debit S i (a+b) := by
  funext j
  by_cases E : j=i
  · subst j
    simp [debit,Nat.sub_sub]
  · simp [debit,Function.update_of_ne E]

/-- Exactly the two local checks done by the independent batch verifier. -/
theorem batch_replays (ws : List Nat) (S : Space) (i u : Nat)
    (earlier : ∀ j < i, S j<u)
    (minimum : ∀ w∈ws, u≤w)
    (total : ws.sum≤S i) :
    Replay S ws (debit S i ws.sum) := by
  induction ws generalizing S with
  | nil =>
    have E : debit S i 0=S := by
      funext j
      by_cases H : j=i
      · subst j
        simp [debit]
      · simp [debit,Function.update_of_ne H]
    simpa only [List.sum_nil,E] using Replay.nil S
  | cons a ws ih =>
    have H : u≤a := minimum a (by simp)
    have A : Eligible S i a := ⟨by simp only [List.sum_cons] at total; omega,
                                  fun j J => (earlier j J).trans_le H⟩
    have earl : ∀ j < i, debit S i a j<u := by
      intro j J
      simpa [debit,Function.update_of_ne (ne_of_lt J)] using earlier j J
    have cap : ws.sum≤debit S i a i := by
      simp only [debit,Function.update_self,List.sum_cons] at *
      omega
    have R := Replay.one A (ih (debit S i a) earl
      (fun w W => minimum w (List.mem_cons_of_mem _ W)) cap)
    simpa only [List.sum_cons,debit_add] using R

theorem Replay.deterministic {S : Space} {ws : List Nat} {A B : Space}
    (X : Replay S ws A) (Y : Replay S ws B) : A=B := by
  induction X generalizing B with
  | nil =>
    cases Y
    rfl
  | @one S R i w ws H X ih =>
    cases Y with
    | @one _ _ j _ _ J Q =>
      have E := uniqueGroup H J
      subst j
      exact ih Q

#print axioms batch_replays
#print axioms Replay.deterministic
end BurningVerified.FirstFit
