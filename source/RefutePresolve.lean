import RefuteLedger
import RefuteSearch

namespace BurningVerified.Symbolic.Refute

def proposeClose (rs : List Row) (guide : Guide) (row : ℕ) : Option Proof := do
  let r ← rs[row]?
  let (uses,b) ← cancelling rs guide (compactTerms r.terms)
  if r.rhs+b < 0 then some (.close ((row,1)::uses)) else none

theorem proposeClose_checked (w : ℕ) (rs : List Row) (guide : Guide) (row : ℕ)
    (p : Proof) (E : proposeClose rs guide row=some p) : checkTree w rs p=true := by
  unfold proposeClose at E
  cases R : rs[row]? with
  | none => simp [R] at E
  | some r =>
    cases C : cancelling rs guide (compactTerms r.terms) with
    | none => simp [R,C] at E
    | some z =>
      obtain ⟨us,b⟩ := z
      by_cases F : r.rhs+b<0
      · have P : Proof.close ((row,1)::us)=p := by simpa [R,C,F] using E
        subst p
        obtain ⟨s,S,B,D⟩ := cancelling_spec _ _ _ _ _ C
        let q := plusScaled 1 r s
        have Q : combine rs ((row,1)::us)=some q := by simp [combine,R,S,q]
        have N : q.rhs<0 := by simpa [q,plusScaled,B] using F
        have V (v) : dot v q.terms=0 := by
          simp [q,plusScaled,dot_append,dot_scale,D,dot_compact]
        simpa [checkTree,Q] using closes_of q N V
      · simp [R,C,F] at E

def chooseClose (w : ℕ) (rs : List Row) (L : Ledger) : Option Proof :=
  (List.range rs.length).findSome? (proposeClose rs (toGuide w L))

theorem chooseClose_checked (w : ℕ) (rs : List Row) (L : Ledger) (p : Proof)
    (E : chooseClose w rs L=some p) : checkTree w rs p=true := by
  obtain ⟨i,_,T⟩ := List.exists_of_findSome?_eq_some E
  exact proposeClose_checked w rs _ i p T

def replayHints (rs : List Row) : List Hint → Option (List Row)
  | [] => some rs
  | h::hs =>
    if (combine rs h.uses).bind (roundRow h.divisor)=some h.newRow then
      replayHints (h.newRow::rs) hs
    else none

theorem replayHints_sound (rs ts : List Row) (hs : List Hint)
    (R : replayHints rs hs=some ts) (v : ℕ → ℤ) :
    (∀ r∈rs,r.holds v) ↔ (∀ r∈ts,r.holds v) := by
  induction hs generalizing rs with
  | nil =>
    have T : rs=ts := Option.some.inj R
    subst ts
    rfl
  | cons h hs ih =>
    unfold replayHints at R
    split at R
    · rename_i C
      rw [← ih (h.newRow::rs) R]
      constructor
      · intro H r R
        rcases List.mem_cons.mp R with rfl|E
        · exact hint_holds rs h C v H
        · exact H r E
      · intro H r R
        exact H r (List.mem_cons_of_mem _ R)
    · contradiction

inductive Sweep where
  | closed (p : Proof)
  | stalled (rows : List Row) (L : Ledger) (trace : List Hint)
  | exhausted

def propagate (w : ℕ) : ℕ → List Row → Ledger → Sweep
  | 0,_,_ => .exhausted
  | fuel+1,rs,L =>
    match findConflict w L with
    | some j => .closed (boxClose L j)
    | none =>
      match chooseClose w rs L with
      | some p => .closed p
      | none =>
        match chooseMove w rs L with
        | none => .stalled rs L []
        | some M =>
          match propagate w fuel (M.hint.newRow::rs) (evolve L M.j M.side M.value) with
          | .closed p => .closed (.cut M.hint.uses M.hint.divisor p)
          | .stalled ts N trace => .stalled ts N (M.hint::trace)
          | .exhausted => .exhausted

def Sweep.valid (w : ℕ) (rs : List Row) : Sweep → Prop
  | .closed p => checkTree w rs p=true
  | .stalled ts L hs => replayHints rs hs=some ts ∧ verified w ts L ∧ consistent w L ∧
      chooseClose w ts L=none ∧ chooseMove w ts L=none
  | .exhausted => False

/-- Strict width decrease suffices even if the final update creates a conflict.
A stalled result is deliberately not a feasibility verdict. -/
theorem propagate_valid (w fuel : ℕ) (rs : List Row) (L : Ledger)
    (V : verified w rs L) (F : mass w L<fuel) :
    (propagate w fuel rs L).valid w rs := by
  induction fuel generalizing rs L with
  | zero => omega
  | succ n ih =>
    unfold propagate
    split
    · rename_i j C
      exact boxClose_checked w rs L j V C
    · rename_i C
      have B := findConflict_none C
      split
      · rename_i p E
        exact chooseClose_checked w rs L p E
      · rename_i E
        split
        · rename_i M
          exact ⟨rfl,V,B,E,M⟩
        · rename_i m M
          obtain ⟨J,S,U,R⟩ := chooseMove_good _ _ _ _ M
          have K : mass w (evolve L m.j m.side m.value)<n :=
            Nat.lt_of_lt_of_le (evolve_mass_lt _ _ _ J S B) (by omega)
          have T := ih (m.hint.newRow::rs) (evolve L m.j m.side m.value)
            (evolve_verified _ _ _ _ V U) K
          split
          · rename_i p P
            rw [P] at T
            have RR : (combine rs m.hint.uses).bind (roundRow m.hint.divisor)=some m.hint.newRow := R
            simpa [Sweep.valid,checkTree,RR] using T
          · rename_i ts L' hs P
            rw [P] at T
            change replayHints rs (m.hint::hs)=some ts ∧ _
            exact ⟨by simpa [replayHints,show (combine rs m.hint.uses).bind (roundRow m.hint.divisor)=some m.hint.newRow from R] using T.1,T.2⟩
          · rename_i P
            rw [P] at T
            exact T

def sweepBox (A : Numbered) (B : ℕ → ℕ) : Sweep :=
  let rs := (addBox A B).rows
  let L := seededLedger A B
  propagate A.width (mass A.width L+1) rs L

theorem sweepBox_valid (A : Numbered) (B : ℕ → ℕ) :
    (sweepBox A B).valid A.width (addBox A B).rows :=
  propagate_valid _ _ _ _ (seeded_verified A B) (Nat.lt_succ_self _)

def ledgerModel (w : ℕ) (L : Ledger) : List ℤ :=
  (List.range w).map fun j => (L j).lo.val

def solveBoxFast (A : Numbered) (B : ℕ → ℕ) : Answer :=
  match sweepBox A B with
  | .closed p => .refutation p
  | .stalled _ L _ =>
    let xs := ledgerModel A.width L
    if Symbolic.check (addBox A B) xs then .model xs else solveBox A B
  | .exhausted => solveBox A B

theorem solveBoxFast_valid (A : Numbered) (B : ℕ → ℕ) (H : wellScoped A.width A.rows) :
    (solveBoxFast A B).valid A.width (addBox A B).rows := by
  have V := sweepBox_valid A B
  unfold solveBoxFast
  split
  · rename_i p P
    rwa [P] at V
  · dsimp only
    split
    · assumption
    · exact solveBox_valid A B H
  · exact solveBox_valid A B H

#print axioms chooseClose_checked
#print axioms replayHints_sound
#print axioms propagate_valid
#print axioms solveBoxFast_valid
end BurningVerified.Symbolic.Refute
