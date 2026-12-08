import MultiModel

namespace BurningVerified.HistoryIO
open Lean Corridors Symbolic.Compact CapacityList

/-- Direct random access to one discrete case before building its constraints. -/
def caseMatrix (P : GraphInput) (j : ℕ) : Option Symbolic.Numbered :=
  ((choices P.h P.c)[j]?).map (caseNumbered P.net P.m)

theorem caseMatrix_eq (P : GraphInput) (j : ℕ) :
    caseMatrix P j=(emitNumbered P.net P.m)[j]? := by
  rw [numbered_has_choices,List.getElem?_map]
  rfl

abbrev OwnerView (P : GraphInput) :=
  Σ A : Choice P.h P.c, Payload A × (Fin P.c → List (Fin P.m))

/-- Radius lists need not expand any corridor vertices. -/
def recoverOwners (P : GraphInput) (M : ModelCert) (limit : ℕ) : Option (OwnerView P) :=
  match E : decode P.net P.m M.branch M.values with
  | none => none
  | some D =>
    if D.1.cut=P.c ∨ P.m≤limit then
      (fullOwner P.net D.2 (decode_valid P.net P.m M.branch M.values E).2).map
        (fun O => ⟨D.1,D.2,O⟩)
    else none

theorem recoverOwners_valid (P : GraphInput) (M : ModelCert) (limit : ℕ)
    {O : OwnerView P} (E : recoverOwners P M limit=some O) :
    ∃ (H : O.2.1.valid P.net P.m),
      decode P.net P.m M.branch M.values=some ⟨O.1,O.2.1⟩ ∧
      P.net.ListAssignment (decodedSources P.net O.2.1 H) O.2.2 := by
  unfold recoverOwners at E
  split at E
  · contradiction
  · rename_i D R
    split at E
    · obtain ⟨T,V⟩ := decode_valid P.net P.m M.branch M.values R
      obtain ⟨L,F,A⟩ := fullOwner_ok P.net D.2 V (List.mem_of_getElem? T)
      have G : fullOwner P.net D.2 (decode_valid P.net P.m M.branch M.values R).2=some L := F
      rw [G] at E
      have Eq : (⟨D.1,D.2,L⟩ : OwnerView P)=O := Option.some.inj E
      subst O
      exact ⟨V,R,A⟩
    · contradiction

theorem recoverOwners_exact (P : GraphInput) (M : ModelCert) (limit : ℕ) :
    (∃ O, recoverOwners P M limit=some O) ↔
      ∃ D, decode P.net P.m M.branch M.values=some D ∧ (D.1.cut=P.c ∨ P.m≤limit) := by
  unfold recoverOwners
  split
  · rename_i E
    simp [E]
  · rename_i D E
    obtain ⟨T,V⟩ := decode_valid P.net P.m M.branch M.values E
    obtain ⟨O,F,_⟩ := fullOwner_ok P.net D.2 V (List.mem_of_getElem? T)
    have G : fullOwner P.net D.2 (decode_valid P.net P.m M.branch M.values E).2=some O := F
    by_cases L : D.1.cut=P.c ∨ P.m≤limit <;> simp [E,L,G]

def ownerJson (P : GraphInput) (V : OwnerView P) : Json :=
  Json.mkObj [
    ("decoded",jsonPayload V.2.1),
    ("groups",toJson (List.ofFn (fun i => (V.2.2 i).map Fin.val))),
    ("weights",toJson (List.ofFn (fun i => charges (V.2.2 i))))]

#print axioms caseMatrix_eq
#print axioms recoverOwners_valid
#print axioms recoverOwners_exact
end BurningVerified.HistoryIO
