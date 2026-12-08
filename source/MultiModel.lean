import TailRecovery
import HistoryWire

namespace BurningVerified.HistoryIO
open Lean Corridors Symbolic.Compact CapacityList

def fullOwner {h c m} {C : Choice h c} (G : Corridors (Fin h) (Fin c))
    (D : Payload C) (H : D.valid G m) : Option (Fin c → List (Fin m)) :=
  if C.cut=c then some (decodedOwner m D)
  else if C.cut+1=c then some (tailOwner m D)
  else (runTail G D H).map (fun gs => groupOwner gs C.order)

theorem fullOwner_ok {h c m} {C : Choice h c} (G : Corridors (Fin h) (Fin c))
    (D : Payload C) (H : D.valid G m) (HC : C∈choices h c) :
    ∃ O, fullOwner G D H=some O ∧ G.ListAssignment (decodedSources G D H) O := by
  by_cases A : C.cut=c
  · exact ⟨_,by simp [fullOwner,A],pureSmall_assignment G D H HC A⟩
  · by_cases B : C.cut+1=c
    · exact ⟨_,by simp [fullOwner,A,B],soleTail_assignment G D H HC B⟩
    · have T := (choice_valid HC).2.2
      obtain ⟨gs,E,V⟩ := tail_groups_ok G D H HC (by omega)
      exact ⟨_,by simp [fullOwner,A,B,E],V⟩

theorem fullOwner_valid {h c m} {C : Choice h c} (G : Corridors (Fin h) (Fin c))
    (D : Payload C) (H : D.valid G m) (HC : C∈choices h c) (O : Fin c → List (Fin m))
    (E : fullOwner G D H=some O) : G.ListAssignment (decodedSources G D H) O := by
  obtain ⟨U,F,W⟩ := fullOwner_ok G D H HC
  rw [E] at F
  exact (Option.some.inj F).symm ▸ W

def expandAnyModel (P : GraphInput) (M : ModelCert) (limit : ℕ) :
    Except String (List P.net.Vertex) :=
  if limit<P.net.numberVertices then
    .error "expansion limit exceeded"
  else
    match E : decode P.net P.m M.branch M.values with
    | none => .error "integer model rejected"
    | some D =>
      if D.1.cut=P.c ∨ P.m≤limit then
        let V := (decode_valid P.net P.m M.branch M.values E).2
        match fullOwner P.net D.2 V with
        | none => .error "constructive reserve or placement failed"
        | some O => .ok (P.net.generateFrom P.m
            (P.net.assignedPlan P.m (.inl P.mark0) (decodedSources P.net D.2 V) O))
      else .error "radius range above the expansion limit"

theorem expandAnyModel_exact (P : GraphInput) (M : ModelCert) (limit : ℕ) :
    (∃ seq, expandAnyModel P M limit=.ok seq) ↔
      P.net.numberVertices≤limit ∧
      ∃ D, decode P.net P.m M.branch M.values=some D ∧ (D.1.cut=P.c ∨ P.m≤limit) := by
  by_cases L : limit<P.net.numberVertices
  · have N : ¬P.net.numberVertices≤limit := by omega
    simp [expandAnyModel,L,N]
  · have N : P.net.numberVertices≤limit := by omega
    unfold expandAnyModel
    simp only [if_neg L,N,true_and]
    split
    · rename_i E
      simp [E]
    · rename_i D E
      obtain ⟨T,V⟩ := decode_valid P.net P.m M.branch M.values E
      obtain ⟨O,F,_⟩ := fullOwner_ok P.net D.2 V (List.mem_of_getElem? T)
      have F' : fullOwner P.net D.2 (decode_valid P.net P.m M.branch M.values E).2=some O := F
      by_cases C : D.1.cut=P.c ∨ P.m≤limit <;> simp [E,C,F']

theorem expandAnyModel_valid (P : GraphInput) (M : ModelCert) (limit : ℕ)
    (seq : List P.net.Vertex) (H : expandAnyModel P M limit=.ok seq) :
    P.net.checkHistory P.m seq=true ∧ seq.length≤min P.m P.net.numberVertices := by
  unfold expandAnyModel at H
  split at H
  · contradiction
  · split at H
    · contradiction
    · rename_i D E
      split at H
      · obtain ⟨T,V⟩ := decode_valid P.net P.m M.branch M.values E
        obtain ⟨O,F,A⟩ := fullOwner_ok P.net D.2 V (List.mem_of_getElem? T)
        change (match fullOwner P.net D.2 V with
          | none => Except.error "constructive reserve or placement failed"
          | some U => Except.ok (P.net.generateFrom P.m
              (P.net.assignedPlan P.m (.inl P.mark0) (decodedSources P.net D.2 V) U))) = Except.ok seq at H
        rw [F] at H
        injection H with J
        subst seq
        have Cov := P.net.assignedPlan_cover (.inl P.mark0) A
        exact ⟨P.net.generateFrom_ok _ _ Cov,P.net.generateFrom_length _ _ Cov⟩
      · contradiction

theorem expandAnyModel_wire_accepted (P : GraphInput) (M : ModelCert) (limit : ℕ)
    (seq : List P.net.Vertex) (H : expandAnyModel P M limit=.ok seq) :
    checkWire P limit (wireSeq P.net seq)=true := by
  have R := (expandAnyModel_exact P M limit).mp ⟨seq,H⟩
  unfold checkWire
  rw [if_neg (Nat.not_lt.mpr R.1),readSeq_wireSeq]
  exact (expandAnyModel_valid P M limit seq H).1

#print axioms expandAnyModel_exact
#print axioms expandAnyModel_valid
#print axioms expandAnyModel_wire_accepted
end BurningVerified.HistoryIO
