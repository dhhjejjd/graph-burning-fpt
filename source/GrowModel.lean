import SingleTail
import HistoryCliIO

namespace BurningVerified.HistoryIO
open Lean Corridors Symbolic.Compact
abbrev ModelCert := Symbolic.Compact.IO.Certificate

def interpolationOwner (m : ℕ) {h c} {A : Choice h c} (D : Payload A) :
    Fin c → List (Fin m) :=
  if A.cut=c then decodedOwner m D else tailOwner m D

theorem interpolation_assignment {h c m} {A : Choice h c} (G : Corridors (Fin h) (Fin c))
    (D : Payload A) (H : D.valid G m) (M : A∈choices h c) (K : A.cut=c ∨ A.cut+1=c) :
    G.ListAssignment (decodedSources G D H) (interpolationOwner m D) := by
  by_cases S : A.cut=c
  · simpa [interpolationOwner,S] using pureSmall_assignment G D H M S
  · simpa [interpolationOwner,S] using soleTail_assignment G D H M (K.resolve_left S)

def expandModel (P : GraphInput) (M : ModelCert) (limit : ℕ) :
    Except String (List P.net.Vertex) :=
  if limit<P.net.numberVertices then
    .error "expansion limit exceeded"
  else
    match H : decode P.net P.m M.branch M.values with
    | none => .error "integer model rejected"
    | some D =>
      if D.1.cut=P.c ∨ (D.1.cut+1=P.c ∧ P.m≤limit) then
        let V := (decode_valid P.net P.m M.branch M.values H).2
        .ok (P.net.generateFrom P.m
          (P.net.assignedPlan P.m (.inl P.mark0) (decodedSources P.net D.2 V)
            (interpolationOwner P.m D.2)))
      else .error "two or more large demands, or one tail with radius range above the expansion limit"

theorem expandModel_exact (P : GraphInput) (M : ModelCert) (limit : ℕ) :
    (∃ seq, expandModel P M limit=.ok seq) ↔
      P.net.numberVertices≤limit ∧
      ∃ D, decode P.net P.m M.branch M.values=some D ∧ (D.1.cut=P.c ∨ (D.1.cut+1=P.c ∧ P.m≤limit)) := by
  unfold expandModel
  by_cases L : limit<P.net.numberVertices
  · have N : ¬P.net.numberVertices≤limit := by omega
    simp [L,N]
  · have F : P.net.numberVertices≤limit := by omega
    simp only [if_neg L,F,true_and]
    split
    · rename_i E
      simp [E]
    · rename_i D E
      by_cases C : D.1.cut=P.c ∨ (D.1.cut+1=P.c ∧ P.m≤limit) <;> simp [E,C]

theorem expandModel_valid (P : GraphInput) (M : ModelCert) (limit : ℕ)
    (seq : List P.net.Vertex) (H : expandModel P M limit=.ok seq) :
    P.net.checkHistory P.m seq=true ∧ seq.length≤min P.m P.net.numberVertices := by
  unfold expandModel at H
  split at H
  · contradiction
  · split at H
    · contradiction
    · rename_i D E
      split at H
      · rename_i K
        injection H with R
        subst seq
        obtain ⟨T,V⟩ := decode_valid P.net P.m M.branch M.values E
        have P0 : D.1.cut=P.c ∨ D.1.cut+1=P.c := K.imp id And.left
        have A := interpolation_assignment P.net D.2 V (List.mem_of_getElem? T) P0
        have Cov := P.net.assignedPlan_cover (.inl P.mark0) A
        exact ⟨P.net.generateFrom_ok _ _ Cov,P.net.generateFrom_length _ _ Cov⟩
      · contradiction

#print axioms expandModel_exact
#print axioms expandModel_valid
end BurningVerified.HistoryIO
