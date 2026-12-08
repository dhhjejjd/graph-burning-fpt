import RunTailModel
import HistoryWire

namespace BurningVerified.HistoryIO
open Corridors Symbolic.Compact BurningOrdinary.Batch

structure RunModelPlan (P : GraphInput) where
  sources : List P.net.Source
  rows : Fin P.c → List Run
  bounds : ∀ e q,q∈expandRuns (rows e) → q<P.m
  valid : P.net.ListAssignment sources (fun e => boundedFin P.m (expandRuns (rows e)))

def RunModelPlan.center {P : GraphInput} (Q : RunModelPlan P) (q : ℕ) : P.net.Vertex :=
  P.net.runAssignedCenter P.m (.inl P.mark0) Q.sources Q.rows q

def RunModelPlan.plan {P : GraphInput} (Q : RunModelPlan P) : ℕ → P.net.Vertex :=
  fun i => Q.center (P.m-i-1)

theorem RunModelPlan.covers {P : GraphInput} (Q : RunModelPlan P) :
    HistoryEngine.coversBudget P.net.Edge P.m Q.plan :=
  P.net.runAssignedPlan_cover (.inl P.mark0) Q.bounds Q.valid

/-- Decode the integer model and build a certified compressed plan without
    enumerating any ordinary radius, edge of the expanded graph, or vertex. -/
def prepareRunModel (P : GraphInput) (M : ModelCert) : Except String (RunModelPlan P) :=
  match E : decode P.net P.m M.branch M.values with
  | none => .error "integer model rejected"
  | some D =>
    let V := decode_valid P.net P.m M.branch M.values E
    match F : compressedOwner P.net D.2 V.2 with
    | none => .error "constructive interval recovery failed"
    | some R =>
      let A := compressedOwner_valid P.net D.2 V.2 (List.mem_of_getElem? V.1) R F
      .ok ⟨decodedSources P.net D.2 V.2,R,A.1,A.2⟩

theorem prepareRunModel_exact (P : GraphInput) (M : ModelCert) :
    (∃ Q, prepareRunModel P M=.ok Q) ↔
      ∃ D, decode P.net P.m M.branch M.values=some D := by
  unfold prepareRunModel
  split
  · rename_i E
    simp [E]
  · rename_i D E
    obtain ⟨T,V⟩ := decode_valid P.net P.m M.branch M.values E
    obtain ⟨O,F,_⟩ := compressedOwner_ok P.net D.2 V (List.mem_of_getElem? T)
    have K : compressedOwner P.net D.2 (decode_valid P.net P.m M.branch M.values E).2=some O := F
    constructor
    · intro _
      exact ⟨D,E⟩
    · intro _
      split
      · rename_i Bad
        rw [Bad] at K
        contradiction
      · exact ⟨_,rfl⟩

/-- The safety limit guards explicit graph size only; it is not a radius cap. -/
def expandRunModel (P : GraphInput) (M : ModelCert) (limit : ℕ) :
    Except String (List P.net.Vertex) :=
  if limit<P.net.numberVertices then .error "vertex expansion limit exceeded"
  else do
    let Q ← prepareRunModel P M
    pure (P.net.generateFrom P.m Q.plan)

theorem expandRunModel_exact (P : GraphInput) (M : ModelCert) (limit : ℕ) :
    (∃ seq, expandRunModel P M limit=.ok seq) ↔
      P.net.numberVertices≤limit ∧ ∃ D, decode P.net P.m M.branch M.values=some D := by
  by_cases H : limit<P.net.numberVertices
  · have N : ¬P.net.numberVertices≤limit := by omega
    simp [expandRunModel,H,N]
  · have N : P.net.numberVertices≤limit := by omega
    rw [← prepareRunModel_exact]
    simp only [expandRunModel,if_neg H,N,true_and]
    cases E : prepareRunModel P M with
    | error a => simp [E,Bind.bind,Except.bind]
    | ok Q =>
      exact ⟨fun _ => ⟨Q,rfl⟩,fun _ => ⟨_,rfl⟩⟩

theorem expandRunModel_history (P : GraphInput) (M : ModelCert) (limit : ℕ)
    (seq : List P.net.Vertex) (E : expandRunModel P M limit=.ok seq) :
    P.net.checkHistory P.m seq=true ∧ seq.length≤min P.m P.net.numberVertices := by
  unfold expandRunModel at E
  split at E
  · contradiction
  · cases H : prepareRunModel P M with
    | error a =>
      rw [H] at E
      change Except.error a=.ok seq at E
      contradiction
    | ok Q =>
      rw [H] at E
      change Except.ok (P.net.generateFrom P.m Q.plan)=.ok seq at E
      obtain rfl := Except.ok.inj E
      exact ⟨P.net.generateFrom_ok _ _ Q.covers,P.net.generateFrom_length _ _ Q.covers⟩

theorem expandRunModel_wire_accepted (P : GraphInput) (M : ModelCert) (limit : ℕ)
    (seq : List P.net.Vertex) (E : expandRunModel P M limit=.ok seq) :
    checkWire P limit (wireSeq P.net seq)=true := by
  have W := (expandRunModel_exact P M limit).mp ⟨seq,E⟩
  unfold checkWire
  rw [if_neg (Nat.not_lt.mpr W.1),readSeq_wireSeq]
  exact (expandRunModel_history P M limit seq E).1

#print axioms prepareRunModel_exact
#print axioms expandRunModel_exact
#print axioms expandRunModel_wire_accepted
end BurningVerified.HistoryIO
