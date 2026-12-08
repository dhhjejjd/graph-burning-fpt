import ArcEngine
import ReplayJson

namespace BurningVerified.Corridors
variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))

def explicitVertices : List G.Vertex :=
  (List.finRange h).map Sum.inl ++
    (List.finRange c).flatMap fun e =>
      (List.finRange (G.len e-1)).map fun i => Sum.inr ⟨e,i⟩

theorem mem_explicitVertices (v : G.Vertex) : v∈G.explicitVertices := by
  cases v with
  | inl a => simp [explicitVertices]
  | inr x =>
    obtain ⟨e,i⟩ := x
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e,by simp,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩)

def explicitArcs : List (G.Vertex × G.Vertex) :=
  (List.finRange c).flatMap fun e =>
    (List.range (G.len e)).map fun t => (G.site e t,G.site e (t+1))

def hasArc (arcs : List (G.Vertex × G.Vertex)) (x y : G.Vertex) : Bool :=
  HistoryEngine.arcBool arcs x y

theorem hasArc_exact (x y : G.Vertex) :
    G.hasArc G.explicitArcs x y = true ↔ G.Edge x y := by
  simp only [hasArc,HistoryEngine.arcBool,List.any_eq_true,decide_eq_true_eq,explicitArcs,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨a,⟨e,_,t,H,rfl⟩,Z⟩
    rcases Z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Edge.fwd e t (List.mem_range.mp H)
    · exact Edge.bwd e t (List.mem_range.mp H)
  · intro E
    cases E with
    | fwd e t H => exact ⟨_,⟨e,by simp,t,List.mem_range.mpr H,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    | bwd e t H => exact ⟨_,⟨e,by simp,t,List.mem_range.mpr H,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩

def numberVertices : ℕ :=
  h + ((List.finRange c).map fun e => G.len e-1).sum

theorem explicitVertices_length : G.explicitVertices.length=G.numberVertices := by
  simp [explicitVertices,numberVertices,List.length_flatMap,List.map_map,Function.comp_def]

def generateFrom (m : ℕ) (plan : ℕ → G.Vertex) : List G.Vertex :=
  let arcs := G.explicitArcs
  HistoryEngine.schedule (HistoryEngine.legalizeArcs G.explicitVertices arcs plan m HistoryEngine.start)

def checkHistory (m : ℕ) (seq : List G.Vertex) : Bool :=
  let arcs := G.explicitArcs
  HistoryEngine.checkArcs G.explicitVertices arcs m seq

theorem checkHistory_iff (m : ℕ) (seq : List G.Vertex) :
    G.checkHistory m seq=true ↔
      seq.length≤m ∧ Legal G.Edge seq.length (HistoryEngine.stamp 0 [] seq) ∧
        ∀ v, Burned G.Edge seq.length (HistoryEngine.stamp 0 [] seq) v := by
  simp only [checkHistory,HistoryEngine.checkArcs_eq]
  exact HistoryEngine.check_iff _ G.mem_explicitVertices _ G.hasArc_exact m seq

theorem generateFrom_ok (m : ℕ) (plan : ℕ → G.Vertex)
    (H : HistoryEngine.coversBudget G.Edge m plan) :
    G.checkHistory m (G.generateFrom m plan)=true := by
  simp only [checkHistory,HistoryEngine.checkArcs_eq,generateFrom,HistoryEngine.legalizeArcs_eq]
  exact HistoryEngine.run_schedule_checks _ G.mem_explicitVertices _ G.hasArc_exact m plan H

theorem generateFrom_length (m : ℕ) (plan : ℕ → G.Vertex)
    (H : HistoryEngine.coversBudget G.Edge m plan) :
    (G.generateFrom m plan).length ≤ min m G.numberVertices := by
  obtain ⟨T,L,_⟩ := (G.checkHistory_iff _ _).mp (G.generateFrom_ok m plan H)
  refine Nat.le_min.mpr ⟨T,?_⟩
  rw [← G.explicitVertices_length]
  exact HistoryEngine.legal_length_le L _ G.mem_explicitVertices

theorem record_history_checks {m : ℕ} (default : G.Vertex) {L : List G.Record}
    (H : G.RecordCover m L) :
    G.checkHistory m (G.generateFrom m (G.planFrom m default L))=true :=
  G.generateFrom_ok _ _ (G.recovery_covers (G.records_recover default H))

#print axioms checkHistory_iff
#print axioms record_history_checks
end BurningVerified.Corridors
