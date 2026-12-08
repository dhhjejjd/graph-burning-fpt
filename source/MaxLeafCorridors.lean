import HighDegreeBound
import CorridorCounts
import FiniteCorridors
import CapacityEncoding

namespace BurningVerified.LeafBounds
set_option linter.unusedSectionVars false
open Classical SimpleGraph
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem original_walk {u v : V} (w : G.Walk u v) :
    BurningVerified.Walk G.Adj u v w.length := by
  induction w with
  | nil => exact .nil _
  | cons e _ ih => exact .step e ih

theorem connected_at (conn : G.Connected) (anchor : V) (v : V) :
    ∃ n, BurningVerified.Walk G.Adj v anchor n := by
  obtain ⟨w⟩ := conn.preconnected v anchor
  exact ⟨w.length,original_walk G w⟩

theorem neighbor_agrees (v : V) :
    DartCorridors.neighbors G.Adj v = G.neighborFinset v := by
  ext x
  simp

theorem neighbor_degree (v : V) : (DartCorridors.neighbors G.Adj v).card = G.degree v := by
  rw [neighbor_agrees,SimpleGraph.card_neighborFinset_eq_degree]

def markBound (L : ℕ) : ℕ := L+4*(L-2)*(L+1)+1

def portBound (L : ℕ) : ℕ := L+16*(L-2)*L+2

theorem canonical_mark_bounds [Nontrivial V] (conn : G.Connected) (anchor : V)
    {L : ℕ} (upper : Upper G L) :
    let M := DartCorridors.canonicalMarks G.Adj anchor
    M.card ≤ markBound L ∧
      (∑ v ∈ M, G.degree v) ≤ portBound L := by
  let N := Finset.univ.filter (fun v : V => G.degree v ≠ 2)
  have B := non_two_bound G conn upper
  have A : DartCorridors.canonicalMarks G.Adj anchor = insert anchor N := by
    simp [DartCorridors.canonicalMarks,N,neighbor_degree]
  change (DartCorridors.canonicalMarks G.Adj anchor).card ≤ markBound L ∧
    (∑ v ∈ DartCorridors.canonicalMarks G.Adj anchor, G.degree v) ≤ portBound L
  rw [A]
  constructor
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right B.1 _)
  · by_cases h : anchor ∈ N
    · rw [Finset.insert_eq_of_mem h]
      exact B.2.trans (by simp [portBound])
    · have A2 : G.degree anchor = 2 := by simpa [N] using h
      rw [Finset.sum_insert h,A2]
      have W := B.2
      change (∑ v ∈ N, G.degree v) ≤ L+16*(L-2)*L at W
      unfold portBound
      omega

/-- For a connected, nontrivial finite simple graph with maximum spanning
    tree leaf count L, the exact burning normal form can be chosen with
    quadratically many markers and corridors. No parameter theorem is an
    additional hypothesis. -/
theorem bounded_corridor_normal_form [Nontrivial V] (conn : G.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ h≤markBound (maxLeaves G) ∧ 2*c≤portBound (maxLeaves G) ∧
      (∀ a b, C.Edge a b ↔ G.Adj (iso a) (iso b)) ∧
      ∀ m,
        (∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
        ∃ (B : Fin m → C.Home) (S : Finset (Fin m)) (owner : Fin m → Option (Fin c)),
          C.DirectForm B S owner := by
  classical
  let anchor : V := Classical.choice inferInstance
  let M := DartCorridors.canonical G.Adj anchor
  let D := M.collapsed G.symm
  letI : Fintype (M.Chain G.symm) := Fintype.ofFinite _
  let em := (Fintype.equivFin M.Marker).symm
  let ec := (Fintype.equivFin (M.Chain G.symm)).symm
  have ma : anchor ∈ M.marked := DartCorridors.anchor_mem G.Adj anchor
  have covered : M.CoversComponents := fun v => ⟨anchor,ma,connected_at G conn anchor v⟩
  have ir : ∀ v, ¬ G.Adj v v := fun _ e => e.ne rfl
  let ei := M.vertexEquiv G.symm ir covered
  let iso := (D.reindexVertex em ec).trans ei
  have pos : 0<Fintype.card M.Marker := Fintype.card_pos_iff.mpr ⟨⟨anchor,ma⟩⟩
  have hb : Fintype.card M.Marker ≤ markBound (maxLeaves G) := by
    change Fintype.card ↥M.marked ≤ _
    rw [Fintype.card_coe]
    exact (canonical_mark_bounds G conn anchor (maxLeaves_upper G)).1
  have cb : 2*Fintype.card (M.Chain G.symm) ≤ portBound (maxLeaves G) := by
    rw [M.count_corridors G.symm ir]
    simp only [neighbor_degree]
    change (∑ a : ↥M.marked, G.degree a.val) ≤ _
    rw [Finset.sum_coe_sort M.marked (fun v : V => G.degree v)]
    exact (canonical_mark_bounds G conn anchor (maxLeaves_upper G)).2
  have edges (a b : (D.reindex em ec).Vertex) :
      (D.reindex em ec).Edge a b ↔ G.Adj (iso a) (iso b) :=
    (D.reindex_edge em ec a b).trans (M.adjacency_iff G.symm ir covered _ _)
  refine ⟨_,_,D.reindex em ec,iso,pos,hb,cb,edges,?_⟩
  intro m
  exact (burns_iff_equiv iso edges m).symm.trans ((D.reindex em ec).direct_form_iff (iso.symm anchor))

#print axioms canonical_mark_bounds
#print axioms bounded_corridor_normal_form
end
end BurningVerified.LeafBounds
