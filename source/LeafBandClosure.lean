import LeafLinear
import ThinOriginal
import BandBounds

namespace BurningVerified.LeafBounds
open Classical SimpleGraph Symbolic
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Construct the actual canonical corridor model, including a checked
    graph isomorphism, and bound the independent integer-variable count
    directly in terms of the maximum number of leaves. -/
theorem linear_corridor_nontrivial [Nontrivial V] (G : SimpleGraph V)
    (conn : G.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ h+13≤10*maxLeaves G ∧
      2*c ≤ h*maxLeaves G ∧
      C.longCount+1 ≤ maxLeaves G+h ∧
      h+C.longCount+27 ≤ 21*maxLeaves G ∧
      (∀ a b, C.Edge a b ↔ G.Adj (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
        BandAffineFeasible C m := by
  let anchor : V := Classical.choice conn.nonempty
  let M := DartCorridors.canonical G.Adj anchor
  let D := M.collapsed G.symm
  let _ : Fintype (M.Chain G.symm) := Fintype.ofFinite _
  let em := (Fintype.equivFin M.Marker).symm
  let ec := (Fintype.equivFin (M.Chain G.symm)).symm
  have ma : anchor ∈ M.marked := DartCorridors.anchor_mem G.Adj anchor
  have covered : M.CoversComponents := fun v => ⟨anchor,ma,connected_at G conn anchor v⟩
  have ir : ∀ v, ¬ G.Adj v v := fun _ e => e.ne rfl
  let ei := M.vertexEquiv G.symm ir covered
  let iso := (D.reindexVertex em ec).trans ei
  let C := D.reindex em ec
  have pos : 0<Fintype.card M.Marker := Fintype.card_pos_iff.mpr ⟨⟨anchor,ma⟩⟩
  have hb : Fintype.card M.Marker+13 ≤ 10*maxLeaves G := by
    change Fintype.card ↥M.marked+13 ≤ _
    rw [Fintype.card_coe]
    exact canonicalMarks_linear G conn anchor
  have edges (a b : C.Vertex) : C.Edge a b ↔ G.Adj (iso a) (iso b) :=
    (D.reindex_edge em ec a b).trans (M.adjacency_iff G.symm ir covered _ _)
  have cir : ∀ x, ¬C.Edge x x := fun x E => ir _ ((edges _ _).mp E)
  let I : C.fullGraph cir ≃g G := ⟨iso,(edges _ _).symm⟩
  have L := C.longCount_leaves cir (I.connected_iff.mpr conn)
  rw [maxLeaves_graphIso I] at L
  have cL : 2*Fintype.card (M.Chain G.symm) ≤ Fintype.card M.Marker*maxLeaves G := by
    rw [M.count_corridors G.symm ir]
    simp only [neighbor_degree]
    calc
      _ ≤ ∑ _a : M.Marker, maxLeaves G := by
        apply Finset.sum_le_sum
        intro a _
        exact degree_le_upper G conn (maxLeaves_upper G) a.val
      _ = _ := by simp [Nat.mul_comm]
  have pL : C.longCount+1 ≤ maxLeaves G+Fintype.card M.Marker := by omega
  refine ⟨_,_,C,iso,pos,hb,cL,pL,by omega,edges,?_⟩
  intro m
  exact (burns_iff_equiv iso edges m).symm.trans
    (corridor_burning_band_affine_iff C (.mark ⟨0,pos⟩))

theorem linear_corridor_connected (G : SimpleGraph V) (conn : G.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ h+C.longCount≤21*maxLeaves G+1 ∧
      (∀ a b, C.Edge a b ↔ G.Adj (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
        BandAffineFeasible C m := by
  cases subsingleton_or_nontrivial V with
  | inr nontrivial =>
    let _ := nontrivial
    obtain ⟨h,c,C,iso,P,_,_,_,L,E,H⟩ := linear_corridor_nontrivial G conn
    exact ⟨h,c,C,iso,P,by omega,E,H⟩
  | inl trivial =>
    let _ := trivial
    let root : V := Classical.choice conn.nonempty
    let _ := point_subsingleton
    let E : pointCorridors.Vertex ≃ V :=
      Equiv.ofBijective (fun _ => root) ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun v => ⟨Sum.inl 0,Subsingleton.elim root v⟩⟩
    have edges (a b : pointCorridors.Vertex) :
        pointCorridors.Edge a b ↔ G.Adj (E a) (E b) :=
      ⟨fun h => (point_edge_absurd h).elim,fun h => (h.ne (Subsingleton.elim _ _)).elim⟩
    have Z : pointCorridors.longCount=0 := Fintype.card_eq_zero_iff.mpr
      ⟨fun a => Fin.elim0 a.val⟩
    refine ⟨1,0,pointCorridors,E,by decide,by rw [Z]; omega,edges,?_⟩
    intro m
    exact (burns_iff_equiv E edges m).symm.trans
      (corridor_burning_band_affine_iff pointCorridors (.mark 0))

theorem bandVar_count (q p : ℕ) : Fintype.card (BandVar q p) = 2*q+3*p := by
  simp [BandVar,Key,Nat.mul_comm]

/-- The bounded model has at most 63L+3 integer coordinates per branch.
    Validating the model still means actual legal burning in the input graph. -/
theorem linear_width_burning (G : SimpleGraph V) (conn : G.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ (∀ q≤h, Fintype.card (BandVar q C.longCount)≤63*maxLeaves G+3) ∧
      (∀ a b, C.Edge a b ↔ G.Adj (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
        BandAffineFeasible C m := by
  obtain ⟨h,c,C,iso,H,B,E,M⟩ := linear_corridor_connected G conn
  refine ⟨h,c,C,iso,H,?_,E,M⟩
  intro q Q
  rw [bandVar_count]
  omega

#print axioms linear_width_burning
#print axioms linear_corridor_nontrivial
#print axioms linear_corridor_connected
end
end BurningVerified.LeafBounds
