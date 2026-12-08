import MaxLeafCorridors

namespace BurningVerified.LeafBounds
set_option linter.unusedSectionVars false
open Classical SimpleGraph
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem maxLeaves_at_least_two [Nontrivial V] (conn : G.Connected) :
    2 ≤ maxLeaves G := by
  obtain ⟨T,le,tree⟩ := conn.exists_isTree_le
  have e := tree_leaf_identity T tree
  have h := maxLeaves_upper G T le tree
  omega

def pointCorridors : Corridors (Fin 1) (Fin 0) :=
  ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun c => (Nat.not_lt_zero _ c.isLt).elim⟩

theorem point_edge_absurd {u v : pointCorridors.Vertex} (a : pointCorridors.Edge u v) : False := by
  cases a with
  | fwd e _ _ => exact Fin.elim0 e
  | bwd e _ _ => exact Fin.elim0 e

theorem point_subsingleton : Subsingleton pointCorridors.Vertex := by
  constructor
  intro a b
  rcases a with x | ⟨e,i⟩
  · rcases b with y | ⟨e,j⟩
    · congr
      exact Subsingleton.elim x y
    · exact Fin.elim0 e
  · exact Fin.elim0 e

/-- The same quadratic bounds cover connected one-vertex graphs without
    using the nontrivial tree leaf identity for that case. -/
theorem bounded_corridor_connected (conn : G.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ h≤markBound (maxLeaves G) ∧ 2*c≤portBound (maxLeaves G) ∧
      (∀ a b, C.Edge a b ↔ G.Adj (iso a) (iso b)) ∧
      ∀ m,
        (∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
        ∃ (B : Fin m → C.Home) (S : Finset (Fin m)) (owner : Fin m → Option (Fin c)),
          C.DirectForm B S owner := by
  cases subsingleton_or_nontrivial V with
  | inr nontrivial =>
    letI := nontrivial
    exact bounded_corridor_normal_form G conn
  | inl trivial =>
    letI := trivial
    let root : V := Classical.choice conn.nonempty
    letI := point_subsingleton
    let E : pointCorridors.Vertex ≃ V :=
      Equiv.ofBijective (fun _ => root) ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun v => ⟨Sum.inl 0,Subsingleton.elim root v⟩⟩
    have edges (a b : pointCorridors.Vertex) :
        pointCorridors.Edge a b ↔ G.Adj (E a) (E b) :=
      ⟨fun h => (point_edge_absurd h).elim,fun h => (h.ne (Subsingleton.elim _ _)).elim⟩
    refine ⟨1,0,pointCorridors,E,by decide,by simp [markBound],by simp,edges,?_⟩
    intro m
    exact (burns_iff_equiv E edges m).symm.trans (pointCorridors.direct_form_iff (.inl 0))

#print axioms bounded_corridor_connected
end
end BurningVerified.LeafBounds
