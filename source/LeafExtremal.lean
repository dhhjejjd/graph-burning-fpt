import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace BurningVerified.LeafBounds
open Classical SimpleGraph Finset
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V)

def leafVertices : Finset V := univ.filter (fun v => G.degree v=1)

def leaves : ℕ := (leafVertices G).card

def excess : ℕ := ∑ v, (G.degree v-2)

theorem leaves_as_sum : leaves G = ∑ v, if G.degree v=1 then 1 else 0 := by
  exact Finset.card_filter _ _

theorem tree_leaf_identity [Nontrivial V] (T : SimpleGraph V) (ht : T.IsTree) :
    leaves T = 2 + excess T := by
  have pv (v : V) := ht.connected.preconnected.degree_pos_of_nontrivial v
  have ee := ht.card_edgeFinset
  have hN : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have deg := T.sum_degrees_eq_twice_card_edges
  have eq : (∑ v, T.degree v) + leaves T = 2*Fintype.card V + excess T := by
    rw [leaves_as_sum,excess,← Finset.sum_add_distrib]
    have C : (∑ _v : V, (2:ℕ)) = 2*Fintype.card V := by simp [Nat.mul_comm]
    rw [← C,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have p := pv v
    by_cases b : T.degree v=1 <;> simp [b] <;> omega
  omega

/-- An upper bound on actual spanning-tree leaf counts, with no special
graph representation and no algorithm-dependent definition of leaves. -/
def Upper (L : ℕ) : Prop :=
  ∀ T : SimpleGraph V, T ≤ G → T.IsTree → leaves T ≤ L

theorem upper_exists : ∃ L, Upper G L :=
  ⟨Fintype.card V,fun T _ _ => by
    exact (Finset.card_le_card (Finset.subset_univ (leafVertices T))).trans (by simp)⟩

def maxLeaves : ℕ := Nat.find (upper_exists G)

theorem maxLeaves_upper : Upper G (maxLeaves G) := Nat.find_spec (upper_exists G)

theorem maxLeaves_min {L : ℕ} (H : Upper G L) : maxLeaves G ≤ L :=
  Nat.find_min' (upper_exists G) H

theorem maxLeaves_attained (conn : G.Connected) :
    ∃ T ≤ G, T.IsTree ∧ leaves T = maxLeaves G := by
  by_cases z : maxLeaves G = 0
  · obtain ⟨T,le,tree⟩ := conn.exists_isTree_le
    exact ⟨T,le,tree,Nat.le_antisymm (maxLeaves_upper G T le tree) (by omega)⟩
  · by_contra! h
    have U : Upper G (maxLeaves G-1) := by
      intro T le tree
      have L := maxLeaves_upper G T le tree
      have N := h T le tree
      omega
    have b := maxLeaves_min G U
    omega

theorem excess_mono {H T : SimpleGraph V} (le : H ≤ T) :
    excess H ≤ excess T := by
  exact Finset.sum_le_sum (fun v _ => Nat.sub_le_sub_right (H.degree_le_of_le le) 2)

/-- Forest extension plus the tree leaf identity: degree excess retained
    in any given forest forces at least that many leaves, plus two. -/
theorem forest_excess_bound [Nontrivial V] (conn : G.Connected)
    {L : ℕ} (M : Upper G L) (H : SimpleGraph V) (sub : H≤G) (ac : H.IsAcyclic) :
    2+excess H ≤ L := by
  obtain ⟨T,hst,st,tree⟩ := conn.exists_isTree_le_of_le_of_isAcyclic sub ac
  have A := tree_leaf_identity T tree
  have B := M T st tree
  have X := excess_mono hst
  omega

theorem card_centers_le_excess (H : SimpleGraph V) (C : Finset V)
    (degree3 : ∀ v∈C, 3 ≤ H.degree v) : C.card ≤ excess H := by
  calc
    _ = ∑ _v ∈ C, (1:ℕ) := by simp
    _ ≤ ∑ v ∈ C, (H.degree v-2) :=
      Finset.sum_le_sum (fun v hv => by have J := degree3 v hv; omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)

theorem leaf_adj_unique (H : SimpleGraph V) {u v x : V}
    (de : H.degree u=1) (one : H.Adj u v) (two : H.Adj u x) : x=v := by
  obtain ⟨y,_,unique⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp de)
  exact (unique x two).trans (unique v one).symm

theorem leaf_bridge (H : SimpleGraph V) {u v : V} (edge : H.Adj u v) (d : H.degree u=1) :
    H.IsBridge s(u,v) := by
  rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
  intro w
  cases w with
  | nil => exact (edge.ne rfl).elim
  | @cons _ x _ first rest =>
    have eq : x=v := leaf_adj_unique H d edge first
    subst x
    simp

theorem acyclic_of_leaf_edges (H : SimpleGraph V)
    (leafEnd : ∀ u v, H.Adj u v → H.degree u=1 ∨ H.degree v=1) : H.IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v h
  rcases leafEnd u v h with a | b
  · exact leaf_bridge H h a
  · have B := leaf_bridge H h.symm b
    simpa only [Sym2.eq_swap] using B

#print axioms tree_leaf_identity
#print axioms maxLeaves_attained
#print axioms forest_excess_bound
#print axioms acyclic_of_leaf_edges
end
end BurningVerified.LeafBounds
