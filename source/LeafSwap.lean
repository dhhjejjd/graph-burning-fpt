import LeafExtremal

namespace BurningVerified.LeafBounds
open Classical SimpleGraph Finset
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V]

def swapTree (T : SimpleGraph V) (u v a b : V) : SimpleGraph V :=
  (T ⊔ edge u v).deleteEdges {s(a,b)}

omit [Fintype V] in
theorem swap_le {G T : SimpleGraph V} (TG : T ≤ G)
    {u v a b : V} (E : G.Adj u v) : swapTree T u v a b ≤ G :=
  (show swapTree T u v a b ≤ T ⊔ edge u v from deleteEdges_le _).trans (sup_le TG ((edge_le_iff (G:=G)).mpr (Or.inr E)))

theorem swap_isTree {T : SimpleGraph V} (HT : T.IsTree)
    {u v a b : V} (N : u ≠ v) (new : ¬T.Adj u v)
    (P : T.Walk v u) (HP : P.IsPath) (M : s(a,b) ∈ P.edges) :
    (swapTree T u v a b).IsTree := by
  classical
  let J := T ⊔ edge u v
  let Q : J.Walk v u := P.mapLe le_sup_left
  have F (x y : V) (E : T.Adj x y) : J.Adj x y := (show T ≤ J from le_sup_left) E
  have E : J.Adj u v := (show edge u v ≤ J from le_sup_right) ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,N⟩)
  have BA : T.Adj a b := P.adj_of_mem_edges M
  have HJ : J.Adj a b := F _ _ BA
  have C : (Walk.cons E Q).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨HP.mapLe _,?_⟩
    dsimp [Q]
    rw [Walk.edges_mapLe_eq_edges]
    exact fun X => new (P.adj_of_mem_edges X)
  have Y : s(a,b) ∈ (Walk.cons E Q).edges := by
    simp only [Walk.edges_cons,List.mem_cons]
    exact Or.inr (by simpa [Q] using M)
  have br : ¬J.IsBridge s(a,b) := fun B => B.notMem_edges_of_isCycle C Y
  apply isTree_iff_connected_and_card.mpr
  refine ⟨(HT.connected.mono (show T ≤ J from le_sup_left)).connected_delete_edge_of_not_isBridge br,?_⟩
  change Nat.card (J.deleteEdges {s(a,b)}).edgeSet + 1 = Nat.card V
  have A := HT.card_edgeFinset
  have BJ : J.edgeFinset.card = T.edgeFinset.card + 1 := card_edgeFinset_sup_edge _ new N
  have AB : s(a,b) ∈ J.edgeFinset := mem_edgeFinset.mpr HJ
  have W : (J.deleteEdges {s(a,b)}).edgeFinset = J.edgeFinset.erase s(a,b) := by
    ext e
    simp [edgeSet_deleteEdges,and_comm]
  rw [Nat.card_eq_fintype_card,←edgeFinset_card,Nat.card_eq_fintype_card,W,
    Finset.card_erase_of_mem AB,BJ]
  omega

theorem degree_add_one_edge (T : SimpleGraph V) {u v : V}
    (N : u ≠ v) (new : ¬T.Adj u v) (x : V) :
    (T ⊔ edge u v).degree x = T.degree x + if x=u ∨ x=v then 1 else 0 := by
  classical
  by_cases X : x=u
  · subst x
    have E : (T ⊔ edge u v).neighborFinset u = insert v (T.neighborFinset u) := by
      ext y
      by_cases Y : y=v
      · simp [edge_adj,Y,N]
      · simp [edge_adj,Y,N]
    rw [←card_neighborFinset_eq_degree,E,Finset.card_insert_of_notMem]
    · simp
    · simpa using new
  · by_cases Y : x=v
    · subst x
      have E : (T ⊔ edge u v).neighborFinset v = insert u (T.neighborFinset v) := by
        ext y
        by_cases Y : y=u
        · simp [edge_adj,Y,N.symm]
        · simp [edge_adj,Y,N.symm]
      rw [←card_neighborFinset_eq_degree,E,Finset.card_insert_of_notMem]
      · simp
      · exact fun D => new ((show T.Adj v u by simpa using D).symm)
    · have E : (T ⊔ edge u v).neighborFinset x = T.neighborFinset x := by
        ext y
        simp [edge_adj,X,Y]
      rw [←card_neighborFinset_eq_degree,E]
      simp [X,Y]

theorem degree_delete_one_edge (T : SimpleGraph V) {a b : V}
    (old : T.Adj a b) (x : V) :
    (T.deleteEdges {s(a,b)}).degree x + (if x=a ∨ x=b then 1 else 0) = T.degree x := by
  classical
  have E (x y : V) : s(x,y)=s(a,b) ↔ (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
    simpa only [Prod.mk.injEq,Prod.swap] using
      (Sym2.mk_eq_mk_iff (p:=(x,y)) (q:=(a,b)))
  by_cases X : x=a
  · subst x
    have J : (T.deleteEdges {s(a,b)}).neighborFinset a = (T.neighborFinset a).erase b := by
      ext y
      simp [deleteEdges_adj,E,old.ne,Finset.mem_erase,and_comm]
    rw [←card_neighborFinset_eq_degree,J,Finset.card_erase_of_mem (show b ∈ T.neighborFinset a by simpa using old)]
    simp
    have H := T.degree_pos_iff_exists_adj a |>.mpr ⟨b,old⟩
    omega
  · by_cases Y : x=b
    · subst x
      have J : (T.deleteEdges {s(a,b)}).neighborFinset b = (T.neighborFinset b).erase a := by
        ext y
        simp [deleteEdges_adj,E,old.ne.symm,Finset.mem_erase,and_comm]
      rw [←card_neighborFinset_eq_degree,J,Finset.card_erase_of_mem (show a ∈ T.neighborFinset b by simpa using old.symm)]
      simp
      have H := T.degree_pos_iff_exists_adj b |>.mpr ⟨a,old.symm⟩
      omega
    · have J : (T.deleteEdges {s(a,b)}).neighborFinset x = T.neighborFinset x := by
        ext y
        simp [deleteEdges_adj,E,X,Y]
      rw [←card_neighborFinset_eq_degree,J]
      simp [X,Y]

theorem degree_swap (T : SimpleGraph V) {u v a b : V} (N : u≠v)
    (new : ¬T.Adj u v) (old : T.Adj a b) (x : V) :
    (swapTree T u v a b).degree x + (if x=a ∨ x=b then 1 else 0) =
      T.degree x + (if x=u ∨ x=v then 1 else 0) := by
  unfold swapTree
  have C : (T ⊔ edge u v).Adj a b := Or.inl old
  calc
    _ = (T ⊔ edge u v).degree x := by
      convert degree_delete_one_edge _ C x using 4
    _ = _ := by
      convert degree_add_one_edge T N new x using 4

#print axioms swap_isTree
#print axioms degree_swap
end
end BurningVerified.LeafBounds
