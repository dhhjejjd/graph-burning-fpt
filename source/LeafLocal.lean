import LeafSwap

namespace BurningVerified.LeafBounds
open Classical SimpleGraph Finset
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [Nontrivial V]

theorem no_swap_through_two {G T : SimpleGraph V} (TG : T ≤ G) (tree : T.IsTree)
    (best : leaves T = maxLeaves G) {u v w : V} (orig : G.Adj u v) (fresh : ¬T.Adj u v)
    (P : T.Walk v u) (Ppath : P.IsPath) (pvw : T.Adj v w)
    (M : s(v,w) ∈ P.edges) (w2 : T.degree w=2) (high : 2≤T.degree u) : False := by
  classical
  have A := orig.ne
  have B := pvw.ne
  have C : w ≠ u := fun E => fresh (E ▸ pvw.symm)
  let K := swapTree T u v v w
  have D (x) := degree_swap T A fresh pvw x
  have better : excess T < excess K := by
    apply Finset.sum_lt_sum
    · intro x _
      have W := D x
      change K.degree x + _ = _ at W
      by_cases E : x=u
      · subst x
        simp [A,C.symm] at W
        omega
      · by_cases F : x=v
        · subst x
          simp [A.symm,B] at W
          omega
        · by_cases H : x=w
          · subst x
            simp [C,B.symm,w2] at W
            omega
          · simp [E,F,H] at W
            omega
    · refine ⟨u,Finset.mem_univ _,?_⟩
      have W := D u
      change K.degree u + _ = _ at W
      simp [A,C.symm] at W
      omega
  have ktree : K.IsTree := swap_isTree tree A fresh P Ppath M
  have bound := maxLeaves_upper G K (swap_le TG orig) ktree
  rw [← best,tree_leaf_identity T tree] at bound
  rw [tree_leaf_identity K ktree] at bound
  omega

theorem no_swap_through_two_two {G T : SimpleGraph V} (TG : T ≤ G) (tree : T.IsTree)
    (best : leaves T = maxLeaves G) {u v w z : V} (orig : G.Adj u v) (fresh : ¬T.Adj u v)
    (P : T.Walk v u) (Ppath : P.IsPath) (pwz : T.Adj w z) (M : s(w,z) ∈ P.edges)
    (uv : T.degree v=2) (w2 : T.degree w=2) (z2 : T.degree z=2) (one : T.degree u=1)
    (wv : w≠v) (zv : z≠v) : False := by
  classical
  have A := orig.ne
  have wu : w≠u := fun E => by rw [E,one] at w2; omega
  have zu : z≠u := fun E => by rw [E,one] at z2; omega
  let K := swapTree T u v w z
  have D (x) := degree_swap T A fresh pwz x
  have better : excess T < excess K := by
    apply Finset.sum_lt_sum
    · intro x _
      have W := D x
      change K.degree x + _ = _ at W
      by_cases E : x=u
      · subst x
        simp [A,wu.symm,zu.symm,one] at W
        omega
      · by_cases F : x=v
        · subst x
          simp [A.symm,wv.symm,zv.symm,uv] at W
          omega
        · by_cases H : x=w
          · subst x
            simp [wu,wv,pwz.ne,w2] at W
            omega
          · by_cases J : x=z
            · subst x
              simp [zu,zv,pwz.ne.symm,z2] at W
              omega
            · simp [E,F,H,J] at W
              omega
    · refine ⟨v,Finset.mem_univ _,?_⟩
      have W := D v
      change K.degree v + _ = _ at W
      simp [A.symm,wv.symm,zv.symm,uv] at W
      omega
  have ktree : K.IsTree := swap_isTree tree A fresh P Ppath M
  have bound := maxLeaves_upper G K (swap_le TG orig) ktree
  rw [← best,tree_leaf_identity T tree] at bound
  rw [tree_leaf_identity K ktree] at bound
  omega

/-- For a vertex which is degree two in the extremal tree but has an extra
    incident graph edge, the first two steps of the corresponding tree
    path already encounter a vertex of degree different from two. -/
theorem two_near_junction {G T : SimpleGraph V} (TG : T ≤ G) (tree : T.IsTree)
    (best : leaves T = maxLeaves G) {v : V} (v2 : T.degree v=2) (big : 2<G.degree v) :
    (∃ w, T.Adj v w ∧ T.degree w≠2) ∨
    ∃ w z, T.Adj v w ∧ T.degree w=2 ∧ T.Adj w z ∧ T.degree z≠2 := by
  classical
  have E : ∃ u, G.Adj u v ∧ ¬T.Adj u v := by
    by_contra! H
    have B : G.neighborFinset v ⊆ T.neighborFinset v := by
      intro u U
      have K : G.Adj v u := by simpa using U
      simpa using (H _ K.symm).symm
    have C := Finset.card_le_card B
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at C
    omega
  obtain ⟨u,orig,fresh⟩ := E
  obtain ⟨P,HP⟩ := tree.connected.exists_isPath v u
  cases P with
  | nil => exact (orig.ne rfl).elim
  | @cons _ w _ e rest =>
    by_cases W : T.degree w≠2
    · exact Or.inl ⟨w,e,W⟩
    · have W' : T.degree w=2 := not_not.mp W
      by_cases U : 2 ≤ T.degree u
      · exact (no_swap_through_two TG tree best orig fresh (Walk.cons e rest) HP e (by simp) W' U).elim
      · have N : T.degree u=1 := by
          have L := tree.connected.preconnected.degree_pos_of_nontrivial u
          omega
        cases rest with
        | nil => exact (fresh e.symm).elim
        | @cons _ z _ e' tail =>
          by_cases Z : T.degree z≠2
          · exact Or.inr ⟨w,z,e,W',e',Z⟩
          · have zv : z≠v := by
              intro J
              have X := (Walk.cons_isPath_iff e _).mp HP
              apply X.2
              rw [← J]
              simp
            exact (no_swap_through_two_two TG tree best orig fresh
              (Walk.cons e (Walk.cons e' tail)) HP e' (by simp) v2 W' (not_not.mp Z) N e.ne.symm zv).elim

#print axioms no_swap_through_two
#print axioms no_swap_through_two_two
#print axioms two_near_junction
end
end BurningVerified.LeafBounds
