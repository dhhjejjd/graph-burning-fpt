import LeafLocal
import MaxLeafCorridors

namespace BurningVerified.LeafBounds
open Classical SimpleGraph Finset
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V]

def junctions (T : SimpleGraph V) : Finset V := Finset.univ.filter fun v => T.degree v≠2

def straightArm (T : SimpleGraph V) (u w : V) : Finset V :=
  if T.degree w=2 then insert w ((T.neighborFinset w).erase u) else ∅

def nearJunction (T : SimpleGraph V) : Finset V :=
  junctions T ∪ (junctions T).biUnion
    (fun u => (T.neighborFinset u).biUnion (straightArm T u))

theorem straightArm_count (T : SimpleGraph V) {u w : V} (A : T.Adj u w) :
    (straightArm T u w).card ≤ 2 := by
  unfold straightArm
  split
  next E =>
    have K : u ∈ T.neighborFinset w := (mem_neighborFinset (G:=T) (v:=w) u).mpr A.symm
    calc
      _ ≤ ((T.neighborFinset w).erase u).card+1 := Finset.card_insert_le _ _
      _ = 2 := by rw [Finset.card_erase_of_mem K,card_neighborFinset_eq_degree,E]
  next => simp

theorem nearJunction_count (T : SimpleGraph V) :
    (nearJunction T).card ≤ (junctions T).card+2*∑ u∈junctions T, T.degree u := by
  have K (u : V) : ((T.neighborFinset u).biUnion (straightArm T u)).card≤2*T.degree u := by
    calc
      _ ≤ ∑ w∈T.neighborFinset u, (straightArm T u w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w∈T.neighborFinset u, (2:ℕ) :=
        Finset.sum_le_sum (fun w M => straightArm_count T ((mem_neighborFinset (G:=T) (v:=u) w).mp M))
      _ = _ := by simp [Nat.mul_comm]
  unfold nearJunction
  calc
    _ ≤ (junctions T).card + ((junctions T).biUnion
        fun u => (T.neighborFinset u).biUnion (straightArm T u)).card := Finset.card_union_le _ _
    _ ≤ (junctions T).card +
        ∑ u∈junctions T, ((T.neighborFinset u).biUnion (straightArm T u)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (junctions T).card + ∑ u∈junctions T, 2*T.degree u :=
          Nat.add_le_add_left (Finset.sum_le_sum (fun u _ => K u)) _
    _ = _ := by rw [Finset.mul_sum]

theorem junction_count_data [Nontrivial V] (T : SimpleGraph V) (ht : T.IsTree) :
    (junctions T).card ≤ leaves T + excess T ∧
      (∑ v ∈ junctions T, T.degree v) + leaves T = 2*(junctions T).card + excess T := by
  have P (x : V) := ht.connected.preconnected.degree_pos_of_nontrivial x
  have J (x : V) (X : x ∈ junctions T) : T.degree x ≠ 2 := by simpa [junctions] using X
  have Leaf : (∑ x∈junctions T, if T.degree x=1 then (1:ℕ) else 0)=leaves T := by
    rw [leaves_as_sum]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ N
    have E : T.degree x=2 := by simpa [junctions] using N
    simp [E]
  have Excess : (∑ x∈junctions T, (T.degree x-2))=excess T := by
    unfold excess
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ N
    have E : T.degree x=2 := by simpa [junctions] using N
    simp [E]
  constructor
  · have One : (∑ _x∈junctions T, (1:ℕ)) = (junctions T).card := by simp
    rw [←Leaf,←Excess,←Finset.sum_add_distrib,←One]
    apply Finset.sum_le_sum
    intro x X
    have D := P x
    have K := J x X
    split <;> omega
  · rw [←Leaf,←Excess,←Finset.sum_add_distrib]
    have C : (∑ _v ∈ junctions T, (2:ℕ)) = 2*(junctions T).card := by simp [Nat.mul_comm]
    rw [←C,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have D := P x
    split <;> omega

theorem high_near_maxTree [Nontrivial V] {G T : SimpleGraph V} (TG : T ≤ G)
    (tree : T.IsTree) (best : leaves T = maxLeaves G) :
    junctions G ⊆ nearJunction T := by
  intro v M
  by_cases J : T.degree v≠2
  · exact Finset.mem_union_left _ (by simp [junctions,J])
  have V2 := not_not.mp J
  have A : 2<G.degree v := by
    have B := T.degree_le_of_le TG (v:=v)
    have C : G.degree v≠2 := by simpa [junctions] using M
    omega
  apply Finset.mem_union_right
  rcases two_near_junction TG tree best V2 A with ⟨w,E,W⟩ | ⟨w,z,E,W,E',Z⟩
  · apply Finset.mem_biUnion.mpr
    refine ⟨w,by simp [junctions,W], Finset.mem_biUnion.mpr ⟨v,?_,?_⟩⟩
    · exact (mem_neighborFinset (G:=T) (v:=w) v).mpr E.symm
    · simp [straightArm,V2]
  · apply Finset.mem_biUnion.mpr
    refine ⟨z,by simp [junctions,Z], Finset.mem_biUnion.mpr ⟨w,?_,?_⟩⟩
    · exact (mem_neighborFinset (G:=T) (v:=z) w).mpr E'.symm
    · have N : v≠z := fun H => Z (H ▸ V2)
      simp [straightArm,W,N,E.symm]

/-- A self-contained linear bound on the actual non-two-degree vertices.
    It is independent of any graph-compression input witness. -/
theorem junctions_linear [Nontrivial V] (G : SimpleGraph V) (conn : G.Connected) :
    (junctions G).card + 14 ≤ 10*maxLeaves G := by
  obtain ⟨T,TG,tree,best⟩ := maxLeaves_attained G conn
  have K := (Finset.card_le_card (high_near_maxTree TG tree best)).trans (nearJunction_count T)
  have ⟨A,B⟩ := junction_count_data T tree
  have C := tree_leaf_identity T tree
  omega

theorem canonicalMarks_linear [Nontrivial V] [DecidableEq V] (G : SimpleGraph V)
    (conn : G.Connected) (a : V) :
    (DartCorridors.canonicalMarks G.Adj a).card + 13 ≤ 10*maxLeaves G := by
  have A : DartCorridors.canonicalMarks G.Adj a = insert a (junctions G) := by
    simp [DartCorridors.canonicalMarks,junctions,neighbor_degree]
  have B := junctions_linear G conn
  have C := Finset.card_insert_le a (junctions G)
  rw [A]
  omega

#print axioms junction_count_data
#print axioms junctions_linear
#print axioms canonicalMarks_linear
end
end BurningVerified.LeafBounds
