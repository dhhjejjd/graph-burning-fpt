import StarPacking
import Mathlib.Tactic.Ring

namespace BurningVerified.LeafBounds
set_option linter.unusedSectionVars false
open Classical SimpleGraph Finset
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

def highVertices : Finset V := univ.filter (fun v => 3 ≤ G.degree v)

theorem outside_degree_two {P : Finset (Star V)}
    (maximal : ∀ a, GoodStar G a → footprint a ⊆ univ → ¬ Disjoint (used P) (footprint a))
    {v : V} (out : v ∉ used P) :
    (G.neighborFinset v \ used P).card ≤ 2 := by
  by_contra! many
  obtain ⟨N,inside,N3⟩ := Finset.exists_subset_card_eq (n:=3) (by omega : 3 ≤ (G.neighborFinset v \ used P).card)
  let a : Star V := (v,N)
  have good : GoodStar G a := by
    refine ⟨?_,N3⟩
    intro u hu
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (inside hu)).1
  apply maximal a good (Finset.subset_univ _)
  apply Finset.disjoint_left.mpr
  intro z zU hz
  change z ∈ insert v N at hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact out zU
  · exact (Finset.mem_sdiff.mp (inside hz)).2 zU

def inNeighbors (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

theorem inNeighbors_eq (S : Finset V) (v : V) :
    inNeighbors G S v = G.neighborFinset v ∩ S := by
  ext u
  simp [inNeighbors,and_comm]

theorem degree_split (S : Finset V) (v : V) :
    G.degree v = (G.neighborFinset v \ S).card + (inNeighbors G S v).card := by
  rw [inNeighbors_eq,← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_sdiff_add_card_inter _ _).symm

/-- Both sides count the ordered incidences from A to S. -/
theorem cross_sum (A S : Finset V) :
    (∑ v ∈ A, (inNeighbors G S v).card) = ∑ u ∈ S, (inNeighbors G A u).card := by
  simp only [inNeighbors,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro v _
  have E : G.Adj v s ↔ G.Adj s v := ⟨fun e => e.symm,fun e => e.symm⟩
  simp [E]

theorem bridge_sum_bound (A S : Finset V) :
    (∑ v ∈ A, (inNeighbors G S v).card) ≤ ∑ u ∈ S, G.degree u := by
  rw [cross_sum]
  apply Finset.sum_le_sum
  intro u hu
  rw [← SimpleGraph.card_neighborFinset_eq_degree,inNeighbors_eq]
  exact Finset.card_le_card Finset.inter_subset_left

theorem high_bounds_of_packing [Nontrivial V] (conn : G.Connected)
    {L : ℕ} (upper : Upper G L) :
    (highVertices G).card ≤ 4*(L-2)*(L+1) ∧
    (∑ v ∈ highVertices G, G.degree v) ≤ 16*(L-2)*L := by
  obtain ⟨P,sep,good,maximal⟩ := maximal_packing_in G (Finset.univ : Finset V)
  let U := used P
  let A := highVertices G \ U
  have PL := packing_forces_leaves G conn upper P (fun a h => (good a h).1) sep
  have UC := used_card G P (fun a h => (good a h).1)
  have ub : U.card ≤ 4*(L-2) := by dsimp [U]; omega
  have deg (v : V) : G.degree v ≤ L := degree_le_upper G conn upper v
  have usum : (∑ v ∈ U, G.degree v) ≤ 4*(L-2)*L := by
    calc
      _ ≤ ∑ _v ∈ U, L := Finset.sum_le_sum (fun v _ => deg v)
      _ = U.card*L := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ub
  have pt (v) (hv : v ∈ A) : 1 ≤ (inNeighbors G U v).card ∧
      G.degree v ≤ 3*(inNeighbors G U v).card := by
    obtain ⟨hvH,hvU⟩ := Finset.mem_sdiff.mp hv
    have high : 3 ≤ G.degree v := by simpa [highVertices] using hvH
    have two := outside_degree_two G maximal hvU
    change (G.neighborFinset v \ U).card ≤ 2 at two
    have d := degree_split G U v
    omega
  have outC : A.card ≤ ∑ v ∈ U, G.degree v := by
    calc
      _ = ∑ _v ∈ A, (1:ℕ) := by simp
      _ ≤ ∑ v ∈ A, (inNeighbors G U v).card :=
        Finset.sum_le_sum (fun v hv => (pt v hv).1)
      _ ≤ _ := bridge_sum_bound G A U
  have outW : (∑ v ∈ A, G.degree v) ≤ 3*(∑ v ∈ U, G.degree v) := by
    calc
      _ ≤ ∑ v ∈ A, 3*(inNeighbors G U v).card :=
        Finset.sum_le_sum (fun v hv => (pt v hv).2)
      _ = 3*(∑ v ∈ A, (inNeighbors G U v).card) := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left 3 (bridge_sum_bound G A U)
  have inC : ((highVertices G) ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
  have splitC := Finset.card_sdiff_add_card_inter (highVertices G) U
  change A.card+((highVertices G) ∩ U).card=(highVertices G).card at splitC
  constructor
  · have R : 4*(L-2)*(L+1)=4*(L-2)*L+4*(L-2) := by rw [Nat.mul_add,Nat.mul_one]
    omega
  · have inW : (∑ v ∈ (highVertices G) ∩ U, G.degree v) ≤ ∑ v ∈ U, G.degree v :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by simp)
    have splitW := Finset.sum_sdiff
      (Finset.inter_subset_left : (highVertices G) ∩ U ⊆ highVertices G) (f:=fun v => G.degree v)
    have aeq : (highVertices G) \ ((highVertices G) ∩ U) = A := by
      ext v
      simp [A]
    rw [aeq] at splitW
    have R : 16*(L-2)*L=4*(4*(L-2)*L) := by ring
    rw [R]
    omega

theorem native_leaves_le [Nontrivial V] (conn : G.Connected)
    {L : ℕ} (upper : Upper G L) : (leafVertices G).card ≤ L := by
  obtain ⟨T,le,tree⟩ := conn.exists_isTree_le
  have sub : leafVertices G ⊆ leafVertices T := by
    intro v hv
    have one : G.degree v=1 := by simpa [leafVertices] using hv
    have P := tree.connected.preconnected.degree_pos_of_nontrivial v
    have D : T.degree v ≤ G.degree v := T.degree_le_of_le le
    have eq : T.degree v=1 := by omega
    simp [leafVertices,eq]
  exact (Finset.card_le_card sub).trans (upper T le tree)

theorem non_two_bound [Nontrivial V] (conn : G.Connected)
    {L : ℕ} (upper : Upper G L) :
    let N := univ.filter (fun v => G.degree v≠2)
    N.card ≤ L+4*(L-2)*(L+1) ∧
      (∑ v ∈ N, G.degree v) ≤ L+16*(L-2)*L := by
  let N := univ.filter (fun v => G.degree v≠2)
  have E : N = leafVertices G ∪ highVertices G := by
    ext v
    have P := conn.preconnected.degree_pos_of_nontrivial v
    simp [N,leafVertices,highVertices]
    omega
  have sep : Disjoint (leafVertices G) (highVertices G) := by
    apply Finset.disjoint_left.mpr
    intro v h j
    simp [leafVertices,highVertices] at h j
    omega
  have Lc := native_leaves_le G conn upper
  have H := high_bounds_of_packing G conn upper
  have lsum : (∑ v ∈ leafVertices G, G.degree v) = (leafVertices G).card := by
    calc
      _ = ∑ _v ∈ leafVertices G, (1:ℕ) := Finset.sum_congr rfl
        (fun v hv => by simpa [leafVertices] using hv)
      _ = _ := by simp
  change N.card ≤ _ ∧ (∑ v ∈ N, G.degree v) ≤ _
  rw [E,Finset.sum_union sep,lsum]
  exact ⟨le_trans (Finset.card_union_le _ _) (Nat.add_le_add Lc H.1),Nat.add_le_add Lc H.2⟩

#print axioms high_bounds_of_packing
#print axioms non_two_bound
end
end BurningVerified.LeafBounds
