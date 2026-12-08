import LargeGapBridge

namespace BurningVerified.Corridors
open BurningPartition

theorem capacity_budget_necessary {m p : ℕ} (S : Finset (Fin m))
    (D : Fin (p+1) → ℕ) (O : Fin (p+1) → Finset (Fin m))
    (avoid : ∀ e, Disjoint (O e) S)
    (sep : ∀ e f, e ≠ f → Disjoint (O e) (O f))
    (enough : ∀ e, D e ≤ ∑ r ∈ O e, capacity r) :
    ∑ e, D e ≤ m^2 - ∑ r ∈ S, capacity r := by
  classical
  have dis : (↑(Finset.univ : Finset (Fin (p+1))) : Set (Fin (p+1))).PairwiseDisjoint O :=
    fun a _ b _ ne => sep a b ne
  have sub : (Finset.univ : Finset (Fin (p+1))).biUnion O ⊆ Finset.univ \ S := by
    intro r hr
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hr
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, (Finset.disjoint_left.mp (avoid e)) he⟩
  calc
    _ ≤ ∑ e, ∑ r ∈ O e, capacity r := Finset.sum_le_sum (fun e _ => enough e)
    _ = ∑ r ∈ (Finset.univ : Finset (Fin (p+1))).biUnion O, capacity r :=
      (Finset.sum_biUnion dis).symm
    _ ≤ ∑ r ∈ Finset.univ \ S, capacity r := Finset.sum_le_sum_of_subset sub
    _ = _ := available_capacity S

/-- Existing radius groups, typically occupied by small gap demands. -/
def unavailable {m s : ℕ} (S : Finset (Fin m)) (T : Fin s → Finset (Fin m)) :
    Finset (Fin m) := S ∪ Finset.univ.biUnion T

theorem unavailable_weight {m s : ℕ} (S : Finset (Fin m)) (T : Fin s → Finset (Fin m))
    (avoid : ∀ e, Disjoint (T e) S)
    (sep : ∀ e f, e ≠ f → Disjoint (T e) (T f)) :
    ∑ r ∈ unavailable S T, capacity r =
      (∑ r ∈ S, capacity r) + ∑ e, ∑ r ∈ T e, capacity r := by
  classical
  have dis : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint T :=
    fun a _ b _ ne => sep a b ne
  have ds : Disjoint S (Finset.univ.biUnion T) := by
    apply Finset.disjoint_left.mpr
    intro r hs ht
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.disjoint_left.mp (avoid e)) he hs
  rw [unavailable,Finset.sum_union ds,Finset.sum_biUnion dis]

/-- Necessity and sufficiency after positive assignments to small gaps are
    fixed: the remaining large gaps can be handled without individual
    variables for any of their radii. -/
theorem mixed_capacity_iff {m s p : ℕ}
    (S : Finset (Fin m)) (T : Fin s → Finset (Fin m))
    (D : Fin (p+1) → ℕ) (n : ℕ)
    (K : admissible p (unavailable S T).card n) (large : ∀ e, (2^n)^2 ≤ D e)
    (tinyAvoid : ∀ e, Disjoint (T e) S)
    (tinySep : ∀ e f, e ≠ f → Disjoint (T e) (T f)) :
    (∃ O : Fin (p+1) → Finset (Fin m),
      (∀ e, Disjoint (O e) S) ∧
      (∀ e t, Disjoint (O e) (T t)) ∧
      (∀ e f, e ≠ f → Disjoint (O e) (O f)) ∧
      ∀ e, D e ≤ ∑ r ∈ O e, capacity r) ↔
    ∑ e, D e ≤ m^2 - ((∑ r ∈ S, capacity r) + ∑ e, ∑ r ∈ T e, capacity r) := by
  classical
  rw [← unavailable_weight S T tinyAvoid tinySep]
  constructor
  · rintro ⟨O,A,C,P,E⟩
    apply capacity_budget_necessary (unavailable S T) D O _ P E
    intro e
    apply Finset.disjoint_left.mpr
    intro r hr h
    rcases Finset.mem_union.mp h with hs | ht
    · exact (Finset.disjoint_left.mp (A e)) hr hs
    · obtain ⟨t,_,ht'⟩ := Finset.mem_biUnion.mp ht
      exact (Finset.disjoint_left.mp (C e t)) hr ht'
  · intro b
    obtain ⟨O,A,P,E⟩ := large_capacity_bins m p n (unavailable S T) D K large b
    refine ⟨O,?_,?_,P,E⟩
    · intro e
      exact (A e).mono_right (Finset.subset_union_left)
    · intro e t
      apply (A e).mono_right
      intro r h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ t,h⟩)

/-- From an arbitrary given cover, remove redundant actual radii. The
    previously proved odd-weight bound then gives floor(sqrt d) slots. -/
theorem thin_small_cover {m : ℕ} (A : Finset (Fin m)) (d : ℕ)
    (covers : d ≤ ∑ r ∈ A, capacity r) :
    ∃ T ⊆ A, d ≤ ∑ r ∈ T, capacity r ∧ T.card ≤ d.sqrt := by
  classical
  refine Finset.strongInductionOn (p := fun T =>
    d ≤ ∑ r ∈ T, capacity r →
      ∃ U ⊆ T, d ≤ ∑ r ∈ U, capacity r ∧ U.card ≤ d.sqrt) A ?_ covers
  intro T ih covers
  by_cases red : ∃ r ∈ T, d ≤ ∑ a ∈ T.erase r, capacity a
  · obtain ⟨r,hr,ok⟩ := red
    obtain ⟨U,sub,good,bound⟩ := ih _ (Finset.erase_ssubset hr) ok
    exact ⟨U,sub.trans (Finset.erase_subset r T),good,bound⟩
  · refine ⟨T,Finset.Subset.refl _,covers,?_⟩
    let f : Fin m ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    let V := T.map f
    have hs : d < (d.sqrt+1)^2 := by simpa [pow_two] using Nat.lt_succ_sqrt d
    have B := BurningRound7.minimal_cover_slots V d d.sqrt hs
      (by
        intro r hr
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hr
        change (∑ r ∈ (T.map f).erase (f a), (2*r+1)) < d
        rw [← Finset.map_erase,Finset.sum_map]
        exact lt_of_not_ge (fun E => red ⟨a,ha,E⟩))
    simpa [V] using B

theorem unavailable_card_bound {m s : ℕ} (S : Finset (Fin m))
    (T : Fin s → Finset (Fin m)) (cap : Fin s → ℕ)
    (small : ∀ e, (T e).card ≤ cap e) :
    (unavailable S T).card ≤ S.card + ∑ e, cap e := by
  classical
  calc
    _ ≤ S.card + (Finset.univ.biUnion T).card := Finset.card_union_le _ _
    _ ≤ S.card + ∑ e, (T e).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ S.card + ∑ e, cap e :=
      Nat.add_le_add_left (Finset.sum_le_sum (fun e _ => small e)) _

/-- A conservative count Q can be used before the concrete small radius
    slots are instantiated. -/
theorem mixed_capacity_with_upper_bound {m s p : ℕ}
    (S : Finset (Fin m)) (T : Fin s → Finset (Fin m))
    (D : Fin (p+1) → ℕ) (n Q : ℕ)
    (hq : (unavailable S T).card ≤ Q)
    (K : admissible p Q n) (large : ∀ e, (2^n)^2 ≤ D e)
    (tinyAvoid : ∀ e, Disjoint (T e) S)
    (tinySep : ∀ e f, e ≠ f → Disjoint (T e) (T f)) :
    (∃ O : Fin (p+1) → Finset (Fin m),
      (∀ e, Disjoint (O e) S) ∧
      (∀ e t, Disjoint (O e) (T t)) ∧
      (∀ e f, e ≠ f → Disjoint (O e) (O f)) ∧
      ∀ e, D e ≤ ∑ r ∈ O e, capacity r) ↔
    ∑ e, D e ≤ m^2 - ((∑ r ∈ S, capacity r) + ∑ e, ∑ r ∈ T e, capacity r) :=
  mixed_capacity_iff S T D n (admissible_mono le_rfl hq K) large tinyAvoid tinySep

#print axioms thin_small_cover
#print axioms unavailable_card_bound
#print axioms mixed_capacity_with_upper_bound
#print axioms mixed_capacity_iff
end BurningVerified.Corridors
