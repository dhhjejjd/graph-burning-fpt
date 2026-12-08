import LeafExtremal

namespace BurningVerified.LeafBounds
set_option linter.unusedSectionVars false
open Classical SimpleGraph Finset
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

abbrev Star (V : Type*) := V × Finset V

def footprint (a : Star V) : Finset V := insert a.1 a.2

def Spokes (a : Star V) : Prop := ∀ v∈a.2, G.Adj a.1 v

def GoodStar (a : Star V) : Prop := Spokes G a ∧ a.2.card=3

def Separate (P : Finset (Star V)) : Prop :=
  ∀ a∈P, ∀ b∈P, a≠b → Disjoint (footprint a) (footprint b)

def used (P : Finset (Star V)) : Finset V := P.biUnion footprint

theorem center_not_spoke {a : Star V} (ok : Spokes G a) : a.1 ∉ a.2 :=
  fun H => (ok a.1 H).ne rfl

theorem footprint_card {a : Star V} (ok : GoodStar G a) : (footprint a).card=4 := by
  rw [footprint,Finset.card_insert_of_notMem (center_not_spoke G ok.1),ok.2]

theorem used_card (P : Finset (Star V)) (all : ∀ a∈P, GoodStar G a) :
    (used P).card ≤ 4*P.card := by
  have X : (used P).card ≤ ∑ a ∈ P, (footprint a).card := Finset.card_biUnion_le
  calc
    _ ≤ ∑ a ∈ P, (footprint a).card := X
    _ = ∑ _a ∈ P, (4:ℕ) := Finset.sum_congr rfl (fun a ha => footprint_card G (all a ha))
    _ = _ := by simp [Nat.mul_comm]

theorem maximal_packing_in (U : Finset V) :
    ∃ P : Finset (Star V),
      Separate P ∧ (∀ a∈P, GoodStar G a ∧ footprint a ⊆ U) ∧
      (∀ a, GoodStar G a → footprint a ⊆ U → ¬ Disjoint (used P) (footprint a)) := by
  refine Finset.strongInductionOn (p:=fun U =>
    ∃ P : Finset (Star V),
      Separate P ∧ (∀ a∈P, GoodStar G a ∧ footprint a ⊆ U) ∧
      (∀ a, GoodStar G a → footprint a ⊆ U → ¬ Disjoint (used P) (footprint a))) U ?_
  intro U ih
  by_cases possible : ∃ a, GoodStar G a ∧ footprint a ⊆ U
  · obtain ⟨a,ok,sub⟩ := possible
    let R := U \ footprint a
    have Ra : R ⊂ U := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.sdiff_subset,?_⟩
      intro E
      have ac : a.1 ∈ footprint a := by simp [footprint]
      have aR : a.1 ∈ R := by rw [E]; exact sub ac
      exact (Finset.mem_sdiff.mp aR).2 ac
    obtain ⟨P,sep,sh,cover⟩ := ih R Ra
    have touch : ∀ b∈P, Disjoint (footprint a) (footprint b) := by
      intro b hb
      apply Finset.disjoint_left.mpr
      intro x xa xb
      exact (Finset.mem_sdiff.mp ((sh b hb).2 xb)).2 xa
    refine ⟨insert a P,?_,?_,?_⟩
    · intro b hb c hc nc
      rcases Finset.mem_insert.mp hb with eqb | hb
      · rcases Finset.mem_insert.mp hc with eqc | hc
        · exact (nc (eqb.trans eqc.symm)).elim
        · rw [eqb]; exact touch c hc
      · rcases Finset.mem_insert.mp hc with eqc | hc
        · rw [eqc]; exact (touch b hb).symm
        · exact sep b hb c hc nc
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨ok,sub⟩
      · exact ⟨(sh b hb).1,(sh b hb).2.trans Finset.sdiff_subset⟩
    · intro b good fit nb
      have aS : footprint a ⊆ used (insert a P) :=
        fun x hx => Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_self _ _,hx⟩
      have bSub : footprint b ⊆ R := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨fit hx,fun xa => (Finset.disjoint_left.mp nb) (aS xa) hx⟩
      have mono : used P ⊆ used (insert a P) := by
        intro x hx
        obtain ⟨c,hc,hx⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_insert_of_mem hc,hx⟩
      exact cover b good bSub (nb.mono_left mono)
  · refine ⟨∅,?_,?_,?_⟩
    · simp [Separate]
    · simp
    · exact fun b hb fit => (possible ⟨b,hb,fit⟩).elim

theorem center_neighbors (P : Finset (Star V)) (_agree : ∀ a∈P, Spokes G a)
    (H : SimpleGraph V)
    (equivAdj : ∀ u v, H.Adj u v ↔
      ∃ a∈P, (u=a.1 ∧ v∈a.2) ∨ (v=a.1 ∧ u∈a.2)) {a : Star V}
    (h : a∈P) : a.2 ⊆ H.neighborFinset a.1 := by
  intro v hv
  exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((equivAdj _ _).mpr ⟨a,h,Or.inl ⟨rfl,hv⟩⟩)

def forest (P : Finset (Star V)) (ok : ∀ a∈P, Spokes G a) : SimpleGraph V where
  Adj u v := ∃ a∈P, (u=a.1 ∧ v∈a.2) ∨ (v=a.1 ∧ u∈a.2)
  symm := ⟨fun u v ⟨a,ha,h⟩ => ⟨a,ha,h.symm⟩⟩
  loopless := ⟨fun u ⟨a,ha,h⟩ => by
    have J := h.elim id id
    exact (ok a ha _ J.2).ne J.1.symm⟩

theorem forest_le (P : Finset (Star V)) (ok : ∀ a∈P, Spokes G a) : forest G P ok ≤ G := by
  intro u v h
  obtain ⟨a,ha,h⟩ := h
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact ok a ha _ h
  · exact (ok a ha _ h).symm

theorem forest_center_degree (P : Finset (Star V)) (ok : ∀ a∈P, Spokes G a)
    {a : Star V} (ha : a∈P) : a.2.card ≤ (forest G P ok).degree a.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (center_neighbors G P ok _ (by intros; rfl) ha)

theorem forest_spoke_leaf (P : Finset (Star V)) (ok : ∀ a∈P, Spokes G a)
    (sep : Separate P) {a : Star V} (ha : a∈P) {v : V} (hv : v∈a.2) :
    (forest G P ok).degree v=1 := by
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨a.1, ⟨a,ha,Or.inr ⟨rfl,hv⟩⟩,?_⟩
  intro x hx
  obtain ⟨b,hb,Q⟩ := hx
  have va : v ∈ footprint a := by simp [footprint,hv]
  have vb : v ∈ footprint b := by
    rcases Q with ⟨rfl,_⟩ | ⟨_,hv'⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hv'
  have E : a=b := by
    by_contra N
    exact (Finset.disjoint_left.mp (sep a ha b hb N)) va vb
  subst b
  rcases Q with ⟨hv',_⟩ | ⟨rfl,_⟩
  · exact (center_not_spoke G (ok a ha) (hv' ▸ hv)).elim
  · rfl

theorem forest_acyclic (P : Finset (Star V)) (ok : ∀ a∈P, Spokes G a)
    (sep : Separate P) : (forest G P ok).IsAcyclic := by
  apply acyclic_of_leaf_edges
  intro u v h
  obtain ⟨a,ha,Q⟩ := h
  rcases Q with ⟨_,hv⟩ | ⟨_,hu⟩
  · exact Or.inr (forest_spoke_leaf G P ok sep ha hv)
  · exact Or.inl (forest_spoke_leaf G P ok sep ha hu)

theorem centers_injective (P : Finset (Star V)) (sep : Separate P) :
    Set.InjOn Prod.fst (↑P : Set (Star V)) := by
  intro a ha b hb eq
  by_contra N
  have x : a.1 ∈ footprint a := by simp [footprint]
  have y : a.1 ∈ footprint b := by simp [footprint,eq]
  exact (Finset.disjoint_left.mp (sep a ha b hb N)) x y

theorem packing_forces_leaves [Nontrivial V] (conn : G.Connected)
    {L : ℕ} (upper : Upper G L) (P : Finset (Star V))
    (good : ∀ a∈P, GoodStar G a) (sep : Separate P) :
    2+P.card ≤ L := by
  have ok (a) (h : a∈P) := (good a h).1
  let F := forest G P ok
  have b := forest_excess_bound G conn upper F (forest_le G P ok) (forest_acyclic G P ok sep)
  let C := P.image Prod.fst
  have bound := card_centers_le_excess F C (by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    have q := forest_center_degree G P ok ha
    rw [(good a ha).2] at q
    exact q)
  have cc : C.card = P.card := Finset.card_image_of_injOn (centers_injective P sep)
  omega

/-- Choose all incident edges of one vertex; this star is a forest and
    extends to a spanning tree whose leaf count is at least its degree. -/
theorem degree_le_upper [Nontrivial V] (conn : G.Connected) {L : ℕ}
    (upper : Upper G L) (v : V) : G.degree v ≤ L := by
  let a : Star V := (v,G.neighborFinset v)
  let P : Finset (Star V) := {a}
  have ok : ∀ x∈P, Spokes G x := by
    intro x hx
    have e : x=a := by simpa [P] using hx
    subst x
    intro y hy
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp hy
  have sep : Separate P := by
    intro b hb c hc bc
    have b' : b=a := by simpa [P] using hb
    have c' : c=a := by simpa [P] using hc
    exact (bc (b'.trans c'.symm)).elim
  let F := forest G P ok
  have B := forest_excess_bound G conn upper F (forest_le G P ok) (forest_acyclic G P ok sep)
  have H := forest_center_degree G P ok (show a ∈ P by simp [P])
  have d : G.degree v ≤ F.degree v := by
    simpa only [a,SimpleGraph.card_neighborFinset_eq_degree] using H
  have s : F.degree v-2 ≤ excess F := Finset.single_le_sum (f:=fun x => F.degree x-2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  omega

#print axioms maximal_packing_in
#print axioms packing_forces_leaves
#print axioms degree_le_upper
end
end BurningVerified.LeafBounds
