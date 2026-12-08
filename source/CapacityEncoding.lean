import NormalFormIff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace BurningVerified.Corridors
variable {h c m : Nat} (G : Corridors (Fin h) (Fin c))

theorem total_capacity (m : Nat) : ∑ i : Fin m, capacity i = m^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin m, capacity i)+(2*m+1)=(m+1)^2
    rw [ih]
    ring

theorem available_capacity (S : Finset (Fin m)) :
    ∑ i ∈ (Finset.univ \ S : Finset (Fin m)), capacity i =
      m^2 - ∑ i ∈ S, capacity i := by
  classical
  have H := Finset.sum_sdiff (Finset.subset_univ S) (f := @capacity m)
  rw [total_capacity] at H
  omega

theorem total_gap_le_available {B : Fin m → G.Home} {S : Finset (Fin m)}
    {O : Fin c → Finset (Fin m)} (F : G.GeometricForm B S O) :
    ∑ e : Fin c, G.gapLength m (G.specialSources B S) [] e ≤
      m^2 - ∑ i ∈ S, capacity i := by
  classical
  have dis : (↑(Finset.univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint O := by
    intro a A b B' ne
    exact F.separate a b ne
  have sub : (Finset.univ : Finset (Fin c)).biUnion O ⊆ (Finset.univ \ S) := by
    intro i I
    obtain ⟨e,_,E⟩ := Finset.mem_biUnion.mp I
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun H =>
      (Finset.disjoint_left.mp (F.avoids e)) E H⟩
  calc
    _ ≤ ∑ e : Fin c, ∑ i ∈ O e, capacity i := Finset.sum_le_sum (fun e _ => F.enough e)
    _ = ∑ i ∈ (Finset.univ : Finset (Fin c)).biUnion O, capacity i :=
      (Finset.sum_biUnion dis).symm
    _ ≤ ∑ i ∈ Finset.univ \ S, capacity i :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = _ := available_capacity S

/-- The ownership interface has one finite label per radius; 'none' is
    unused, including special radii. This is the arithmetic direct branch. -/
def ownerBins (owner : Fin m → Option (Fin c)) (e : Fin c) : Finset (Fin m) :=
  Finset.univ.filter (fun i => owner i=some e)

theorem ownerBins_separate (owner : Fin m → Option (Fin c)) {e f : Fin c} (H : e≠f) :
    Disjoint (ownerBins owner e) (ownerBins owner f) := by
  apply Finset.disjoint_left.mpr
  intro r E' F'
  have E := (Finset.mem_filter.mp E').2
  have F := (Finset.mem_filter.mp F').2
  exact H (Option.some.inj (E.symm.trans F))

theorem ownerBins_avoids {S : Finset (Fin m)} {owner : Fin m → Option (Fin c)}
    (N : ∀ i∈S, owner i=none) (e : Fin c) : Disjoint (ownerBins owner e) S := by
  apply Finset.disjoint_left.mpr
  intro i I H
  have R := (Finset.mem_filter.mp I).2
  rw [N i H] at R
  contradiction

theorem ownerBins_sum (owner : Fin m → Option (Fin c)) (e : Fin c) :
    ∑ i ∈ ownerBins owner e, capacity i = ∑ i : Fin m, if owner i=some e then capacity i else 0 := by
  exact Finset.sum_filter _ _

theorem exists_owner {S : Finset (Fin m)} {O : Fin c → Finset (Fin m)}
    (avoid : ∀ e, Disjoint (O e) S)
    (sep : ∀ e f, e≠f → Disjoint (O e) (O f)) :
    ∃ owner : Fin m → Option (Fin c), (∀ i∈S, owner i=none) ∧ ∀ e,ownerBins owner e=O e := by
  classical
  let owner (i : Fin m) : Option (Fin c) := if H : ∃ e, i∈O e then some H.choose else none
  refine ⟨owner,?_,?_⟩
  · intro i I
    have N : ¬∃ e, i∈O e := by
      rintro ⟨e,E⟩
      exact (Finset.disjoint_left.mp (avoid e)) E I
    simp [owner,N]
  · intro e
    ext i
    simp only [ownerBins,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases H : ∃ d, i∈O d
    · rw [show owner i=some H.choose by simp [owner,H]]
      constructor
      · intro Q
        have E := Option.some.inj Q
        exact E ▸ H.choose_spec
      · intro I
        congr 1
        by_contra N
        exact (Finset.disjoint_left.mp (sep H.choose e N)) H.choose_spec I
    · simp [owner,H,show i∉O e from fun I => H ⟨e,I⟩]

structure DirectForm (B : Fin m → G.Home) (S : Finset (Fin m))
    (owner : Fin m → Option (Fin c)) : Prop where
  small : S.card≤h
  marks : ∀ a, G.InBalls B S (.inl a)
  contact : ∀ s∈G.specialSources B S, ∃ a, Ball G.Edge s.r s.home.loc (.inl a)
  unused : ∀ i∈S, owner i=none
  enough : ∀ e, G.gapLength m (G.specialSources B S) [] e≤
    ∑ i : Fin m, if owner i=some e then capacity i else 0

/-- The direct finite ownership/capacity constraints are exact for legal
    burning on the corridor expansion. No overflow-radius side condition. -/
theorem direct_form_iff (default : G.Vertex) :
    (∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v) ↔
    ∃ (B : Fin m → G.Home) (S : Finset (Fin m)) (owner : Fin m → Option (Fin c)),
      G.DirectForm B S owner := by
  rw [G.geometric_normal_form_iff default]
  constructor
  · rintro ⟨B,S,O,F⟩
    obtain ⟨owner,U,E⟩ := exists_owner F.avoids F.separate
    refine ⟨B,S,owner,⟨F.small,F.marks,F.contact,U,?_⟩⟩
    intro e
    rw [← ownerBins_sum,E]
    exact F.enough e
  · rintro ⟨B,S,owner,F⟩
    refine ⟨B,S,ownerBins owner,⟨F.small,F.marks,F.contact,ownerBins_avoids F.unused,
      fun _ _ H => ownerBins_separate owner H,?_⟩⟩
    intro e
    rw [ownerBins_sum]
    exact F.enough e

/-- The actual checker recomputes the same gap after ordinary records have
    been attached. The fold depends on special geometry, not on the records
    used to prove membership of a supporting special ball. -/
theorem gap_ignores_ordinary_records (B : Fin m → G.Home) (S : Finset (Fin m))
    (blocks : List (Chunk (Fin c))) (e : Fin c) :
    G.gapLength m (G.specialSources B S) blocks e =
      G.gapLength m (G.specialSources B S) [] e := by
  unfold gapLength
  have R := G.specialSources_ready B S
  rw [G.span_fold m R blocks e false,G.span_fold m R blocks e true,
      G.span_fold m R [] e false,G.span_fold m R [] e true]

theorem special_count_bounds (marker : Fin h) {B : Fin m → G.Home}
    {S : Finset (Fin m)} {owner : Fin m → Option (Fin c)}
    (F : G.DirectForm B S owner) : 1≤S.card ∧ S.card≤min m h := by
  obtain ⟨r,R,_⟩ := F.marks marker
  have A : 0<S.card := Finset.card_pos.mpr ⟨r,R⟩
  have U : S.card≤m := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  exact ⟨A,le_min U F.small⟩

#print axioms special_count_bounds
#print axioms gap_ignores_ordinary_records
#print axioms available_capacity
#print axioms total_gap_le_available
#print axioms direct_form_iff
end BurningVerified.Corridors
