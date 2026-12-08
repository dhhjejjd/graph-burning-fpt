import PairVolume

namespace BurningVerified.Volume

structure PairRows (n : ℕ) where
  small : List (List (Finset (Fin n)))
  lower : List (Finset (Fin n))
  upper : List (Finset (Fin n))

/-- Build all wavefront rows once. The residual calculation never repeats
    a shortest-path scan after changing the chosen pair of centers. -/
def pairRows {n : ℕ} (edge : Fin n → Fin n → Bool) :
    ℕ → List (Finset (Fin n)) → PairRows n
  | 0, row => ⟨[],row,row.map (grow edge)⟩
  | k+1, row =>
    let Q := pairRows edge k (row.map (grow edge))
    ⟨row::Q.small,Q.lower,Q.upper⟩

theorem pairRows_small {n : ℕ} (edge : Fin n → Fin n → Bool)
    (T : Finset (Fin n)) (k : ℕ) (row : List (Finset (Fin n))) :
    ((pairRows edge k row).small.map (rowCap T))=scan edge T k row := by
  induction k generalizing row with
  | zero => rfl
  | succ k I =>
    change rowCap T row :: ((pairRows edge k (row.map (grow edge))).small.map (rowCap T)) =
      rowCap T row :: scan edge T k (row.map (grow edge))
    rw [I]

theorem pairRows_ends {n : ℕ} (edge : Fin n → Fin n → Bool) (k r : ℕ) :
    (pairRows edge k (fronts edge r)).lower=fronts edge (r+k) ∧
    (pairRows edge k (fronts edge r)).upper=fronts edge (r+k+1) := by
  induction k generalizing r with
  | zero => exact ⟨rfl,fronts_succ edge r⟩
  | succ k I =>
    change (pairRows edge k ((fronts edge r).map (grow edge))).lower=fronts edge (r+(k+1)) ∧
      (pairRows edge k ((fronts edge r).map (grow edge))).upper=fronts edge (r+(k+1)+1)
    rw [fronts_succ,show r+(k+1)=r+1+k by omega]
    exact I (r+1)

def pairTest {n : ℕ} (edge : Fin n → Fin n → Bool) (T : Finset (Fin n)) (k : ℕ) : Bool :=
  let R := pairRows edge k (fronts edge 0)
  R.upper.all fun c => R.lower.all fun d =>
    let U := T \ (c ∪ d)
    decide ((R.small.map (rowCap U)).sum < U.card)

theorem mem_fronts {n : ℕ} (edge : Fin n → Fin n → Bool) (k : ℕ) (S : Finset (Fin n)) :
    S∈fronts edge k ↔ ∃ c,S=ballSet edge c k := by
  simp [fronts,eq_comm]

theorem pairTest_spec {n : ℕ} (edge : Fin n → Fin n → Bool) (T : Finset (Fin n)) (k : ℕ) :
    pairTest edge T k=true ↔ ∀ c d,
      let U := T \ (ballSet edge c (k+1) ∪ ballSet edge d k)
      (profile edge U k).sum<U.card := by
  unfold pairTest
  have ⟨L,U⟩ := pairRows_ends edge k 0
  simp only [Nat.zero_add] at L U
  simp only [U,L,List.all_eq_true,decide_eq_true_eq,pairRows_small,profile,mem_fronts]
  constructor
  · intro H c d
    exact H _ ⟨c,rfl⟩ _ ⟨d,rfl⟩
  · intro H c hc d hd
    obtain ⟨u,Uc⟩ := hc
    obtain ⟨v,Vd⟩ := hd
    rw [Uc,Vd]
    exact H u v

theorem profile_one_strict_iff {n : ℕ} (edge : Fin n → Fin n → Bool) (T : Finset (Fin n)) :
    (profile edge T 1).sum < T.card ↔ 1<T.card := by
  have Upper : capacity edge T 0≤1 := by
    apply rowCap_le
    intro S M
    obtain ⟨c,rfl⟩ := (mem_fronts edge 0 S).mp M
    exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp [ballSet])
  have Nonempty : T.Nonempty → 1 ≤ capacity edge T 0 := by
    rintro ⟨c,C⟩
    have H := capacity_bound edge T 0 c
    have E : T∩ballSet edge c 0={c} := by ext v; simp [ballSet,C]
    simpa [E] using H
  have Z : (profile edge T 1).sum=capacity edge T 0 := by rw [profile_exact]; rfl
  rw [Z]
  refine ⟨fun H => ?_,fun H => Upper.trans_lt H⟩
  have N : 0<T.card := by omega
  exact (Nonempty (Finset.card_pos.mp N)).trans_lt H

theorem pairTest_two_exact {n : ℕ} (edge : Fin n → Fin n → Bool) (z : Fin n)
    {E : Fin n → Fin n → Prop} (HE : ∀ a b, edge a b=true ↔ E a b) :
    pairTest edge Finset.univ 0=true ↔ ¬∃ t≤2, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  rw [pairTest_spec]
  constructor
  · intro F B
    obtain ⟨c,d,C⟩ := pair_residual_bound edge z HE Finset.univ 0 B
    exact (not_le_of_gt (F c d)) C
  · intro F c d
    let U := Finset.univ \ (ballSet edge c 1 ∪ ballSet edge d 0)
    change (profile edge U 0).sum<U.card
    by_contra! N
    have K : U=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero N)
    let p (i : ℕ) := if i=0 then c else d
    apply F
    apply legal_of_cover (m := 2) p
    intro v
    have C : v∈ballSet edge c 1 ∪ ballSet edge d 0 := by
      by_contra H
      have Y : v∈U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,H⟩
      simpa [K] using Y
    rcases Finset.mem_union.mp C with C|D
    · exact ⟨0,by decide,(ballSet_exact edge HE ..).mp (by simpa [p] using C)⟩
    · exact ⟨1,by decide,(ballSet_exact edge HE ..).mp (by simpa [p] using D)⟩

#print axioms pairTest_two_exact

theorem pairTest_three_exact {n : ℕ} (edge : Fin n → Fin n → Bool) (z : Fin n)
    {E : Fin n → Fin n → Prop} (HE : ∀ a b, edge a b=true ↔ E a b) :
    pairTest edge Finset.univ 1=true ↔ ¬∃ t≤3, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  rw [pairTest_spec,three_iff_pair edge z HE]
  simp only [profile_one_strict_iff,not_exists,not_le]

theorem capacity_mono {n : ℕ} (edge : Fin n → Fin n → Bool)
    (T U : Finset (Fin n)) (r : ℕ) (H : T⊆U) :
    capacity edge T r≤capacity edge U r := by
  apply rowCap_le
  intro S M
  obtain ⟨c,rfl⟩ := (mem_fronts edge r S).mp M
  have Q : T∩ballSet edge c r ⊆ U∩ballSet edge c r := by
    intro v V
    exact Finset.mem_inter.mpr ⟨H (Finset.mem_inter.mp V).1,(Finset.mem_inter.mp V).2⟩
  exact (Finset.card_le_card Q).trans (capacity_bound edge U r c)

theorem profile_sum_mono {n : ℕ} (edge : Fin n → Fin n → Bool)
    (T U : Finset (Fin n)) (k : ℕ) (H : T⊆U) :
    (profile edge T k).sum≤(profile edge U k).sum := by
  simp only [profile_exact,sum_list_range]
  exact Finset.sum_le_sum (fun r _ => capacity_mono edge T U r H)

/-- Every rejection by the original unweighted test on the same target
    survives the stronger paired test. No graph regularity is assumed. -/
theorem ordinary_implies_pair {n : ℕ} (edge : Fin n → Fin n → Bool)
    (T : Finset (Fin n)) (k : ℕ) (F : (profile edge T (k+2)).sum < T.card) :
    pairTest edge T k=true := by
  apply (pairTest_spec edge T k).mpr
  intro c d
  let A := ballSet edge c (k+1)
  let B := ballSet edge d k
  let U := T \ (A∪B)
  change (profile edge U k).sum<U.card
  have SU : U⊆T := Finset.sdiff_subset
  have Smaller := profile_sum_mono edge U T k SU
  have E : T \ (T∩(A∪B))=U := by
    ext v
    by_cases V : v∈T <;> simp [U,V]
  have Split : U.card+(T∩(A∪B)).card=T.card := by
    rw [← E,Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left]
  have J : T∩(A∪B)=(T∩A)∪(T∩B) := by ext v; simp [and_or_left]
  have Covered : (T∩(A∪B)).card≤capacity edge T (k+1)+capacity edge T k := by
    rw [J]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (capacity_bound edge T _ c) (capacity_bound edge T _ d))
  have Big : (profile edge T (k+2)).sum=(profile edge T k).sum+
      capacity edge T k+capacity edge T (k+1) := by
    simp only [profile_exact,sum_list_range,Finset.sum_range_succ]
  omega

theorem Heawood.pair_passes :
    pairTest Heawood.edge Finset.univ 1=true :=
  (pairTest_three_exact Heawood.edge 0 (fun _ _ => Iff.rfl)).mpr Heawood.not_three

#print axioms ordinary_implies_pair
#print axioms Heawood.pair_passes
#print axioms pairTest_spec
#print axioms pairTest_three_exact
end BurningVerified.Volume

