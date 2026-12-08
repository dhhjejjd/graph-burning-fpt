import BandDP
import AdaptiveCapacity

open scoped BigOperators

namespace BurningBand

theorem optimum_small {s m} {H : Finset ℕ} {d : Profile s} {F : Fin s → Finset ℕ}
    (A : Valid m H d F) (O : ∀ G, Valid m H d G → cost F ≤ cost G) (i : Fin s) :
    (F i).card ≤ (d i).sqrt := by
  apply BurningRound7.minimal_cover_slots _ _ _ (by simpa [pow_two] using Nat.lt_succ_sqrt (d i))
  intro r R
  by_contra! E
  let G := Function.update F i ((F i).erase r)
  have sub (j : Fin s) : G j ⊆ F j := by
    by_cases J : j=i
    · subst j; simpa [G] using Finset.erase_subset r (F i)
    · simp [G,J]
  have C : Valid m H d G := by
    refine ⟨fun j x X => A.usable j x (sub j X),?_,fun j k N =>
      Disjoint.mono (sub j) (sub k) (A.sep j k N)⟩
    intro j
    by_cases J : j=i
    · subst j; simpa [G,mass,wt] using E
    · simpa [G,J] using A.cover j
  have L : cost G < cost F := by
    apply Finset.sum_lt_sum
    · intro j _
      exact Finset.sum_le_sum_of_subset (sub j)
    · refine ⟨i,Finset.mem_univ _,?_⟩
      have P := Finset.sum_lt_sum_of_subset (f:=wt) (Finset.erase_subset r (F i)) R
        (Finset.notMem_erase _ _) (by simp [wt]) (fun _ _ _ => Nat.zero_le _)
      simpa [G,mass] using P
  exact (Nat.not_lt_of_ge (O G C)) L

end BurningBand

namespace BurningVerified.CapacityList

open Corridors BurningBand BurningPartition

def asNat {m} (S : RSet m) : Finset ℕ := S.map Fin.valEmbedding

def asFin {m} (S : Finset ℕ) : RSet m :=
  S.filterMap (fun r => if h : r < m then some (⟨r,h⟩ : Fin m) else none) (by
    intro a b x A B
    simp only [Option.mem_def] at A B
    split at A <;> split at B
    · exact congrArg Fin.val ((Option.some.inj A).trans (Option.some.inj B).symm)
    all_goals simp_all)

theorem mem_asNat {m} {S : RSet m} {r : ℕ} :
    r ∈ asNat S ↔ ∃ x ∈ S, x.val = r := Finset.mem_map

theorem mem_asFin {m} {S : Finset ℕ} {x : Fin m} :
    x ∈ asFin S ↔ x.val ∈ S := by
  simp only [asFin,Finset.mem_filterMap]
  constructor
  · rintro ⟨r,R,E⟩
    split at E
    · have J := congrArg Fin.val (Option.some.inj E)
      change r=x.val at J
      exact J ▸ R
    · simp at E
  · intro R
    exact ⟨x.val,R,by simp [x.isLt]⟩

theorem asNat_asFin {m} (S : Finset ℕ) (U : ∀ r ∈ S, r < m) :
    asNat (asFin (m:=m) S) = S := by
  ext r
  rw [mem_asNat]
  exact ⟨fun ⟨x,X,E⟩ => E ▸ (mem_asFin.mp X),
    fun R => ⟨⟨r,U r R⟩,mem_asFin.mpr R,rfl⟩⟩

theorem mass_asNat {m} (S : RSet m) : BurningBand.mass (asNat S) = mass S :=
  Finset.sum_map S Fin.valEmbedding wt

theorem NatValid_iff {s m} (S : RSet m) (d : Profile s) (O : Fin s → RSet m) :
    Valid m (asNat S) d (fun i => asNat (O i)) ↔
      (∀ i, Disjoint (O i) S) ∧ (∀ i j, i≠j → Disjoint (O i) (O j)) ∧
      ∀ i, d i ≤ mass (O i) := by
  constructor
  · intro A
    exact ⟨fun i => (Finset.disjoint_map Fin.valEmbedding).mp
        (Finset.disjoint_left.mpr (fun r R => (A.usable i r R).2)),
      fun i j N => (Finset.disjoint_map Fin.valEmbedding).mp (A.sep i j N),
      fun i => mass_asNat (O i) ▸ A.cover i⟩
  · rintro ⟨A,D,C⟩
    refine ⟨?_,fun i => (mass_asNat (O i)).symm ▸ C i,
      fun i j N => (Finset.disjoint_map Fin.valEmbedding).mpr (D i j N)⟩
    intro i r R
    obtain ⟨x,X,rfl⟩ := mem_asNat.mp R
    exact ⟨x.isLt,(Finset.disjoint_left.mp ((Finset.disjoint_map Fin.valEmbedding).mpr (A i))) R⟩

theorem pull_minimum {s m q D} (S : RSet m) (d : Profile s)
    (Q : S.card ≤ q) (T : ∀ i, d i ≤ D) {c : ℕ}
    (E : solve m q D (asNat S) d = some c) :
    ∃ O : Fin s → RSet m, (∀ i, Disjoint (O i) S) ∧
      (∀ i j, i≠j → Disjoint (O i) (O j)) ∧ (∀ i, d i ≤ mass (O i)) ∧
      (∀ i, (O i).card ≤ (d i).sqrt) ∧ (∑ i, mass (O i)) = c := by
  have U : (asNat S).card ≤ q := by simpa [asNat] using Q
  obtain ⟨F,V,fee,N⟩ := (solve_exact U T c).mp E
  let O (i : Fin s) := asFin (m:=m) (F i)
  have K (i) : asNat (O i) = F i := asNat_asFin _ (fun r R => (V.usable i r R).1)
  have A : (fun i => asNat (O i)) = F := funext K
  have ⟨avoid,sep,enough⟩ := (NatValid_iff S d O).mp (A.symm ▸ V)
  refine ⟨O,avoid,sep,enough,?_,?_⟩
  · intro i
    have J := Finset.card_map (s:=O i) Fin.valEmbedding
    change (asNat (O i)).card = (O i).card at J
    rw [K] at J
    exact J ▸ (optimum_small V (fun G h => by rw [fee]; exact N G h) i)
  · rw [←fee,←A]
    simp only [cost,mass_asNat]

theorem budget_of_cover {m s} (S : RSet m) (ds : Profile s)
    (O : Fin s → RSet m) (avoid : ∀ i, Disjoint (O i) S)
    (sep : ∀ i j, i≠j → Disjoint (O i) (O j))
    (enough : ∀ i, ds i ≤ mass (O i)) :
    (∑ i, ds i) + mass S ≤ m^2 := by
  have L := mass_le (unavailable S O)
  change (∑ r ∈ unavailable S O, capacity r) ≤ m^2 at L
  rw [unavailable_weight S O avoid sep] at L
  have E := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => enough i)
  unfold mass at E ⊢
  omega

theorem split_append {m s t} (S : RSet m) (d : Profile s) (e : Profile t) :
    Fit S (List.ofFn d ++ List.ofFn e) ↔
    ∃ O : Fin s → RSet m,
      (∀ i, Disjoint (O i) S) ∧ (∀ i j, i≠j → Disjoint (O i) (O j)) ∧
      (∀ i, d i ≤ mass (O i)) ∧ Fit (unavailable S O) (List.ofFn e) := by
  rw [←List.ofFn_fin_append,indexed_fit_iff]
  constructor
  · rintro ⟨F,A,J,C⟩
    let O (i : Fin s) := F (i.castAdd t)
    let P (i : Fin t) := F (i.natAdd s)
    refine ⟨O,fun i => A _,fun i j N => J _ _ (fun E => N (Fin.ext (congrArg (fun x : Fin (s+t) => x.val) E))),
      fun i => by simpa [O] using C (i.castAdd t), (indexed_fit_iff _ e).mpr ⟨P,?_,?_,?_⟩⟩
    · intro i
      apply Finset.disjoint_union_right.mpr
      refine ⟨A _,Finset.disjoint_left.mpr ?_⟩
      intro r R B
      obtain ⟨j,_,T⟩ := Finset.mem_biUnion.mp B
      exact Finset.disjoint_left.mp (J (i.natAdd s) (j.castAdd t) (by
        intro E
        have V := congrArg Fin.val E
        change s+i.val=j.val at V
        omega)) R T
    · exact fun i j N => J _ _ (by
        intro E
        have V := congrArg Fin.val E
        change s+i.val=s+j.val at V
        exact N (Fin.ext (by omega)))
    · intro i
      simpa [P] using C (i.natAdd s)
  · rintro ⟨O,A,J,C,T⟩
    obtain ⟨P,B,K,D⟩ := (indexed_fit_iff _ e).mp T
    have cross (i : Fin s) (j : Fin t) : Disjoint (O i) (P j) := by
      apply (B j).symm.mono_left
      intro r R
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,R⟩)
    refine ⟨Fin.append O P,?_,?_,?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using A j
      · simpa using (B j).mono_right (show S ⊆ unavailable S O from Finset.subset_union_left)
    · intro i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun j N => ?_) (fun j _ => ?_) j
        · simpa using J i j (fun E => N (congrArg (Fin.castAdd t) E))
        · simpa using cross i j
      · refine Fin.addCases (fun j _ => ?_) (fun j N => ?_) j
        · simpa using (cross j i).symm
        · simpa using K i j (fun E => N (congrArg (Fin.natAdd s) E))
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using C j
      · simpa using D j

theorem one_fit {m} (S : RSet m) (d : ℕ) (B : d ≤ freeMass S) : Fit S [d] := by
  apply Fit.cons (A:=Finset.univ \ S)
  · exact Finset.disjoint_left.mpr (fun _ R => (Finset.mem_sdiff.mp R).2)
  · unfold mass
    rwa [available_capacity S]
  · exact .nil _

/-- At a fixed prefix/suffix split, either the tail is empty, has one group,
or meets the certified large cutoff. Only the minimum total charge of the
small prefix enters the capacity inequality. -/
theorem fit_with_dp {m s t q D n Q : ℕ} (S : RSet m) (d : Profile s) (e : Profile t)
    (qS : S.card ≤ q) (top : ∀ i, d i ≤ D)
    (Qsum : S.card + (∑ i, (d i).sqrt) ≤ Q)
    (cut : t ≤ 1 ∨ admissible (t-1) Q n ∧ ∀ i, (2^n)^2 ≤ e i) :
    Fit S (List.ofFn d ++ List.ofFn e) ↔
      ∃ c, solve m q D (asNat S) d = some c ∧ c + mass S + (∑ i, e i) ≤ m^2 := by
  rw [split_append]
  constructor
  · rintro ⟨O,A,J,C,T⟩
    have F := (NatValid_iff S d O).mpr ⟨A,J,C⟩
    have Q' : (asNat S).card ≤ q := by simpa [asNat] using qS
    obtain ⟨c,E,L⟩ := (solve_bounded Q' top _).mpr ⟨_,F,le_rfl⟩
    have W := T.budget
    rw [List.sum_ofFn] at W
    have M := mass_le (unavailable S O)
    have H : mass (unavailable S O) = mass S + ∑ i, mass (O i) :=
      unavailable_weight S O A J
    rw [freeMass,H] at W
    rw [H] at M
    simp only [cost,mass_asNat] at L
    exact ⟨c,E,by omega⟩
  · rintro ⟨c,E,B⟩
    obtain ⟨O,A,J,C,U,V⟩ := pull_minimum S d qS top E
    let T := unavailable S O
    have Lt : T.card ≤ Q := (unavailable_card_bound S O (fun i => (d i).sqrt) U).trans Qsum
    have M : mass T = mass S + c := (unavailable_weight S O A J).trans (by
      change mass S + (∑ i, mass (O i)) = _
      rw [V])
    have W : (List.ofFn e).sum ≤ freeMass T := by
      rw [List.sum_ofFn,freeMass,M]
      omega
    refine ⟨O,A,J,C,?_⟩
    cases t with
    | zero => rw [List.ofFn_zero]; exact .nil _
    | succ t =>
      rw [List.ofFn_succ] at W ⊢
      cases t with
      | zero =>
        simp only [List.ofFn_zero] at W ⊢
        exact one_fit T _ (by simpa using W)
      | succ t =>
        obtain ⟨K,H⟩ := cut.resolve_left (by omega)
        apply large_fit T (e 0) (List.ofFn (fun i => e i.succ)) n _ _ W
        · simpa [List.length_ofFn] using admissible_mono (le_refl _) Lt K
        · intro a B
          have E : a ∈ List.ofFn e := by rwa [List.ofFn_succ]
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp E
          exact H i

#print axioms fit_with_dp
#print axioms pull_minimum
#print axioms BurningBand.optimum_small

end BurningVerified.CapacityList
