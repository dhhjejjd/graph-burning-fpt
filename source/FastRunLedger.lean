import BandRecover
import MediumRecover
import CompactOddCheck
import Mathlib.Data.List.Forall2

namespace BurningVerified.FastRecovery
open BurningBand BurningOrdinary.Batch
open scoped BigOperators

def realized (rows : List (List Run)) : List ℕ := (rows.map expandRuns).flatten

structure Ledger (H : Finset ℕ) (m : ℕ) (ds : List ℕ) (rows : List (List Run)) : Prop where
  quotas : List.Forall₂ (fun d rs => d≤runMass rs) ds rows
  fresh : ∀ r∈realized rows, r<m ∧ r∉H
  distinct : (realized rows).Nodup
  positive : ∀ rs∈rows,∀ r∈rs,r.lo<r.hi

theorem Ledger.empty (H : Finset ℕ) (m : ℕ) : Ledger H m [] [] :=
  ⟨.nil,by simp [realized],by simp [realized],by simp⟩

theorem realized_append (a b : List (List Run)) : realized (a++b) = realized a ++ realized b := by
  simp [realized]

private theorem quota_append {D E : List ℕ} {A B : List (List Run)}
    (X : List.Forall₂ (fun d rs => d≤runMass rs) D A)
    (Y : List.Forall₂ (fun d rs => d≤runMass rs) E B) :
    List.Forall₂ (fun d rs => d≤runMass rs) (D++E) (A++B) := by
  induction X with
  | nil => exact Y
  | cons V _ ih => exact .cons V ih

theorem Ledger.append {H H' : Finset ℕ} {m : ℕ} {a b : List ℕ} {A B : List (List Run)}
    (X : Ledger H m a A) (Y : Ledger H' m b B)
    (Hsub : H⊆H') (U : ∀ r∈realized A,r∈H') : Ledger H m (a++b) (A++B) := by
  refine ⟨quota_append X.quotas Y.quotas,?_,?_,?_⟩
  · intro r R
    rw [realized_append] at R
    rcases List.mem_append.mp R with S|S
    · exact X.fresh r S
    · exact ⟨(Y.fresh r S).1,fun E => (Y.fresh r S).2 (Hsub E)⟩
  · rw [realized_append,List.nodup_append]
    exact ⟨X.distinct,Y.distinct,fun r R u V E => (Y.fresh u V).2 (E ▸ U r R)⟩
  · intro rs S
    rcases List.mem_append.mp S with S|S
    · exact X.positive rs S
    · exact Y.positive rs S

theorem holes_nodup (A : Finset ℕ) : (holesList A).Nodup := by
  change Multiset.Nodup (↑(holesList A) : Multiset ℕ)
  rw [holesList,sortedHoles_val]
  exact A.nodup

theorem holes_set (A : Finset ℕ) : (holesList A).toFinset=A := by
  ext x
  simp

def encodeSet (A : Finset ℕ) : List Run := singletons (holesList A)

theorem encodeSet_positive (A : Finset ℕ) : ∀ r∈encodeSet A,r.lo<r.hi := by
  intro r R
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp R
  exact Nat.lt_succ_self n

theorem encodeSet_mem (A : Finset ℕ) (r : ℕ) : r∈expandRuns (encodeSet A) ↔ r∈A := by
  rw [encodeSet,expand_singletons,mem_holesList]

theorem encodeSet_nodup (A : Finset ℕ) : (expandRuns (encodeSet A)).Nodup := by
  rw [encodeSet,expand_singletons]
  exact holes_nodup _

theorem encodeSet_mass (A : Finset ℕ) : runMass (encodeSet A)=BurningBand.mass A := by
  rw [← runMass_expand,encodeSet,expand_singletons]
  rw [BurningOrdinary.mass_eq_toFinset _ (holes_nodup _),holes_set]
  rfl

theorem singletonLedger {H : Finset ℕ} {m d : ℕ} {A : Finset ℕ}
    (ready : ∀ r∈A,r<m ∧ r∉H) (quota : d≤BurningBand.mass A) :
    Ledger H m [d] [encodeSet A] := by
  refine ⟨.cons (by simpa [encodeSet_mass] using quota) .nil,?_,?_,?_⟩
  · intro r R
    simp only [realized,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil] at R
    exact ready _ ((encodeSet_mem _ _).mp R)
  · simpa [realized] using encodeSet_nodup A
  · intro rs R
    obtain rfl := List.mem_singleton.mp R
    exact encodeSet_positive A

theorem quotas_ofFn {s : ℕ} (d : Fin s→ℕ) (rs : Fin s→List Run)
    (H : ∀ i,d i≤runMass (rs i)) :
    List.Forall₂ (fun D R => D≤runMass R) (List.ofFn d) (List.ofFn rs) := by
  apply List.forall₂_of_length_eq_of_get
  · simp
  · intro i V W
    simpa only [List.get_eq_getElem,List.getElem_ofFn] using H ⟨i,by simpa using V⟩

theorem ledger_of_sets {s m : ℕ} {H : Finset ℕ} (d : Profile s) (F : Fin s→Finset ℕ)
    (A : Valid m H d F) : Ledger H m (List.ofFn d) (List.ofFn fun i => encodeSet (F i)) := by
  have E : realized (List.ofFn fun i => encodeSet (F i)) =
      (List.ofFn fun i => holesList (F i)).flatten := by
    simp [realized,encodeSet,expand_singletons,List.map_ofFn,Function.comp_def]
  refine ⟨quotas_ofFn d _ (fun i => by simpa [encodeSet_mass] using A.cover i),?_,?_,?_⟩
  · intro r R
    rw [E] at R
    obtain ⟨l,L,K⟩ := List.mem_flatten.mp R
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp L
    exact A.usable i r ((mem_holesList _ _).mp K)
  · rw [E,List.nodup_flatten]
    refine ⟨?_,?_⟩
    · intro l L
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp L
      exact holes_nodup _
    · apply List.pairwise_iff_getElem.mpr
      intro i j I J IJ
      have iL : i<s := by simpa using I
      have jL : j<s := by simpa using J
      have ne : (⟨i,iL⟩ : Fin s) ≠ ⟨j,jL⟩ :=
        fun eq => (Nat.ne_of_lt IJ) (congrArg Fin.val eq)
      simp only [List.getElem_ofFn]
      intro r R Q
      exact Finset.disjoint_left.mp (A.sep _ _ ne) ((mem_holesList _ _).mp R) ((mem_holesList _ _).mp Q)
  · intro rs S
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp S
    exact encodeSet_positive (F i)

def prefixHoles {s} (H : Finset ℕ) (F : Fin s→Finset ℕ) : Finset ℕ :=
  H ∪ Finset.univ.biUnion F

theorem prefixHoles_subset {s} (H : Finset ℕ) (F : Fin s→Finset ℕ) :
    H⊆prefixHoles H F := Finset.subset_union_left

theorem prefixHoles_mem {s} (H : Finset ℕ) (F : Fin s→Finset ℕ) :
    ∀ r∈realized (List.ofFn fun i => encodeSet (F i)), r∈prefixHoles H F := by
  intro r R
  change r ∈ (List.map expandRuns _).flatten at R
  rw [List.map_ofFn] at R
  obtain ⟨l,L,K⟩ := List.mem_flatten.mp R
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp L
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,(encodeSet_mem _ _).mp K⟩)

theorem prefixHoles_count {s} (H : Finset ℕ) (F : Fin s→Finset ℕ) :
    (prefixHoles H F).card≤H.card+∑ i,(F i).card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)

theorem prefixHoles_mass {s m} {H : Finset ℕ} {d : Profile s} {F : Fin s→Finset ℕ}
    (A : Valid m H d F) : BurningBand.mass (prefixHoles H F)=BurningBand.mass H+cost F := by
  classical
  have sep : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint F :=
    fun i _ j _ N => A.sep i j N
  have dis : Disjoint H (Finset.univ.biUnion F) := by
    apply Finset.disjoint_left.mpr
    intro r R N
    obtain ⟨i,_,M⟩ := Finset.mem_biUnion.mp N
    exact (A.usable i r M).2 R
  simp only [BurningBand.mass,prefixHoles,Finset.sum_union dis,Finset.sum_biUnion sep,cost]

theorem prefixHoles_range {s m} {H : Finset ℕ} {d : Profile s} {F : Fin s→Finset ℕ}
    (A : Valid m H d F) (Hrange : ∀ r∈H,r<m) : ∀ r∈prefixHoles H F,r<m := by
  intro r R
  rcases Finset.mem_union.mp R with U|U
  · exact Hrange r U
  · obtain ⟨i,_,J⟩ := Finset.mem_biUnion.mp U
    exact (A.usable i r J).1

#print axioms ledger_of_sets
#print axioms prefixHoles_mass
end BurningVerified.FastRecovery
