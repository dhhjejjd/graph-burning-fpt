import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Find

namespace BurningBand
open scoped BigOperators
def wt (r : ℕ) := 2*r+1
def mass (S : Finset ℕ) := ∑ r ∈ S, wt r
def cost {s : ℕ} (F : Fin s→Finset ℕ) := ∑ i, mass (F i)

structure Valid {s : ℕ} (m : ℕ) (H : Finset ℕ) (d : Fin s→ℕ) (F : Fin s→Finset ℕ) : Prop where
  usable : ∀ i r, r∈F i → r<m ∧ r∉H
  cover : ∀ i, d i≤mass (F i)
  sep : ∀ i j, i≠j → Disjoint (F i) (F j)

theorem replace {s m : ℕ} {H : Finset ℕ} {d : Fin s→ℕ} {F : Fin s→Finset ℕ}
    (A : Valid m H d F) (i : Fin s) (r : ℕ) (U : r<m ∧ r∉H)
    (C : d i≤wt r) (N : ∀ j, j≠i → r∉F j) :
    Valid m H d (Function.update F i {r}) := by
  refine ⟨?_,?_,?_⟩
  · intro j x X
    by_cases E : j=i
    · subst j
      simpa using ((show x=r by simpa using X) ▸ U : x<m ∧ x∉H)
    · exact A.usable j x (by simpa [E] using X)
  · intro j
    by_cases E : j=i
    · subst j; simpa [mass] using C
    · simpa [E] using A.cover j
  · intro j k E
    by_cases J : j=i
    · subst j
      simpa [Finset.disjoint_singleton_left,E.symm] using N k E.symm
    · by_cases K : k=i
      · subst k
        simpa [Finset.disjoint_singleton_right,J] using N j J
      · simpa [J,K] using A.sep j k E

theorem replace_cheaper {s : ℕ} (F : Fin s→Finset ℕ) (i : Fin s) (r : ℕ)
    (L : wt r<mass (F i)) : cost (Function.update F i {r})<cost F := by
  unfold cost
  apply Finset.sum_lt_sum
  · intro j _
    by_cases E : j=i
    · subst j; simpa [mass] using L.le
    · simp [E]
  · exact ⟨i,Finset.mem_univ _,by simpa [mass] using L⟩

theorem min_below {s m D : ℕ} {H : Finset ℕ} {d : Fin s→ℕ} {F : Fin s→Finset ℕ}
    (A : Valid m H d F) (top : ∀ i, d i≤D)
    (M : ∀ G, Valid m H d G → cost F≤cost G) :
    ∀ i r, r∈F i → r<min m (D/2+s+H.card) := by
  classical
  let R := D/2
  let B := R+s+H.card
  have enough (i : Fin s) {r : ℕ} (L : R≤r) : d i≤wt r := by
    have T := top i
    dsimp [R] at L
    unfold wt
    omega
  have single (i : Fin s) (r : ℕ) (P : r∈F i) (L : R≤r) : F i={r} := by
    apply Finset.Subset.antisymm _ (by simp [P])
    intro x X
    by_contra N
    have E : x≠r := by simpa using N
    have C : wt r<mass (F i) := by
      have Z := Finset.sum_lt_sum_of_subset (f:=wt) (show {r}⊆F i by simp [P])
        X (by simpa using E) (by simp [wt]) (fun _ _ _ => Nat.zero_le _)
      simpa [mass] using Z
    have fresh : ∀ j, j≠i → r∉F j := fun j N J =>
      (Finset.disjoint_left.mp (A.sep i j N.symm)) P J
    exact (Nat.not_lt_of_ge (M _ (replace A i r (A.usable i r P) (enough i L) fresh))) (replace_cheaper F i r C)
  intro i r P
  apply Nat.lt_min.mpr ⟨(A.usable i r P).1,?_⟩
  change r<B
  by_contra! notLt
  have E : F i={r} := single i r P (by change R+s+H.card≤r at notLt; omega)
  let Q := Finset.Ico R B
  let Z := (Finset.univ.erase i).biUnion (fun j => Q ∩ F j)
  have cell (j : Fin s) : (Q ∩ F j).card≤1 := by
    by_cases U : ∃ z, z∈Q ∩ F j
    · obtain ⟨z,J⟩ := U
      have W := Finset.mem_inter.mp J
      rw [single j z W.2 (Finset.mem_Ico.mp W.1).1]
      exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    · have W : Q∩F j=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun z J => U ⟨z,J⟩)
      simp [W]
  have CZ : Z.card≤s-1 := by
    calc
      Z.card ≤ ∑ j ∈ Finset.univ.erase i, (Q∩F j).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.univ.erase i, (1:ℕ) := Finset.sum_le_sum (fun j _ => cell j)
      _ = s-1 := by simp
  have CQ : Q.card=s+H.card := by simp [Q,B]; omega
  have nz : 0<s := Nat.zero_lt_of_lt i.isLt
  have miss : ∃ z∈Q,z∉H∪Z := by
    by_contra! N
    have K := (Finset.card_le_card (show Q ⊆ H∪Z from N)).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨z,ZQ,ZZ⟩ := miss
  have zr := Finset.mem_Ico.mp ZQ
  have U : z<m ∧ z∉H :=
    ⟨by have T := (A.usable i r P).1; omega,fun J => ZZ (Finset.mem_union_left _ J)⟩
  have fresh : ∀ j, j≠i → z∉F j := by
    intro j N J
    apply ZZ
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,by simp [N],Finset.mem_inter.mpr ⟨ZQ,J⟩⟩)
  have L : wt z<mass (F i) := by rw [E]; simp [mass,wt]; omega
  exact (Nat.not_lt_of_ge (M _ (replace A i z U (enough i zr.1) fresh))) (replace_cheaper F i z L)

theorem has_minimum_in_band {s m D : ℕ} {H : Finset ℕ} {d : Fin s→ℕ}
    (T : ∀ i,d i≤D) (h : ∃ F, Valid m H d F) :
    ∃ F, Valid m H d F ∧
      (∀ G, Valid m H d G → cost F≤cost G) ∧
      ∀ i r, r∈F i → r<min m (D/2+s+H.card) := by
  classical
  have HN : ∃ n, ∃ G, Valid m H d G ∧ cost G=n := by
    obtain ⟨G,P⟩ := h
    exact ⟨cost G,G,P,rfl⟩
  obtain ⟨F,A,E⟩ := Nat.find_spec HN
  have opt : ∀ G,Valid m H d G→cost F≤cost G := by
    intro G V
    rw [E]
    exact Nat.find_min' HN ⟨G,V,rfl⟩
  exact ⟨F,A,opt,min_below A T opt⟩

#print axioms has_minimum_in_band
#print axioms min_below
end BurningBand
