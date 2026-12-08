import MixedCapacity

namespace BurningVerified.CapacityList
open Corridors
open scoped BigOperators

abbrev RSet (m : ℕ) := Finset (Fin m)

def mass {m} (A : RSet m) : ℕ := ∑ r ∈ A, capacity r

def freeMass {m} (S : RSet m) : ℕ := m^2-mass S

theorem mass_le {m} (S : RSet m) : mass S ≤ m^2 := by
  rw [← total_capacity]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

theorem mass_union {m} {A B : RSet m} (h : Disjoint A B) :
    mass (A∪B) = mass A + mass B :=
  Finset.sum_union h

/-- Actual disjoint assignment to a list of demands, with S excluded. -/
inductive Fit {m : ℕ} : RSet m → List ℕ → Prop
  | nil (S) : Fit S []
  | cons {S A : RSet m} {d : ℕ} {ds : List ℕ}
      (avoid : Disjoint A S) (enough : d ≤ mass A)
      (later : Fit (S∪A) ds) : Fit S (d::ds)

theorem Fit.relax {m} {S S' : RSet m} {ds : List ℕ} (fit : Fit S ds) (sub : S' ⊆ S) :
    Fit S' ds := by
  induction fit generalizing S' with
  | nil => exact .nil _
  | cons avoid enough later ih =>
    exact .cons (avoid.mono_right sub) enough (ih (Finset.union_subset_union sub (by rfl)))

theorem Fit.budget {m} {S : RSet m} {ds : List ℕ} (fit : Fit S ds) :
    ds.sum ≤ freeMass S := by
  induction fit with
  | nil => simp
  | @cons S A d ds avoid enough later ih =>
    have b := mass_le (S∪A)
    rw [mass_union avoid.symm] at b
    unfold freeMass at ih ⊢
    rw [mass_union avoid.symm] at ih
    simp only [List.sum_cons]
    omega

theorem Fit.permute {m} {A B : List ℕ} (P : A.Perm B) {S : RSet m} (F : Fit S A) :
    Fit S B := by
  induction P generalizing S with
  | nil => exact .nil _
  | cons d P ih =>
    cases F with
    | cons avoid enough later => exact .cons avoid enough (ih later)
  | swap d e l =>
    cases F with
    | @cons S X _ _ aX mX F =>
      cases F with
      | @cons _ Y _ _ aY mY tail =>
        have ay := aY.mono_right (Finset.subset_union_left : S ⊆ S ∪ X)
        have xy := (aY.mono_right (Finset.subset_union_right : X ⊆ S ∪ X)).symm
        have ax : Disjoint X (S∪Y) := Finset.disjoint_union_right.mpr ⟨aX,xy⟩
        rw [Finset.union_right_comm S X Y] at tail
        exact .cons ay mY (.cons ax mX tail)
  | trans _ _ ih1 ih2 => exact ih2 (ih1 F)

theorem indexed_fit_iff {m c : ℕ} (S : RSet m) (D : Fin c → ℕ) :
    Fit S (List.ofFn D) ↔
      ∃ O : Fin c → RSet m, (∀ i, Disjoint (O i) S) ∧
        (∀ i j, i≠j → Disjoint (O i) (O j)) ∧ ∀ i, D i ≤ mass (O i) := by
  induction c generalizing S with
  | zero =>
    constructor
    · intro _
      exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    · intro _
      rw [List.ofFn_zero]
      exact .nil _
  | succ c ih =>
    rw [List.ofFn_succ]
    constructor
    · intro F
      cases F with
      | @cons _ A _ _ no w tail =>
        obtain ⟨O,avoid,sep,enough⟩ := (ih (S∪A) (fun i => D i.succ)).mp tail
        let R : Fin (c+1) → RSet m := Fin.cases A O
        refine ⟨R,?_,?_,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => exact no
          | succ i => exact (avoid i).mono_right Finset.subset_union_left
        · intro i j ne
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => exact (ne rfl).elim
            | succ j => exact ((avoid j).mono_right Finset.subset_union_right).symm
          | succ i =>
            cases j using Fin.cases with
            | zero => exact (avoid i).mono_right Finset.subset_union_right
            | succ j => exact sep i j (fun e => ne (congrArg Fin.succ e))
        · intro i
          cases i using Fin.cases with
          | zero => exact w
          | succ i => exact enough i
    · rintro ⟨O,avoid,sep,enough⟩
      refine .cons (avoid 0) (enough 0) ((ih (S∪O 0) (fun i => D i.succ)).mpr ?_)
      refine ⟨fun i => O i.succ,?_,?_,fun i => enough i.succ⟩
      · intro i
        apply Finset.disjoint_union_right.mpr
        exact ⟨avoid i.succ,sep i.succ 0 (by
          intro e
          have z := congrArg Fin.val e
          change i.val+1=0 at z
          omega)⟩
      · intro i j ne
        exact sep i.succ j.succ (fun e => ne (Fin.succ_inj.mp e))

theorem large_fit {m : ℕ} (S : RSet m) (d : ℕ) (ds : List ℕ) (n : ℕ)
    (K : BurningPartition.admissible ds.length S.card n)
    (large : ∀ e∈d::ds, (2^n)^2≤e)
    (budget : (d::ds).sum ≤ freeMass S) : Fit S (d::ds) := by
  let D : Fin (ds.length+1) → ℕ := fun i => (d::ds)[i.val]
  have H : List.ofFn D = d::ds := by exact @List.ofFn_getElem ℕ (d::ds)
  have W : ∑ i, D i ≤ m^2 - ∑ r ∈ S, capacity r := by
    rw [← List.sum_ofFn,H]
    exact budget
  have giant : ∀ i, (2^n)^2≤D i := fun i => large _ (List.getElem_mem i.isLt)
  obtain ⟨O,avoid,sep,enough⟩ := large_capacity_bins m ds.length n S D K giant W
  rw [← H]
  exact (indexed_fit_iff S D).mpr ⟨O,avoid,sep,enough⟩

#print axioms Fit.permute
#print axioms indexed_fit_iff
#print axioms large_fit
end BurningVerified.CapacityList
