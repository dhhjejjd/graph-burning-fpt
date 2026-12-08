import BoundedCosts
import WeightedVolume

namespace BurningVerified.Volume

def targetRowCap {n : ℕ} (w : Fin n → ℕ) (U : Finset (Fin n)) (row : TaggedRow n) : ℕ :=
  (row.map fun c => weightMass w (U∩c.2)).foldr max 0

def remainingCapacity {n : ℕ} (w : Fin n → ℕ) (U : Finset (Fin n)) (rows : List (TaggedRow n)) : ℕ :=
  (rows.map (targetRowCap w U)).sum

theorem targetRowCap_mem {n : ℕ} (w : Fin n → ℕ) (U : Finset (Fin n))
    (row : TaggedRow n) (c : Fin n × Finset (Fin n)) (H : c∈row) :
    weightMass w (U∩c.2)≤targetRowCap w U row := by
  apply max_mem
  exact List.mem_map_of_mem H

theorem targetRowCap_mono {n : ℕ} (w : Fin n → ℕ) (U V : Finset (Fin n))
    (row : TaggedRow n) (H : U⊆V) :
    targetRowCap w U row≤targetRowCap w V row := by
  induction row with
  | nil => exact le_rfl
  | cons a row I =>
    have X : U∩a.2 ⊆ V∩a.2 := fun _ C =>
      Finset.mem_inter.mpr ⟨H (Finset.mem_inter.mp C).1,(Finset.mem_inter.mp C).2⟩
    exact max_le_max (weightMass_mono w X) I

theorem remainingCapacity_mono {n : ℕ} (w : Fin n → ℕ) (U V : Finset (Fin n))
    (rows : List (TaggedRow n)) (H : U⊆V) :
    remainingCapacity w U rows≤remainingCapacity w V rows := by
  induction rows with
  | nil => exact le_rfl
  | cons row rows I =>
    exact Nat.add_le_add (targetRowCap_mono w U V row H) I

theorem residual_partition_mass {n : ℕ} (w : Fin n → ℕ) (U B : Finset (Fin n)) :
    weightMass w U=weightMass w (U\B)+weightMass w (U∩B) := by
  have F : (U\B)∪(U∩B)=U := by
    ext v
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have D : Disjoint (U\B) (U∩B) := by
    apply Finset.disjoint_left.mpr
    intro v H V
    exact (Finset.mem_sdiff.mp H).2 (Finset.mem_inter.mp V).2
  unfold weightMass
  rw [← Finset.sum_union D,F]

/-- Each row contributes at most its largest intersection with the current
    target. This proof makes no graph assumption about the supplied rows. -/
theorem residual_capacity_of_some {n : ℕ} (w : Fin n → ℕ)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) (xs : List (Fin n))
    (P : residualSearch rows U=some xs) : weightMass w U≤remainingCapacity w U rows := by
  induction rows generalizing U xs with
  | nil =>
    by_cases H : U=∅
    · simp [H,weightMass,remainingCapacity]
    · simp [residualSearch,H] at P
  | cons row rows I =>
    change row.findSome? (fun c => (residualSearch rows (U\c.2)).map (c.1::·))=some xs at P
    obtain ⟨c,C,R⟩ := List.exists_of_findSome?_eq_some P
    cases E : residualSearch rows (U\c.2) with
    | none => simp [E] at R
    | some ys =>
      have A := I (U\c.2) ys E
      have B := remainingCapacity_mono w (U\c.2) U rows Finset.sdiff_subset
      have D := targetRowCap_mem w U row c C
      rw [residual_partition_mass w U c.2]
      change weightMass w (U\c.2)+weightMass w (U∩c.2) ≤
        targetRowCap w U row+remainingCapacity w U rows
      omega

abbrev ResidualCut (n : ℕ) := List (TaggedRow n) → Finset (Fin n) → Bool
def SafeCut {n : ℕ} (cut : ResidualCut n) : Prop :=
  ∀ rows U,cut rows U=true → residualSearch rows U=none

def weightedCut {n : ℕ} (w : Fin n → ℕ) : ResidualCut n :=
  fun rows U => decide (remainingCapacity w U rows<weightMass w U)

theorem weightedCut_safe {n : ℕ} (w : Fin n → ℕ) : SafeCut (weightedCut w) := by
  intro rows U H
  have B : remainingCapacity w U rows<weightMass w U := of_decide_eq_true H
  cases E : residualSearch rows U with
  | none => rfl
  | some xs => exact ((not_le_of_gt B) (residual_capacity_of_some w rows U xs E)).elim

def cardinalCut {n : ℕ} : ResidualCut n := fun rows U =>
  decide ((rows.map (fun row => rowCap U (row.map Prod.snd))).sum<U.card)

theorem cardinalCut_as_weighted {n : ℕ} (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    cardinalCut rows U=weightedCut (fun _ => 1) rows U := by
  have X (s : Finset (Fin n)) : weightMass (fun _ => 1) s=s.card := by simp [weightMass]
  have Y (r : TaggedRow n) : targetRowCap (fun _ => 1) U r=rowCap U (r.map Prod.snd) := by
    simp [targetRowCap,rowCap,List.map_map,Function.comp_def,X]
  have Z := funext Y
  simp [cardinalCut,weightedCut,remainingCapacity,X,Z]

theorem cardinalCut_safe {n : ℕ} : SafeCut (cardinalCut : ResidualCut n) := by
  intro rows U H
  rw [cardinalCut_as_weighted] at H
  exact weightedCut_safe _ rows U H

def bothCuts {n : ℕ} (w : Fin n → ℕ) : ResidualCut n :=
  fun rows U => cardinalCut rows U || weightedCut w rows U

theorem bothCuts_safe {n : ℕ} (w : Fin n → ℕ) : SafeCut (bothCuts w) := by
  intro rows U H
  rcases Bool.or_eq_true_iff.mp H with H|H
  · exact cardinalCut_safe rows U H
  · exact weightedCut_safe w rows U H

/-- Comparison for two ordered short-circuiting scans. The first successful
    result (not just its existence) is preserved. -/
theorem measuredFirst_compare {α β : Type} (f g : α → Option β × ℕ)
    (xs : List α) (H : ∀ x∈xs,(f x).1=(g x).1 ∧ (f x).2≤(g x).2) :
    (measuredFirst f xs).1=(measuredFirst g xs).1 ∧
      (measuredFirst f xs).2≤(measuredFirst g xs).2 := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs I =>
    obtain ⟨A,B⟩ := H x (by simp)
    obtain ⟨C,D⟩ := I (fun y Y => H y (by simp [Y]))
    cases E : (g x).1 with
    | none =>
      have F : (f x).1=none := A.trans E
      simp only [measuredFirst,E,F]
      exact ⟨C,Nat.add_le_add B D⟩
    | some b =>
      simp only [measuredFirst,E,A]
      exact ⟨True.intro,B⟩

theorem residualMeasured_positive {n : ℕ} (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    1≤(residualMeasured rows U).2 := by
  cases rows <;> simp [residualMeasured]

/-- Counts visited recursive nodes, including one for a cut root. It does
    not count the arithmetic or set-intersection work of the cut. -/
def residualPruned {n : ℕ} (cut : ResidualCut n) :
    List (TaggedRow n) → Finset (Fin n) → Option (List (Fin n)) × ℕ
  | [],U => (if U=∅ then some [] else none,1)
  | row::rows,U =>
    if cut (row::rows) U then (none,1)
    else
      let S := measuredFirst (fun c =>
        let R := residualPruned cut rows (U\c.2)
        (R.1.map (c.1::·),R.2)) row
      (S.1,1+S.2)

theorem residualPruned_compare {n : ℕ} (cut : ResidualCut n) (H : SafeCut cut)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    (residualPruned cut rows U).1=(residualMeasured rows U).1 ∧
      (residualPruned cut rows U).2≤(residualMeasured rows U).2 := by
  induction rows generalizing U with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons row rows I =>
    by_cases J : cut (row::rows) U=true
    · rw [residualPruned,if_pos J]
      exact ⟨((residualMeasured_fst _ _).trans (H _ _ J)).symm,
        residualMeasured_positive _ _⟩
    · rw [residualPruned,if_neg J,residualMeasured]
      let f := fun c : Fin n × Finset (Fin n) =>
        let R := residualPruned cut rows (U\c.2)
        (R.1.map (c.1::·),R.2)
      let g := fun c : Fin n × Finset (Fin n) =>
        let R := residualMeasured rows (U\c.2)
        (R.1.map (c.1::·),R.2)
      have ⟨P,Q⟩ := measuredFirst_compare f g row (fun c _ =>
        ⟨congrArg (Option.map (c.1::·)) (I _).1,(I _).2⟩)
      exact ⟨P,Nat.add_le_add_left Q 1⟩

theorem residualPruned_eq {n : ℕ} (cut : ResidualCut n) (H : SafeCut cut)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    (residualPruned cut rows U).1=residualSearch rows U :=
  (residualPruned_compare cut H rows U).1.trans (residualMeasured_fst rows U)

/-- The plain execution path does not accumulate diagnostic node counters. -/
def residualPrunedFast {n : ℕ} (cut : ResidualCut n) :
    List (TaggedRow n) → Finset (Fin n) → Option (List (Fin n))
  | [],U => if U=∅ then some [] else none
  | row::rows,U =>
    if cut (row::rows) U then none
    else row.findSome? (fun c => (residualPrunedFast cut rows (U \ c.2)).map (c.1::·))

theorem residualPrunedFast_fst {n : ℕ} (cut : ResidualCut n)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    residualPrunedFast cut rows U=(residualPruned cut rows U).1 := by
  induction rows generalizing U with
  | nil => rfl
  | cons row rows I =>
    by_cases E : cut (row::rows) U=true
    · simp [residualPrunedFast,residualPruned,E]
    · simp [residualPrunedFast,residualPruned,E,measuredFirst_fst,I]

theorem residualPrunedFast_eq {n : ℕ} (cut : ResidualCut n) (H : SafeCut cut)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    residualPrunedFast cut rows U=residualSearch rows U :=
  (residualPrunedFast_fst cut rows U).trans (residualPruned_eq cut H rows U)

/-- Stronger cuts cannot visit more nodes than weaker cuts in this measure. -/
theorem residualPruned_stronger {n : ℕ} (weak strong : ResidualCut n)
    (W : SafeCut weak) (S : SafeCut strong)
    (Dom : ∀ rows U,weak rows U=true → strong rows U=true)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    (residualPruned strong rows U).2≤(residualPruned weak rows U).2 := by
  induction rows generalizing U with
  | nil => exact le_rfl
  | cons row rows I =>
    by_cases A : weak (row::rows) U=true
    · have B := Dom (row::rows) U A
      simp [residualPruned,A,B]
    · by_cases B : strong (row::rows) U=true
      · simp [residualPruned,A,B]
      · rw [residualPruned,if_neg B,residualPruned,if_neg A]
        let f := fun c : Fin n × Finset (Fin n) =>
          let R := residualPruned strong rows (U\c.2)
          (R.1.map (c.1::·),R.2)
        let g := fun c : Fin n × Finset (Fin n) =>
          let R := residualPruned weak rows (U\c.2)
          (R.1.map (c.1::·),R.2)
        have P := measuredFirst_compare f g row (fun c _ =>
          ⟨congrArg (Option.map (c.1::·))
            ((residualPruned_eq strong S rows _).trans (residualPruned_eq weak W rows _).symm),I _⟩)
        exact Nat.add_le_add_left P.2 1

#print axioms residualPrunedFast_eq
#print axioms residualPruned_stronger
#print axioms residual_capacity_of_some
#print axioms weightedCut_safe
#print axioms cardinalCut_safe
#print axioms residualPruned_compare
#print axioms residualPruned_eq
end BurningVerified.Volume
