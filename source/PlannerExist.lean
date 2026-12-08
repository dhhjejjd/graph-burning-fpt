import TightHeight
import TightOriginal
import ReadyBudget
set_option maxHeartbeats 5700000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

theorem scoped_feasible_fun {d : ℕ} {base : List Row} (W : wellScoped d base)
    (R : RationalFeasible base) : ∃ x : QVec d,System (extendRat x) base := by
  obtain ⟨v,V⟩ := R
  let x : QVec d := fun i=>v i.val
  refine ⟨x,fun r R=>?_⟩
  have G := V r R
  change lin v r.terms≤_ at G
  change lin (extendRat x) r.terms≤_
  rw [sparse_lin _ (W _ R)] at G ⊢
  simpa only [extendRat_fin,x] using G

/-- Mathematical selection only; the computational time of finding an accepted
    witness is not part of this definition. -/
noncomputable def properTight (n : ℕ) (base : List Row) : Option (TightUse n) := by
  classical
  exact if h : ∃ D : TightUse n,OriginalTight base D ∧ ∃ P,tightPlan base D=some P then some (Classical.choose h) else none

noncomputable def properChart (n : ℕ) (base : List Row) : Option (AffineBoxUse (n+1)) := by
  classical
  exact if h : ∃ C : AffineBoxUse (n+1),checkSimplexBox base C=true ∧
        ∀ j,ActivePoint base (chartPoints C j) then some (Classical.choose h) else none

noncomputable def exactAuxSelect (A : Numbered) : Option (List ℤ) := by
  classical
  exact if h : ∃ xs,check A xs=true then some (Classical.choose h) else none

noncomputable def exactLeafSelect (A : Numbered) : Option (List Use) := by
  classical
  exact if h : ∃ us,checkNumbered A (.close us)=true then some (Classical.choose h) else none

def UniformFlatness (c : ℕ) : Prop :=
  ∀ n base,wellScoped (n+1) base → BoundedRelaxation ⟨n+1,base⟩ →
    SpansFull (d:=n+1) base → (¬∃ xs,check ⟨n+1,base⟩ xs=true) →
    IntegerWidthAtMost (n:=n+1) base (c*(n+1)^2)

theorem selectedPlanner_ready (c : ℕ) (G : UniformFlatness c) :
    PlannerReady (cubicLevelCap c) (plannerWith c properTight properChart exactAuxSelect) := by
  apply plannerWith_ready_oracle
  intro n base W B R N
  classical
  by_cases F : SpansFull (d:=n+1) base
  · right
    have H := full_checked_chart W B F
    refine ⟨Classical.choose H,by simp [properChart,H],(Classical.choose_spec H).1,G n base W B F N,?_⟩
    intro A _ E
    exact ⟨Classical.choose E,by simp [exactAuxSelect,E],Classical.choose_spec E⟩
  · left
    have H := tight_original_exists W B (scoped_feasible_fun W R) F
    obtain ⟨P,E⟩ := (Classical.choose_spec H).2
    exact ⟨Classical.choose H,P,by simp [properTight,H],E⟩

theorem selectedLeaf_ready : LeafReady exactLeafSelect := by
  intro A W F
  classical
  have H := rational_false_close A W F
  exact ⟨Classical.choose H,by simp [exactLeafSelect,H],Classical.choose_spec H⟩

/-- With the explicit flatness hypothesis, existence of a small certified
    full tree needs no separate assumptions on chart, auxiliary ILP, or
    rational-infeasibility certificate availability. -/
theorem exists_checked_cubic_refutation (c : ℕ) (G : UniformFlatness c)
    (A : Numbered) (W : wellScoped A.width A.rows) (B : BoundedRelaxation A)
    (N : ¬∃ xs,check A xs=true) :
    ∃ p,checkNumbered A p=true ∧ Planar.purePlanarTree p=true ∧
      (proofShape p).leaves≤(cubicBudgetBase c A.width)^A.width ∧
      (proofShape p).nodes+1≤treeNodeBudget c A.width := by
  obtain ⟨d,base⟩ := A
  obtain ⟨p,P⟩ := boundedTree_total _ _ _ (selectedPlanner_ready c G) selectedLeaf_ready d base W B N
  exact ⟨p,cubic_cert_bound c d d le_rfl _ _ base p P⟩

#print axioms exists_checked_cubic_refutation
end BurningVerified.Symbolic.Refute.Transport
