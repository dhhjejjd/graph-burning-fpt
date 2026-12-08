import BoundedTree
set_option maxHeartbeats 4400000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

def PlanReady {n : ℕ} (cap : ℕ→ℕ) (base : List Row) (P : SplitPlan n) : Prop :=
  P.levels≤cap (n+1) ∧ divisor P.dir=1 ∧
    ¬RationalFeasible (low (denseTerms P.dir) (P.lo-1)::base) ∧
    ¬RationalFeasible (windowEnd P.dir base P.lo P.levels)

def LeafReady (leaf : LeafOracle) : Prop :=
  ∀ A,wellScoped A.width A.rows → ¬RationalFeasible A.rows →
    ∃ us,leaf A=some us ∧ checkNumbered A (.close us)=true

def PlannerReady (cap : ℕ→ℕ) (plan : PlanOracle) : Prop :=
  ∀ n base,wellScoped (n+1) base → BoundedRelaxation ⟨n+1,base⟩ →
    RationalFeasible base → (¬∃ xs,check ⟨n+1,base⟩ xs=true) →
      ∃ P,plan n base=some P ∧ PlanReady cap base P

theorem checkedLeaf_complete (leaf : LeafOracle) (L : LeafReady leaf)
    (A : Numbered) (W : wellScoped A.width A.rows) (N : ¬RationalFeasible A.rows) :
    ∃ p,checkedLeaf leaf A=some p := by
  obtain ⟨us,U,V⟩ := L A W N
  exact ⟨.close us,by simp [checkedLeaf,U,V,Bind.bind,Option.bind]⟩

theorem boundedTree_total (cap : ℕ→ℕ) (plan : PlanOracle) (leaf : LeafOracle)
    (G : PlannerReady cap plan) (F : LeafReady leaf)
    (n : ℕ) (base : List Row) (W : wellScoped n base) (B : BoundedRelaxation ⟨n,base⟩)
    (N : ¬∃ xs,check ⟨n,base⟩ xs=true) :
    ∃ p,boundedTree cap plan leaf n base=some p := by
  induction n generalizing base with
  | zero => exact checkedLeaf_complete leaf F ⟨0,base⟩ W (fun R=>N ((zero_rational_iff _ W).mp R))
  | succ n ih =>
    cases E : checkedLeaf leaf ⟨n+1,base⟩ with
    | some p => exact ⟨p,by simp [boundedTree,E]⟩
    | none =>
      have R : RationalFeasible base := by
        by_contra A
        obtain ⟨p,P⟩ := checkedLeaf_complete leaf F ⟨n+1,base⟩ W A
        rw [E] at P
        contradiction
      obtain ⟨P,J,S,A,L,U⟩ := G n base W B R N
      have LL : wellScoped (n+1) (low (denseTerms P.dir) (P.lo-1)::base) :=
        addScopedRow W _ (dense_scope _)
      have UU := end_scope P.dir base P.lo P.levels W
      obtain ⟨l,L,L'⟩ := F ⟨n+1,low (denseTerms P.dir) (P.lo-1)::base⟩ LL L
      obtain ⟨r,U,U'⟩ := F ⟨n+1,windowEnd P.dir base P.lo P.levels⟩ UU U
      have K (c : Numbered) (C : c∈windowChildren P.dir base P.lo P.levels) :
          ∃ p,boundedTree cap plan leaf n c.rows=some p ∧ checkNumbered c p=true ∧ purePlanarTree p=true := by
        obtain ⟨D,H,I⟩ := windowChildren_bounded P.dir base P.lo P.levels W B c C
        have Y := windowChildren_negative P.dir base P.lo P.levels W N c C
        obtain ⟨w,rs⟩ := c
        change w=n at D
        subst w
        obtain ⟨p,R⟩ := ih rs H I Y
        have V := boundedTree_checked cap plan leaf n rs p R
        exact ⟨p,R,V.1,V.2.1⟩
      obtain ⟨ps,PS,CN,OK⟩ := checked_pure_mapM (fun c=>boundedTree cap plan leaf n c.rows) _ K
      rw [children_length] at CN
      rw [← CN] at U' OK
      obtain ⟨p,P'⟩ := pureWindowN_total P.dir base P.lo l r ps W A L' U' OK
      exact ⟨p,by simp [boundedTree,E,J,S,L,U,PS,P',Bind.bind,Option.bind]⟩

theorem boundedTree_exact (cap : ℕ→ℕ) (plan : PlanOracle) (leaf : LeafOracle)
    (G : PlannerReady cap plan) (F : LeafReady leaf) (n : ℕ) (base : List Row)
    (W : wellScoped n base) (B : BoundedRelaxation ⟨n,base⟩) :
    (∃ p,boundedTree cap plan leaf n base=some p) ↔ ¬∃ xs,check ⟨n,base⟩ xs=true := by
  constructor
  · rintro ⟨p,P⟩
    exact checkNumbered_sound _ _ (boundedTree_checked cap plan leaf n base p P).1
  · exact boundedTree_total cap plan leaf G F n base W B

#print axioms boundedTree_exact
end BurningVerified.Symbolic.Refute.Transport
