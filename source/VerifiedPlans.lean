import TreeComplete
set_option maxHeartbeats 4300000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

structure TightUse (n : ℕ) where
  raw : Fin (n+1)→ℤ
  value : ℚ
  plus : BoundUse
  minus : BoundUse

def tightPlan {n : ℕ} (base : List Row) (D : TightUse n) : Option (SplitPlan n) :=
  let b := primitiveNormal D.raw
  let a := castNormal b
  if decide (divisor b=1) && checkBoundUse base a D.value D.plus &&
      checkBoundUse base (-a) (-D.value) D.minus then
    some ⟨b,ceilR D.value,windowCount (ceilR D.value) D.value.floor⟩
  else none

theorem tightPlan_ready {n : ℕ} (base : List Row) (D : TightUse n) (P : SplitPlan n)
    (E : tightPlan base D=some P) (cap : ℕ→ℕ) (H : 1≤cap (n+1)) :
    PlanReady cap base P := by
  unfold tightPlan at E
  dsimp only at E
  split at E
  · rename_i S
    cases E
    simp only [Bool.and_eq_true,decide_eq_true_eq] at S
    obtain ⟨⟨A,B⟩,C⟩ := S
    have K (v : ℕ→ℚ) (V : System v base) :
        D.value≤lin v (denseTerms (primitiveNormal D.raw)) ∧
        lin v (denseTerms (primitiveNormal D.raw))≤D.value := by
      have P := checkBoundUse_sound _ _ _ _ B v V
      have Q := checkBoundUse_sound _ _ _ _ C v V
      rw [qdotN_neg_left] at Q
      rw [lin_dense]
      exact ⟨neg_le_neg_iff.mp Q,P⟩
    exact ⟨(constant_window_le_one _).trans H,A,interval_tails _ _ _ _ le_rfl K⟩
  · contradiction

def fullPlan {n : ℕ} (base : List Row) (C : AffineBoxUse (n+1)) (T : ℕ)
    (oracle : Numbered→Option (List ℤ)) : Option (SplitPlan n) :=
  if checkSimplexBox base C then do
    let a ← proposeAuxDirection oracle C T
    let b := primitiveNormal a
    let l := ceilR (chartRange C b).1
    some ⟨b,l,windowCount l (chartRange C b).2.floor⟩
  else none

theorem fullPlan_ready {n : ℕ} (base : List Row) (C : AffineBoxUse (n+1)) (T : ℕ)
    (oracle : Numbered→Option (List ℤ)) (P : SplitPlan n)
    (E : fullPlan base C T oracle=some P) (cap : ℕ→ℕ) (H : 4*(n+1)*T+1≤cap (n+1)) :
    PlanReady cap base P := by
  unfold fullPlan at E
  split at E
  · rename_i S
    obtain ⟨a,P',Q⟩ := Option.bind_eq_some_iff.mp E
    dsimp only at Q
    cases Q
    have D := proposeAuxDirection_sound oracle C T a P'
    exact ⟨(chartRange_count C a T D).trans H,(checkAuxDirection_sound C a T D).1,
      chartSystems_infeasible base C a S⟩
  · contradiction

def cubicLevelCap (c d : ℕ) := 4*c*d^3+1

def plannerWith (c : ℕ) (tight : (n : ℕ)→List Row→Option (TightUse n))
    (chart : (n : ℕ)→List Row→Option (AffineBoxUse (n+1)))
    (oracle : Numbered→Option (List ℤ)) : PlanOracle :=
  fun n base =>
    match (tight n base).bind (tightPlan base) with
    | some P => some P
    | none => (chart n base).bind fun C=>fullPlan base C (c*(n+1)^2) oracle

theorem plannerWith_ready_oracle (c : ℕ) (tight : (n : ℕ)→List Row→Option (TightUse n))
    (chart : (n : ℕ)→List Row→Option (AffineBoxUse (n+1)))
    (oracle : Numbered→Option (List ℤ))
    (G : ∀ n base,wellScoped (n+1) base → BoundedRelaxation ⟨n+1,base⟩ →
      RationalFeasible base → (¬∃ xs,check ⟨n+1,base⟩ xs=true) →
      (∃ D P,tight n base=some D ∧ tightPlan base D=some P) ∨
      ∃ C,chart n base=some C ∧ checkSimplexBox base C=true ∧
        IntegerWidthAtMost (n:=n+1) base (c*(n+1)^2) ∧
        ∀ A∈allAuxMatrices C (c*(n+1)^2),(∃ xs,check A xs=true) →
          ∃ xs,oracle A=some xs ∧ check A xs=true) :
    PlannerReady (cubicLevelCap c) (plannerWith c tight chart oracle) := by
  intro n base W B R N
  cases E : (tight n base).bind (tightPlan base) with
  | some P =>
    obtain ⟨D,_,E'⟩ := Option.bind_eq_some_iff.mp E
    exact ⟨P,by simp [plannerWith,E],tightPlan_ready base D P E' _ (by simp [cubicLevelCap])⟩
  | none =>
    rcases G n base W B R N with ⟨D,P,R,S⟩|⟨C,P,S,X,O⟩
    · simp [R,S] at E
    · obtain ⟨a,A⟩ := proposeAuxDirection_complete oracle C _ O (simplex_width_enters_aux _ _ _ S X)
      let b := primitiveNormal a
      let lo := ceilR (chartRange C b).1
      have T : ∃ P,fullPlan base C (c*(n+1)^2) oracle=some P :=
        ⟨⟨b,lo,windowCount lo (chartRange C b).2.floor⟩,by simp [fullPlan,S,A,b,lo]⟩
      obtain ⟨P',Q⟩ := T
      refine ⟨P',by simp [plannerWith,E,P,Q],fullPlan_ready base C _ oracle P' Q _ ?_⟩
      unfold cubicLevelCap
      exact le_of_eq (by ring)

#print axioms tightPlan_ready
#print axioms fullPlan_ready
#print axioms plannerWith_ready_oracle
end BurningVerified.Symbolic.Refute.Transport
