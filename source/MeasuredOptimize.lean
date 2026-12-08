import GraphMeasured
import FastMatrixBisect
set_option maxHeartbeats 1700000
namespace BurningVerified.Named

open Lean Symbolic Refute

/-- Lower-budget outcomes come from the new dimensional producer.
    On its certified domain a failure proves that the old model producer
    will return a positive plan. -/
def probeAccelerated (A : RawInput) : Except String (Json ⊕ List Proof) :=
  match synthesizeAcceleratedLower A A.m with
  | some ps => .ok (.inr ps)
  | none => match probeFast A with
    | .ok (.inl J) => .ok (.inl J)
    | _ => .error "model recovery failed after a complete negative search"

theorem probeAccelerated_total (A : RawInput) :
    ∃ ans,probeAccelerated A=.ok ans ∧ ProbeOK A ans := by
  cases E : synthesizeAcceleratedLower A A.m with
  | some ps =>
    exact ⟨.inr ps,by simp [probeAccelerated,E],
      synthesizeAcceleratedLower_checked A A.m ps E⟩
  | none =>
    have G : burns A A.m := by
      by_contra H
      obtain ⟨ps,P⟩ := (synthesizeAcceleratedLower_exact A A.m).mpr H
      simp [E] at P
    obtain ⟨J,R⟩ := (probeFast_decision A).mpr G
    exact ⟨.inl J,by simp [probeAccelerated,E,R],probeFast_sound A R⟩

theorem probeAccelerated_sound (A : RawInput) {ans : Json ⊕ List Proof}
    (H : probeAccelerated A=.ok ans) : ProbeOK A ans := by
  obtain ⟨b,B,P⟩ := probeAccelerated_total A
  cases B.symm.trans H
  exact P

theorem probeAccelerated_positive (A : RawInput) :
    (∃ J,probeAccelerated A=.ok (.inl J)) ↔ burns A A.m := by
  constructor
  · rintro ⟨J,H⟩
    by_contra N
    obtain ⟨ps,P⟩ := (synthesizeAcceleratedLower_exact A A.m).mpr N
    simp [probeAccelerated,P] at H
  · intro H
    obtain ⟨ans,E,V⟩ := probeAccelerated_total A
    cases ans with
    | inl J => exact ⟨J,E⟩
    | inr ps => exact (fastRefute_sound A A.m ps V H).elim

/-- The upper endpoint owns a verified plan and the lower endpoint owns
    a refutation for its immediate predecessor. At equality combine them. -/
def acceleratedBisect (A : RawInput) : ℕ → ℕ → ℕ → Json → List Symbolic.Refute.Proof →
    Except String FastOpt
  | 0,l,u,J,ps => if l=u then .ok ⟨l,J,ps⟩ else .error "bisection fuel exhausted"
  | fuel+1,l,u,J,ps =>
    if l=u then .ok ⟨l,J,ps⟩ else do
      let d := l+(u-l)/2
      match ← probeAccelerated (withBudget A d) with
      | .inl P => acceleratedBisect A fuel l d P ps
      | .inr Q => acceleratedBisect A fuel (d+1) u J Q

theorem acceleratedBisect_total (A : RawInput) (f l u : ℕ) (J : Json)
    (ps : List Symbolic.Refute.Proof) (H : l≤u) (F : u-l<2^f)
    (P : ProbeOK (withBudget A u) (.inl J)) (Q : fastLower A l ps=true) :
    ∃ W, acceleratedBisect A f l u J ps=.ok W ∧ W.check A=true := by
  induction f generalizing l u J ps with
  | zero =>
    have E : l=u := by simp at F; omega
    subst u
    have C : fastLower (withBudget A l) (withBudget A l).m ps=true :=
      (fastLower_reset A l l ps).trans Q
    exact ⟨⟨l,J,ps⟩,by simp [acceleratedBisect],verify_with_probe _ J ps P C⟩
  | succ f ih =>
    by_cases E : l=u
    · subst u
      have C : fastLower (withBudget A l) (withBudget A l).m ps=true :=
        (fastLower_reset A l l ps).trans Q
      exact ⟨⟨l,J,ps⟩,by simp [acceleratedBisect],verify_with_probe _ J ps P C⟩
    · let d := l+(u-l)/2
      have L : l≤d := by simp [d]
      have U : d<u := by dsimp [d]; omega
      have F₀ : d-l<2^f := by rw [pow_succ] at F; dsimp [d]; omega
      have F₁ : u-(d+1)<2^f := by rw [pow_succ] at F; dsimp [d]; omega
      obtain ⟨ans,K,C⟩ := probeAccelerated_total (withBudget A d)
      cases ans with
      | inl data =>
        obtain ⟨W,R,V⟩ := ih l d data ps L F₀ C Q
        dsimp [d] at K R
        exact ⟨W,by simp [acceleratedBisect,E,K,R,Bind.bind,Except.bind],V⟩
      | inr neg =>
        have N : fastRefute A d neg=true := by
          change fastRefute (withBudget A d) d neg=true at C
          rwa [fastRefute_reset] at C
        obtain ⟨W,R,V⟩ := ih (d+1) u J neg (by omega) F₁ P N
        dsimp [d] at K R
        exact ⟨W,by simp [acceleratedBisect,E,K,R,Bind.bind,Except.bind],V⟩

def acceleratedOptimize (A : RawInput) : Except String FastOpt := do
  let n := A.names.size
  match ← probeAccelerated (withBudget A n) with
  | .inl J => acceleratedBisect A (n.log2+1) 0 n J []
  | .inr _ => .error "vertex-count upper bound was not feasible"

theorem acceleratedOptimize_certified (A : RawInput) :
    ∃ W, acceleratedOptimize A=.ok W ∧ checkFastOptData A W.json=true := by
  let n := A.names.size
  have B : burns A n := by
    obtain ⟨T,L,C⟩ := (checkRaw_iff A.arcs _ _).mp (directIndices_valid A)
    exact ⟨_,T,_,L,C⟩
  obtain ⟨J,R⟩ := (probeAccelerated_positive (withBudget A n)).mpr B
  have P := probeAccelerated_sound (withBudget A n) R
  have D : n-0<2^(n.log2+1) := by
    rw [Nat.sub_zero]
    rcases Nat.eq_zero_or_pos n with N|N
    · simp [N]
    · exact (Nat.log2_lt (Nat.ne_of_gt N)).mp (Nat.lt_succ_self _)
  obtain ⟨W,S,V⟩ := acceleratedBisect_total A (n.log2+1) 0 n J [] (Nat.zero_le _) D P rfl
  dsimp [n] at R S
  exact ⟨W,by simp [acceleratedOptimize,R,S,Bind.bind,Except.bind],
    by simpa [checkFastOptData,readFastOpt_json] using V⟩

def acceleratedOptimizeText (raw : String) : Except String Json := do
  let A ← readRawText raw
  let W ← acceleratedOptimize A
  pure W.json

theorem acceleratedOptimizeText_total (raw : String) (A : RawInput)
    (H : readRawText raw=.ok A) :
    ∃ J,acceleratedOptimizeText raw=.ok J ∧ checkFastOptData A J=true := by
  obtain ⟨W,E,V⟩ := acceleratedOptimize_certified A
  exact ⟨W.json,by simp [acceleratedOptimizeText,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure],V⟩

/-- One final theorem from accepted raw graph text to an encoded,
    independently checkable optimal result and its graph semantics. -/
theorem acceleratedOptimizeText_end_to_end (raw : String) (A : RawInput)
    (H : readRawText raw=.ok A) :
    ∃ W : FastOpt, acceleratedOptimizeText raw=.ok W.json ∧
      checkFastOptData A W.json=true ∧
      burns A W.rounds ∧ ∀ d<W.rounds,¬burns A d := by
  obtain ⟨W,E,V⟩ := acceleratedOptimize_certified A
  have C : W.check A=true := by simpa [checkFastOptData,readFastOpt_json] using V
  refine ⟨W,?_,V,W.check_sound A C⟩
  simp [acceleratedOptimizeText,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms probeAccelerated_total
#print axioms acceleratedOptimize_certified
#print axioms acceleratedOptimizeText_total
#print axioms acceleratedOptimizeText_end_to_end
end BurningVerified.Named
