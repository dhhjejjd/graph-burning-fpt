import GraphWidth
import FastMatrixBisect
set_option maxHeartbeats 1700000
namespace BurningVerified.Named

open Lean Symbolic Refute

/-- Lower-budget outcomes come from the new dimensional producer.
    On its certified domain a failure proves that the old model producer
    will return a positive plan. -/
def probeWidth (A : RawInput) : Except String (Json ⊕ List Proof) :=
  match synthesizeWidthLower A A.m with
  | some ps => .ok (.inr ps)
  | none => match probeFast A with
    | .ok (.inl J) => .ok (.inl J)
    | _ => .error "model recovery failed after a complete negative search"

theorem probeWidth_total (A : RawInput) :
    ∃ ans,probeWidth A=.ok ans ∧ ProbeOK A ans := by
  cases E : synthesizeWidthLower A A.m with
  | some ps =>
    exact ⟨.inr ps,by simp [probeWidth,E],
      synthesizeWidthLower_checked A A.m ps E⟩
  | none =>
    have G : burns A A.m := by
      by_contra H
      obtain ⟨ps,P⟩ := (synthesizeWidthLower_exact A A.m).mpr H
      simp [E] at P
    obtain ⟨J,R⟩ := (probeFast_decision A).mpr G
    exact ⟨.inl J,by simp [probeWidth,E,R],probeFast_sound A R⟩

theorem probeWidth_sound (A : RawInput) {ans : Json ⊕ List Proof}
    (H : probeWidth A=.ok ans) : ProbeOK A ans := by
  obtain ⟨b,B,P⟩ := probeWidth_total A
  cases B.symm.trans H
  exact P

theorem probeWidth_positive (A : RawInput) :
    (∃ J,probeWidth A=.ok (.inl J)) ↔ burns A A.m := by
  constructor
  · rintro ⟨J,H⟩
    by_contra N
    obtain ⟨ps,P⟩ := (synthesizeWidthLower_exact A A.m).mpr N
    simp [probeWidth,P] at H
  · intro H
    obtain ⟨ans,E,V⟩ := probeWidth_total A
    cases ans with
    | inl J => exact ⟨J,E⟩
    | inr ps => exact (fastRefute_sound A A.m ps V H).elim

/-- The upper endpoint owns a verified plan and the lower endpoint owns
    a refutation for its immediate predecessor. At equality combine them. -/
def widthBisect (A : RawInput) : ℕ → ℕ → ℕ → Json → List Symbolic.Refute.Proof →
    Except String FastOpt
  | 0,l,u,J,ps => if l=u then .ok ⟨l,J,ps⟩ else .error "bisection fuel exhausted"
  | fuel+1,l,u,J,ps =>
    if l=u then .ok ⟨l,J,ps⟩ else do
      let d := l+(u-l)/2
      match ← probeWidth (withBudget A d) with
      | .inl P => widthBisect A fuel l d P ps
      | .inr Q => widthBisect A fuel (d+1) u J Q

theorem widthBisect_total (A : RawInput) (f l u : ℕ) (J : Json)
    (ps : List Symbolic.Refute.Proof) (H : l≤u) (F : u-l<2^f)
    (P : ProbeOK (withBudget A u) (.inl J)) (Q : fastLower A l ps=true) :
    ∃ W, widthBisect A f l u J ps=.ok W ∧ W.check A=true := by
  induction f generalizing l u J ps with
  | zero =>
    have E : l=u := by simp at F; omega
    subst u
    have C : fastLower (withBudget A l) (withBudget A l).m ps=true :=
      (fastLower_reset A l l ps).trans Q
    exact ⟨⟨l,J,ps⟩,by simp [widthBisect],verify_with_probe _ J ps P C⟩
  | succ f ih =>
    by_cases E : l=u
    · subst u
      have C : fastLower (withBudget A l) (withBudget A l).m ps=true :=
        (fastLower_reset A l l ps).trans Q
      exact ⟨⟨l,J,ps⟩,by simp [widthBisect],verify_with_probe _ J ps P C⟩
    · let d := l+(u-l)/2
      have L : l≤d := by simp [d]
      have U : d<u := by dsimp [d]; omega
      have F₀ : d-l<2^f := by rw [pow_succ] at F; dsimp [d]; omega
      have F₁ : u-(d+1)<2^f := by rw [pow_succ] at F; dsimp [d]; omega
      obtain ⟨ans,K,C⟩ := probeWidth_total (withBudget A d)
      cases ans with
      | inl data =>
        obtain ⟨W,R,V⟩ := ih l d data ps L F₀ C Q
        dsimp [d] at K R
        exact ⟨W,by simp [widthBisect,E,K,R,Bind.bind,Except.bind],V⟩
      | inr neg =>
        have N : fastRefute A d neg=true := by
          change fastRefute (withBudget A d) d neg=true at C
          rwa [fastRefute_reset] at C
        obtain ⟨W,R,V⟩ := ih (d+1) u J neg (by omega) F₁ P N
        dsimp [d] at K R
        exact ⟨W,by simp [widthBisect,E,K,R,Bind.bind,Except.bind],V⟩

def widthOptimize (A : RawInput) : Except String FastOpt := do
  let n := A.names.size
  match ← probeWidth (withBudget A n) with
  | .inl J => widthBisect A (n.log2+1) 0 n J []
  | .inr _ => .error "vertex-count upper bound was not feasible"

theorem widthOptimize_certified (A : RawInput) :
    ∃ W, widthOptimize A=.ok W ∧ checkFastOptData A W.json=true := by
  let n := A.names.size
  have B : burns A n := by
    obtain ⟨T,L,C⟩ := (checkRaw_iff A.arcs _ _).mp (directIndices_valid A)
    exact ⟨_,T,_,L,C⟩
  obtain ⟨J,R⟩ := (probeWidth_positive (withBudget A n)).mpr B
  have P := probeWidth_sound (withBudget A n) R
  have D : n-0<2^(n.log2+1) := by
    rw [Nat.sub_zero]
    rcases Nat.eq_zero_or_pos n with N|N
    · simp [N]
    · exact (Nat.log2_lt (Nat.ne_of_gt N)).mp (Nat.lt_succ_self _)
  obtain ⟨W,S,V⟩ := widthBisect_total A (n.log2+1) 0 n J [] (Nat.zero_le _) D P rfl
  dsimp [n] at R S
  exact ⟨W,by simp [widthOptimize,R,S,Bind.bind,Except.bind],
    by simpa [checkFastOptData,readFastOpt_json] using V⟩

def widthOptimizeText (raw : String) : Except String Json := do
  let A ← readRawText raw
  let W ← widthOptimize A
  pure W.json

theorem widthOptimizeText_total (raw : String) (A : RawInput)
    (H : readRawText raw=.ok A) :
    ∃ J,widthOptimizeText raw=.ok J ∧ checkFastOptData A J=true := by
  obtain ⟨W,E,V⟩ := widthOptimize_certified A
  exact ⟨W.json,by simp [widthOptimizeText,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure],V⟩

/-- One final theorem from accepted raw graph text to an encoded,
    independently checkable optimal result and its graph semantics. -/
theorem widthOptimizeText_end_to_end (raw : String) (A : RawInput)
    (H : readRawText raw=.ok A) :
    ∃ W : FastOpt, widthOptimizeText raw=.ok W.json ∧
      checkFastOptData A W.json=true ∧
      burns A W.rounds ∧ ∀ d<W.rounds,¬burns A d := by
  obtain ⟨W,E,V⟩ := widthOptimize_certified A
  have C : W.check A=true := by simpa [checkFastOptData,readFastOpt_json] using V
  refine ⟨W,?_,V,W.check_sound A C⟩
  simp [widthOptimizeText,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms probeWidth_total
#print axioms widthOptimize_certified
#print axioms widthOptimizeText_total
#print axioms widthOptimizeText_end_to_end
end BurningVerified.Named
