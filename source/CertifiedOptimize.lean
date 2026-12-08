import GraphCertified
import FastMatrixBisect
set_option maxHeartbeats 1700000
namespace BurningVerified.Named

open Lean Symbolic Refute

/-- Lower-budget outcomes come from the new dimensional producer.
    On its certified domain a failure proves that the old model producer
    will return a positive plan. -/
def probeCertified (A : RawInput) : Except String (Json ⊕ List Proof) :=
  match synthesizeCertifiedLower A A.m with
  | some ps => .ok (.inr ps)
  | none => match probeFast A with
    | .ok (.inl J) => .ok (.inl J)
    | _ => .error "model recovery failed after a complete negative search"

theorem probeCertified_total (A : RawInput) :
    ∃ ans,probeCertified A=.ok ans ∧ ProbeOK A ans := by
  cases E : synthesizeCertifiedLower A A.m with
  | some ps =>
    exact ⟨.inr ps,by simp [probeCertified,E],
      synthesizeCertifiedLower_checked A A.m ps E⟩
  | none =>
    have G : burns A A.m := by
      by_contra H
      obtain ⟨ps,P⟩ := (synthesizeCertifiedLower_exact A A.m).mpr H
      simp [E] at P
    obtain ⟨J,R⟩ := (probeFast_decision A).mpr G
    exact ⟨.inl J,by simp [probeCertified,E,R],probeFast_sound A R⟩

theorem probeCertified_sound (A : RawInput) {ans : Json ⊕ List Proof}
    (H : probeCertified A=.ok ans) : ProbeOK A ans := by
  obtain ⟨b,B,P⟩ := probeCertified_total A
  cases B.symm.trans H
  exact P

theorem probeCertified_positive (A : RawInput) :
    (∃ J,probeCertified A=.ok (.inl J)) ↔ burns A A.m := by
  constructor
  · rintro ⟨J,H⟩
    by_contra N
    obtain ⟨ps,P⟩ := (synthesizeCertifiedLower_exact A A.m).mpr N
    simp [probeCertified,P] at H
  · intro H
    obtain ⟨ans,E,V⟩ := probeCertified_total A
    cases ans with
    | inl J => exact ⟨J,E⟩
    | inr ps => exact (fastRefute_sound A A.m ps V H).elim

/-- The upper endpoint owns a verified plan and the lower endpoint owns
    a refutation for its immediate predecessor. At equality combine them. -/
def certifiedBisect (A : RawInput) : ℕ → ℕ → ℕ → Json → List Symbolic.Refute.Proof →
    Except String FastOpt
  | 0,l,u,J,ps => if l=u then .ok ⟨l,J,ps⟩ else .error "bisection fuel exhausted"
  | fuel+1,l,u,J,ps =>
    if l=u then .ok ⟨l,J,ps⟩ else do
      let d := l+(u-l)/2
      match ← probeCertified (withBudget A d) with
      | .inl P => certifiedBisect A fuel l d P ps
      | .inr Q => certifiedBisect A fuel (d+1) u J Q

theorem certifiedBisect_total (A : RawInput) (f l u : ℕ) (J : Json)
    (ps : List Symbolic.Refute.Proof) (H : l≤u) (F : u-l<2^f)
    (P : ProbeOK (withBudget A u) (.inl J)) (Q : fastLower A l ps=true) :
    ∃ W, certifiedBisect A f l u J ps=.ok W ∧ W.check A=true := by
  induction f generalizing l u J ps with
  | zero =>
    have E : l=u := by simp at F; omega
    subst u
    have C : fastLower (withBudget A l) (withBudget A l).m ps=true :=
      (fastLower_reset A l l ps).trans Q
    exact ⟨⟨l,J,ps⟩,by simp [certifiedBisect],verify_with_probe _ J ps P C⟩
  | succ f ih =>
    by_cases E : l=u
    · subst u
      have C : fastLower (withBudget A l) (withBudget A l).m ps=true :=
        (fastLower_reset A l l ps).trans Q
      exact ⟨⟨l,J,ps⟩,by simp [certifiedBisect],verify_with_probe _ J ps P C⟩
    · let d := l+(u-l)/2
      have L : l≤d := by simp [d]
      have U : d<u := by dsimp [d]; omega
      have F₀ : d-l<2^f := by rw [pow_succ] at F; dsimp [d]; omega
      have F₁ : u-(d+1)<2^f := by rw [pow_succ] at F; dsimp [d]; omega
      obtain ⟨ans,K,C⟩ := probeCertified_total (withBudget A d)
      cases ans with
      | inl data =>
        obtain ⟨W,R,V⟩ := ih l d data ps L F₀ C Q
        dsimp [d] at K R
        exact ⟨W,by simp [certifiedBisect,E,K,R,Bind.bind,Except.bind],V⟩
      | inr neg =>
        have N : fastRefute A d neg=true := by
          change fastRefute (withBudget A d) d neg=true at C
          rwa [fastRefute_reset] at C
        obtain ⟨W,R,V⟩ := ih (d+1) u J neg (by omega) F₁ P N
        dsimp [d] at K R
        exact ⟨W,by simp [certifiedBisect,E,K,R,Bind.bind,Except.bind],V⟩

def certifiedOptimize (A : RawInput) : Except String FastOpt := do
  let n := A.names.size
  match ← probeCertified (withBudget A n) with
  | .inl J => certifiedBisect A (n.log2+1) 0 n J []
  | .inr _ => .error "vertex-count upper bound was not feasible"

theorem certifiedOptimize_certified (A : RawInput) :
    ∃ W, certifiedOptimize A=.ok W ∧ checkFastOptData A W.json=true := by
  let n := A.names.size
  have B : burns A n := by
    obtain ⟨T,L,C⟩ := (checkRaw_iff A.arcs _ _).mp (directIndices_valid A)
    exact ⟨_,T,_,L,C⟩
  obtain ⟨J,R⟩ := (probeCertified_positive (withBudget A n)).mpr B
  have P := probeCertified_sound (withBudget A n) R
  have D : n-0<2^(n.log2+1) := by
    rw [Nat.sub_zero]
    rcases Nat.eq_zero_or_pos n with N|N
    · simp [N]
    · exact (Nat.log2_lt (Nat.ne_of_gt N)).mp (Nat.lt_succ_self _)
  obtain ⟨W,S,V⟩ := certifiedBisect_total A (n.log2+1) 0 n J [] (Nat.zero_le _) D P rfl
  dsimp [n] at R S
  exact ⟨W,by simp [certifiedOptimize,R,S,Bind.bind,Except.bind],
    by simpa [checkFastOptData,readFastOpt_json] using V⟩

def certifiedOptimizeText (raw : String) : Except String Json := do
  let A ← readRawText raw
  let W ← certifiedOptimize A
  pure W.json

theorem certifiedOptimizeText_total (raw : String) (A : RawInput)
    (H : readRawText raw=.ok A) :
    ∃ J,certifiedOptimizeText raw=.ok J ∧ checkFastOptData A J=true := by
  obtain ⟨W,E,V⟩ := certifiedOptimize_certified A
  exact ⟨W.json,by simp [certifiedOptimizeText,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure],V⟩

/-- One final theorem from accepted raw graph text to an encoded,
    independently checkable optimal result and its graph semantics. -/
theorem certifiedOptimizeText_end_to_end (raw : String) (A : RawInput)
    (H : readRawText raw=.ok A) :
    ∃ W : FastOpt, certifiedOptimizeText raw=.ok W.json ∧
      checkFastOptData A W.json=true ∧
      burns A W.rounds ∧ ∀ d<W.rounds,¬burns A d := by
  obtain ⟨W,E,V⟩ := certifiedOptimize_certified A
  have C : W.check A=true := by simpa [checkFastOptData,readFastOpt_json] using V
  refine ⟨W,?_,V,W.check_sound A C⟩
  simp [certifiedOptimizeText,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms probeCertified_total
#print axioms certifiedOptimize_certified
#print axioms certifiedOptimizeText_total
#print axioms certifiedOptimizeText_end_to_end
end BurningVerified.Named
