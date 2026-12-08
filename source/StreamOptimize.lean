import NativeStream
set_option maxHeartbeats 3300000

namespace BurningVerified.Symbolic.FastMatrix
open HistoryIO FastRecovery

def solveProjectedWithSeed (P : GraphInput) : Except String (RunModelPlan P ⊕ List Refute.Proof) :=
  match trySeed P with
  | some (_,W) => .ok (.inl W)
  | none => solveProjectedNative P

theorem solveProjectedWithSeed_total (P : GraphInput) :
    ∃ ans,solveProjectedWithSeed P=.ok ans ∧
      match ans with
      | .inl W => ∃ ss,prepareFast P ss=.ok W
      | .inr ps => refute P.net P.m ps=true := by
  cases E : trySeed P with
  | none =>
    obtain ⟨ans,R,OK⟩ := solveProjectedNative_total P
    exact ⟨ans, by simpa only [solveProjectedWithSeed,E] using R, OK⟩
  | some V =>
    obtain ⟨ss,W⟩ := V
    exact ⟨.inl W,by simp [solveProjectedWithSeed,E],ss,trySeed_ok P ss W E⟩
end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.Named
open Lean Symbolic FastMatrix HistoryIO FastRecovery

def probeStream (A : RawInput) : Except String (Json ⊕ List Refute.Proof) :=
  if H : 0<A.names.size then do
    let C := A.compress H
    match ← solveProjectedWithSeed C.compact with
    | .inl W => pure (.inl (writeRawRun C W))
    | .inr ps => pure (.inr ps)
  else .ok (.inl Json.null)

theorem probeStream_total (A : RawInput) : ∃ ans,probeStream A=.ok ans ∧ ProbeOK A ans := by
  by_cases H : 0<A.names.size
  · let C := A.compress H
    obtain ⟨ans,E,V⟩ := solveProjectedWithSeed_total C.compact
    cases ans with
    | inl W =>
      obtain ⟨ss,K⟩ := V
      have P := prepareFast_wire C.compact K
      have X : (writeRawRun C W).getObjVal? "compression"=.ok (compressionJson C) := rfl
      have Y : (writeRawRun C W).getObjVal? "plan"=.ok (writeRunDoc W) := rfl
      refine ⟨.inl (writeRawRun C W),?_,?_⟩
      · simp [probeStream,H,C,E,Bind.bind,Except.bind,Pure.pure,Except.pure]
      · simp only [ProbeOK,dif_pos H]
        exact ⟨W,by change checkRawRun C (writeRawRun C W)=.ok W; simp [checkRawRun,X,Y,P]⟩
    | inr ps =>
      exact ⟨.inr ps,by simp [probeStream,H,C,E,Bind.bind,Except.bind,Pure.pure,Except.pure],
        by simp only [ProbeOK,fastRefute,dif_pos H]; exact V⟩
  · exact ⟨.inl Json.null,by simp [probeStream,H],by simp [ProbeOK,H]⟩

theorem probeStream_sound (A : RawInput) {ans : Json ⊕ List Refute.Proof}
    (R : probeStream A=.ok ans) : ProbeOK A ans := by
  obtain ⟨b,B,P⟩ := probeStream_total A
  cases B.symm.trans R
  exact P

theorem probeStream_decision (A : RawInput) :
    (∃ J, probeStream A=.ok (.inl J)) ↔ burns A A.m := by
  have W (J : Json) (V : ProbeOK A (.inl J)) : burns A A.m := by
    by_cases H : 0<A.names.size
    · obtain ⟨Q,C⟩ := (show ∃ Q,checkRawRun (A.compress H) J=.ok Q from
        by simpa only [ProbeOK,dif_pos H] using V)
      exact checkRawRun_sound _ _ Q C
    · have E : A.names.size=0 := by omega
      exact ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast E v)⟩
  constructor
  · rintro ⟨J,R⟩
    exact W J (probeStream_sound A R)
  · intro B
    obtain ⟨R,E,V⟩ := probeStream_total A
    cases R with
    | inl J => exact ⟨J,E⟩
    | inr ps => exact (fastRefute_sound A A.m ps V B).elim

/-- The upper endpoint owns a verified plan and the lower endpoint owns
    a refutation for its immediate predecessor. At equality combine them. -/
def streamBisect (A : RawInput) : ℕ → ℕ → ℕ → Json → List Symbolic.Refute.Proof →
    Except String FastOpt
  | 0,l,u,J,ps => if l=u then .ok ⟨l,J,ps⟩ else .error "bisection fuel exhausted"
  | fuel+1,l,u,J,ps =>
    if l=u then .ok ⟨l,J,ps⟩ else do
      let d := l+(u-l)/2
      match ← probeStream (withBudget A d) with
      | .inl P => streamBisect A fuel l d P ps
      | .inr Q => streamBisect A fuel (d+1) u J Q

theorem streamBisect_total (A : RawInput) (f l u : ℕ) (J : Json)
    (ps : List Symbolic.Refute.Proof) (H : l≤u) (F : u-l<2^f)
    (P : ProbeOK (withBudget A u) (.inl J)) (Q : fastLower A l ps=true) :
    ∃ W, streamBisect A f l u J ps=.ok W ∧ W.check A=true := by
  induction f generalizing l u J ps with
  | zero =>
    have E : l=u := by simp at F; omega
    subst u
    have C : fastLower (withBudget A l) (withBudget A l).m ps=true :=
      (fastLower_reset A l l ps).trans Q
    exact ⟨⟨l,J,ps⟩,by simp [streamBisect],verify_with_probe _ J ps P C⟩
  | succ f ih =>
    by_cases E : l=u
    · subst u
      have C : fastLower (withBudget A l) (withBudget A l).m ps=true :=
        (fastLower_reset A l l ps).trans Q
      exact ⟨⟨l,J,ps⟩,by simp [streamBisect],verify_with_probe _ J ps P C⟩
    · let d := l+(u-l)/2
      have L : l≤d := by simp [d]
      have U : d<u := by dsimp [d]; omega
      have F₀ : d-l<2^f := by rw [pow_succ] at F; dsimp [d]; omega
      have F₁ : u-(d+1)<2^f := by rw [pow_succ] at F; dsimp [d]; omega
      obtain ⟨ans,K,C⟩ := probeStream_total (withBudget A d)
      cases ans with
      | inl data =>
        obtain ⟨W,R,V⟩ := ih l d data ps L F₀ C Q
        dsimp [d] at K R
        exact ⟨W,by simp [streamBisect,E,K,R,Bind.bind,Except.bind],V⟩
      | inr neg =>
        have N : fastRefute A d neg=true := by
          change fastRefute (withBudget A d) d neg=true at C
          rwa [fastRefute_reset] at C
        obtain ⟨W,R,V⟩ := ih (d+1) u J neg (by omega) F₁ P N
        dsimp [d] at K R
        exact ⟨W,by simp [streamBisect,E,K,R,Bind.bind,Except.bind],V⟩

def streamOptimize (A : RawInput) : Except String FastOpt := do
  let n := A.names.size
  match ← probeStream (withBudget A n) with
  | .inl J => streamBisect A (n.log2+1) 0 n J []
  | .inr _ => .error "vertex-count upper bound was not feasible"

theorem streamOptimize_certified (A : RawInput) :
    ∃ W, streamOptimize A=.ok W ∧ checkFastOptData A W.json=true := by
  let n := A.names.size
  have B : burns A n := by
    obtain ⟨T,L,C⟩ := (checkRaw_iff A.arcs _ _).mp (directIndices_valid A)
    exact ⟨_,T,_,L,C⟩
  obtain ⟨J,R⟩ := (probeStream_decision (withBudget A n)).mpr B
  have P := probeStream_sound (withBudget A n) R
  have D : n-0<2^(n.log2+1) := by
    rw [Nat.sub_zero]
    rcases Nat.eq_zero_or_pos n with N|N
    · simp [N]
    · exact (Nat.log2_lt (Nat.ne_of_gt N)).mp (Nat.lt_succ_self _)
  obtain ⟨W,S,V⟩ := streamBisect_total A (n.log2+1) 0 n J [] (Nat.zero_le _) D P rfl
  dsimp [n] at R S
  exact ⟨W,by simp [streamOptimize,R,S,Bind.bind,Except.bind],
    by simpa [checkFastOptData,readFastOpt_json] using V⟩

def streamOptimizeText (raw : String) : Except String Json := do
  let A ← readRawText raw
  let W ← streamOptimize A
  pure W.json

theorem streamOptimizeText_total (raw : String) (A : RawInput)
    (H : readRawText raw=.ok A) :
    ∃ J,streamOptimizeText raw=.ok J ∧ checkFastOptData A J=true := by
  obtain ⟨W,E,V⟩ := streamOptimize_certified A
  exact ⟨W.json,by simp [streamOptimizeText,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure],V⟩

/-- One final theorem from accepted raw graph text to an encoded,
    independently checkable optimal result and its graph semantics. -/
theorem streamOptimizeText_end_to_end (raw : String) (A : RawInput)
    (H : readRawText raw=.ok A) :
    ∃ W : FastOpt, streamOptimizeText raw=.ok W.json ∧
      checkFastOptData A W.json=true ∧
      burns A W.rounds ∧ ∀ d<W.rounds,¬burns A d := by
  obtain ⟨W,E,V⟩ := streamOptimize_certified A
  have C : W.check A=true := by simpa [checkFastOptData,readFastOpt_json] using V
  refine ⟨W,?_,V,W.check_sound A C⟩
  simp [streamOptimizeText,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms streamOptimizeText_end_to_end
end BurningVerified.Named
