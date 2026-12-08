import GraphCertified6
import FastMatrixBisect
set_option maxHeartbeats 1700000
namespace BurningVerified.Named

open Lean Symbolic Refute FastMatrix HistoryIO FastRecovery

/-- Lower-budget outcomes come from the new dimensional producer.
    On its certified domain a failure proves that the old model producer
    will return a positive plan. -/
def probeCertified6Cold (A : RawInput) : Except String (Json ⊕ List Proof) :=
  match synthesizeCertifiedLower6 A A.m with
  | some ps => .ok (.inr ps)
  | none => match probeFast A with
    | .ok (.inl J) => .ok (.inl J)
    | _ => .error "model recovery failed after a complete negative search"

theorem probeCertified6Cold_total (A : RawInput) :
    ∃ ans,probeCertified6Cold A=.ok ans ∧ ProbeOK A ans := by
  cases E : synthesizeCertifiedLower6 A A.m with
  | some ps =>
    exact ⟨.inr ps,by simp [probeCertified6Cold,E],
      synthesizeCertifiedLower6_checked A A.m ps E⟩
  | none =>
    have G : burns A A.m := by
      by_contra H
      obtain ⟨ps,P⟩ := (synthesizeCertifiedLower6_exact A A.m).mpr H
      simp [E] at P
    obtain ⟨J,R⟩ := (probeFast_decision A).mpr G
    exact ⟨.inl J,by simp [probeCertified6Cold,E,R],probeFast_sound A R⟩

/-- Seed checking is inexpensive and does not enumerate all negative branches.
    A failed seed still takes the complete dimensional route. -/
def tryRawSeed6 (A : RawInput) : Option Json :=
  if H : 0<A.names.size then
    let C := A.compress H
    (trySeed C.compact).map (fun v=>writeRawRun C v.2)
  else some Json.null

theorem tryRawSeed6_sound (A : RawInput) (J : Json) (H : tryRawSeed6 A=some J) :
    ProbeOK A (.inl J) := by
  unfold tryRawSeed6 at H
  split at H
  · rename_i P
    let C := A.compress P
    obtain ⟨⟨ss,W⟩,K,rfl⟩ := Option.map_eq_some_iff.mp H
    have V := prepareFast_wire C.compact (trySeed_ok C.compact ss W K)
    have X : (writeRawRun C W).getObjVal? "compression"=.ok (compressionJson C) := rfl
    have Y : (writeRawRun C W).getObjVal? "plan"=.ok (writeRunDoc W) := rfl
    simp only [ProbeOK,dif_pos P]
    exact ⟨W,by change checkRawRun C (writeRawRun C W)=.ok W; simp [checkRawRun,X,Y,V]⟩
  · rename_i N
    have E := Option.some.inj H
    simpa [ProbeOK,N] using E.symm

def probeCertified6 (A : RawInput) : Except String (Json ⊕ List Proof) :=
  match tryRawSeed6 A with
  | some J => .ok (.inl J)
  | none => probeCertified6Cold A

theorem probeCertified6_total (A : RawInput) :
    ∃ ans,probeCertified6 A=.ok ans ∧ ProbeOK A ans := by
  cases E : tryRawSeed6 A with
  | some J => exact ⟨.inl J,by simp [probeCertified6,E],tryRawSeed6_sound A J E⟩
  | none => simpa [probeCertified6,E] using probeCertified6Cold_total A

theorem probeCertified6_sound (A : RawInput) {ans : Json ⊕ List Proof}
    (H : probeCertified6 A=.ok ans) : ProbeOK A ans := by
  obtain ⟨b,B,P⟩ := probeCertified6_total A
  cases B.symm.trans H
  exact P

theorem probeCertified6_positive (A : RawInput) :
    (∃ J,probeCertified6 A=.ok (.inl J)) ↔ burns A A.m := by
  constructor
  · rintro ⟨J,H⟩
    have V := probeCertified6_sound A H
    by_cases E : 0<A.names.size
    · obtain ⟨Q,C⟩ := (show ∃ Q,checkRawRun (A.compress E) J=.ok Q from
        by simpa only [ProbeOK,dif_pos E] using V)
      exact checkRawRun_sound _ _ Q C
    · have Q : A.names.size=0 := by omega
      exact ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast Q v)⟩
  · intro H
    obtain ⟨ans,E,V⟩ := probeCertified6_total A
    cases ans with
    | inl J => exact ⟨J,E⟩
    | inr ps => exact (fastRefute_sound A A.m ps V H).elim

/-- The upper endpoint owns a verified plan and the lower endpoint owns
    a refutation for its immediate predecessor. At equality combine them. -/
def certifiedBisect6 (A : RawInput) : ℕ → ℕ → ℕ → Json → List Symbolic.Refute.Proof →
    Except String FastOpt
  | 0,l,u,J,ps => if l=u then .ok ⟨l,J,ps⟩ else .error "bisection fuel exhausted"
  | fuel+1,l,u,J,ps =>
    if l=u then .ok ⟨l,J,ps⟩ else do
      let d := l+(u-l)/2
      match ← probeCertified6 (withBudget A d) with
      | .inl P => certifiedBisect6 A fuel l d P ps
      | .inr Q => certifiedBisect6 A fuel (d+1) u J Q

theorem certifiedBisect6_total (A : RawInput) (f l u : ℕ) (J : Json)
    (ps : List Symbolic.Refute.Proof) (H : l≤u) (F : u-l<2^f)
    (P : ProbeOK (withBudget A u) (.inl J)) (Q : fastLower A l ps=true) :
    ∃ W, certifiedBisect6 A f l u J ps=.ok W ∧ W.check A=true := by
  induction f generalizing l u J ps with
  | zero =>
    have E : l=u := by simp at F; omega
    subst u
    have C : fastLower (withBudget A l) (withBudget A l).m ps=true :=
      (fastLower_reset A l l ps).trans Q
    exact ⟨⟨l,J,ps⟩,by simp [certifiedBisect6],verify_with_probe _ J ps P C⟩
  | succ f ih =>
    by_cases E : l=u
    · subst u
      have C : fastLower (withBudget A l) (withBudget A l).m ps=true :=
        (fastLower_reset A l l ps).trans Q
      exact ⟨⟨l,J,ps⟩,by simp [certifiedBisect6],verify_with_probe _ J ps P C⟩
    · let d := l+(u-l)/2
      have L : l≤d := by simp [d]
      have U : d<u := by dsimp [d]; omega
      have F₀ : d-l<2^f := by rw [pow_succ] at F; dsimp [d]; omega
      have F₁ : u-(d+1)<2^f := by rw [pow_succ] at F; dsimp [d]; omega
      obtain ⟨ans,K,C⟩ := probeCertified6_total (withBudget A d)
      cases ans with
      | inl data =>
        obtain ⟨W,R,V⟩ := ih l d data ps L F₀ C Q
        dsimp [d] at K R
        exact ⟨W,by simp [certifiedBisect6,E,K,R,Bind.bind,Except.bind],V⟩
      | inr neg =>
        have N : fastRefute A d neg=true := by
          change fastRefute (withBudget A d) d neg=true at C
          rwa [fastRefute_reset] at C
        obtain ⟨W,R,V⟩ := ih (d+1) u J neg (by omega) F₁ P N
        dsimp [d] at K R
        exact ⟨W,by simp [certifiedBisect6,E,K,R,Bind.bind,Except.bind],V⟩

def certifiedOptimize6 (A : RawInput) : Except String FastOpt := do
  let n := A.names.size
  match ← probeCertified6 (withBudget A n) with
  | .inl J => certifiedBisect6 A (n.log2+1) 0 n J []
  | .inr _ => .error "vertex-count upper bound was not feasible"

theorem certifiedOptimize6_certified (A : RawInput) :
    ∃ W, certifiedOptimize6 A=.ok W ∧ checkFastOptData A W.json=true := by
  let n := A.names.size
  have B : burns A n := by
    obtain ⟨T,L,C⟩ := (checkRaw_iff A.arcs _ _).mp (directIndices_valid A)
    exact ⟨_,T,_,L,C⟩
  obtain ⟨J,R⟩ := (probeCertified6_positive (withBudget A n)).mpr B
  have P := probeCertified6_sound (withBudget A n) R
  have D : n-0<2^(n.log2+1) := by
    rw [Nat.sub_zero]
    rcases Nat.eq_zero_or_pos n with N|N
    · simp [N]
    · exact (Nat.log2_lt (Nat.ne_of_gt N)).mp (Nat.lt_succ_self _)
  obtain ⟨W,S,V⟩ := certifiedBisect6_total A (n.log2+1) 0 n J [] (Nat.zero_le _) D P rfl
  dsimp [n] at R S
  exact ⟨W,by simp [certifiedOptimize6,R,S,Bind.bind,Except.bind],
    by simpa [checkFastOptData,readFastOpt_json] using V⟩

def certifiedOptimizeText6 (raw : String) : Except String Json := do
  let A ← readRawText raw
  let W ← certifiedOptimize6 A
  pure W.json

theorem certifiedOptimizeText6_total (raw : String) (A : RawInput)
    (H : readRawText raw=.ok A) :
    ∃ J,certifiedOptimizeText6 raw=.ok J ∧ checkFastOptData A J=true := by
  obtain ⟨W,E,V⟩ := certifiedOptimize6_certified A
  exact ⟨W.json,by simp [certifiedOptimizeText6,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure],V⟩

/-- One final theorem from accepted raw graph text to an encoded,
    independently checkable optimal result and its graph semantics. -/
theorem certifiedOptimizeText6_end_to_end (raw : String) (A : RawInput)
    (H : readRawText raw=.ok A) :
    ∃ W : FastOpt, certifiedOptimizeText6 raw=.ok W.json ∧
      checkFastOptData A W.json=true ∧
      burns A W.rounds ∧ ∀ d<W.rounds,¬burns A d := by
  obtain ⟨W,E,V⟩ := certifiedOptimize6_certified A
  have C : W.check A=true := by simpa [checkFastOptData,readFastOpt_json] using V
  refine ⟨W,?_,V,W.check_sound A C⟩
  simp [certifiedOptimizeText6,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms probeCertified6_total
#print axioms certifiedOptimize6_certified
#print axioms certifiedOptimizeText6_total
#print axioms certifiedOptimizeText6_end_to_end
end BurningVerified.Named
