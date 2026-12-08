import FastMatrixSolve
open Lean
set_option maxHeartbeats 1500000

namespace BurningVerified.Named
open Symbolic Refute HistoryEngine ReplayJson

structure FastOpt where
  rounds : ℕ
  positive : Json
  negative : List Refute.Proof

def FastOpt.check (A : RawInput) (W : FastOpt) : Bool :=
  verifyFastOptimum (withBudget A W.rounds) W.positive W.negative

theorem FastOpt.check_sound (A : RawInput) (W : FastOpt) (V : W.check A=true) :
    burns A W.rounds ∧ ∀ d<W.rounds, ¬burns A d :=
  verifyFastOptimum_sound _ _ _ V

theorem fastRefute_reset (A : RawInput) (a k : ℕ) (ps : List Refute.Proof) :
    fastRefute (withBudget A a) k ps=fastRefute A k ps := by
  cases A
  rfl

theorem fastLower_reset (A : RawInput) (a k : ℕ) (ps : List Refute.Proof) :
    fastLower (withBudget A a) k ps=fastLower A k ps := by
  cases k with
  | zero => rfl
  | succ k => exact fastRefute_reset A a k ps

theorem verify_with_probe (A : RawInput) (J : Json) (ps : List Refute.Proof)
    (P : ProbeOK A (.inl J)) (L : fastLower A A.m ps=true) :
    verifyFastOptimum A J ps=true := by
  by_cases H : 0<A.names.size
  · obtain ⟨W,R⟩ := (show ∃ W,checkRawRun (A.compress H) J=.ok W from
        by simpa only [ProbeOK,dif_pos H] using P)
    simp [verifyFastOptimum,H,R,L]
  · have Z : A.names.size=0 := by omega
    have Jn : J=Json.null := by simpa only [ProbeOK,dif_neg H] using P
    cases K : A.m with
    | zero =>
      have E : ps.isEmpty=true := by simpa [fastLower,K] using L
      simp [verifyFastOptimum,H,K,Jn,emptyPlan,E]
    | succ k =>
      have F : fastRefute A k ps=true := by simpa [fastLower,K] using L
      have B : burns A k := ⟨0,Nat.zero_le _,[],Legal.empty,
        fun v => Fin.elim0 (Fin.cast Z v)⟩
      exact (fastRefute_sound A k ps F B).elim

def fastSeek (A : RawInput) : ℕ → ℕ → List Refute.Proof → Except String FastOpt
  | 0,_,_ => .error "search budget exhausted"
  | fuel+1,k,ps => do
    match ← probeFast (withBudget A k) with
    | .inl J => pure ⟨k,J,ps⟩
    | .inr next => fastSeek A fuel (k+1) next

theorem fastSeek_total (A : RawInput) (fuel k t : ℕ) (ps : List Refute.Proof)
    (D : k≤t) (E : t<k+fuel) (B : burns A t) (L : fastLower A k ps=true) :
    ∃ W, fastSeek A fuel k ps=.ok W ∧ W.check A=true := by
  induction fuel generalizing k ps with
  | zero => omega
  | succ n ih =>
    let J := withBudget A k
    obtain ⟨ans,R,V⟩ := probeFast_total J
    cases ans with
    | inl plan =>
      have C : fastLower J J.m ps=true := by
        change fastLower (withBudget A k) k ps=true
        rwa [fastLower_reset]
      exact ⟨⟨k,plan,ps⟩,by simp [fastSeek,J,R,Bind.bind,Except.bind,Pure.pure,Except.pure],
        verify_with_probe J plan ps V C⟩
    | inr next =>
      have N : fastRefute A k next=true := by
        change fastRefute (withBudget A k) k next=true at V
        rwa [fastRefute_reset] at V
      have S : k<t := by
        by_contra! K
        obtain ⟨u,U,ss,L,C⟩ := B
        exact fastRefute_sound A k next N ⟨u,U.trans K,ss,L,C⟩
      obtain ⟨W,R',T⟩ := ih (k+1) next (by omega) (by omega) N
      exact ⟨W,by simp [fastSeek,J,R,R',Bind.bind,Except.bind],T⟩

def fastOptimize (A : RawInput) : Except String FastOpt :=
  fastSeek A (A.names.size+1) 0 []

theorem fastOptimize_total (A : RawInput) :
    ∃ W,fastOptimize A=.ok W ∧ W.check A=true := by
  obtain ⟨T,L,C⟩ := (checkRaw_iff A.arcs _ _).mp (directIndices_valid A)
  exact fastSeek_total A _ _ A.names.size [] (Nat.zero_le _) (by omega)
    ⟨_,T,_,L,C⟩ rfl

def FastOpt.json (W : FastOpt) : Json :=
  Json.mkObj ([("rounds",toJson W.rounds),("positive",W.positive)]++bundleFields W.negative)

def readFastOpt (J : Json) : Except String FastOpt := do
  let k ← natKey J "rounds"
  let P ← J.getObjVal? "positive"
  let d ← natKey J "depth"
  let ps ← readBundle d J
  pure (⟨k,P,ps⟩ : FastOpt)

theorem readFastOpt_json (W : FastOpt) : readFastOpt W.json=.ok W := by
  let d := (W.negative.map proofDepth).foldl max 0
  have P : (W.negative.map proofJson).mapM (readProof d)=.ok W.negative :=
    readProofs_depth _ _ (fun p P => foldMax_mem _ _ _ (List.mem_map.mpr ⟨p,P,rfl⟩))
  have R : readBundle d W.json=.ok W.negative := by
    change (do
      let arr ← (Except.ok ((W.negative.map proofJson).toArray) : Except String (Array Json))
      arr.toList.mapM (readProof d)) = _
    simpa only [Bind.bind,Except.bind,List.toList_toArray] using P
  change (do
    let k ← (Except.ok W.rounds : Except String ℕ)
    let P ← (Except.ok W.positive : Except String Json)
    let ps ← readBundle d W.json
    pure (⟨k,P,ps⟩ : FastOpt)) = _
  rw [R]
  rfl

def checkFastOptData (A : RawInput) (J : Json) : Bool :=
  match readFastOpt J with
  | .ok opt => opt.check A
  | .error _ => false

theorem fastOptimize_json_certified (A : RawInput) :
    ∃ W, fastOptimize A=.ok W ∧ checkFastOptData A W.json=true := by
  obtain ⟨W,R,C⟩ := fastOptimize_total A
  exact ⟨W,R,by simpa [checkFastOptData,readFastOpt_json] using C⟩

def checkFastOptText (raw result : String) : Bool :=
  match readRawText raw,Json.parse result with
  | .ok A,.ok J => checkFastOptData A J
  | _,_ => false

theorem checkFastOptText_sound (raw result : String) (H : checkFastOptText raw result=true) :
    ∃ A J W, readRawText raw=.ok A ∧ Json.parse result=.ok J ∧ readFastOpt J=.ok W ∧
      burns A W.rounds ∧ ∀ d<W.rounds, ¬burns A d := by
  unfold checkFastOptText at H
  split at H
  · rename_i A J P Q
    unfold checkFastOptData at H
    split at H
    · rename_i W R
      exact ⟨A,J,W,P,Q,R,W.check_sound A H⟩
    · contradiction
  · contradiction

#print axioms fastOptimize_json_certified
#print axioms checkFastOptText_sound
end BurningVerified.Named
