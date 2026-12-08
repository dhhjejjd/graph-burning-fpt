import NamedVolume
import CompactOptimalBisect

namespace BurningVerified.Named
open Lean ReplayJson HistoryIO Symbolic.Refute

inductive LowerWitness where
  | volume (target : VolumeTarget)
  | weighted (entries : List (String×ℕ))
  | boxed (proofs : List Proof)

def LowerWitness.check (A : RawInput) (k : ℕ) : LowerWitness → Bool
  | .volume U =>
    match A.volumeTarget U with
    | .ok T => A.volumeBlocks k T
    | .error _ => false
  | .weighted entries =>
    match A.weightVector entries with
    | .ok w => A.weightedBlocks k w
    | .error _ => false
  | .boxed ps => checkNoBurnBox A k ps

theorem LowerWitness.sound (A : RawInput) (k : ℕ) (w : LowerWitness)
    (C : w.check A k=true) : ¬burns A k := by
  cases w with
  | boxed P => exact checkNoBurnBox_sound A k P C
  | volume U =>
    rw [LowerWitness.check] at C
    cases E : A.volumeTarget U with
    | error msg => simp [E] at C
    | ok T => exact A.volumeBlocks_sound _ _ (by simpa [E] using C)
  | weighted entries =>
    rw [LowerWitness.check] at C
    cases E : A.weightVector entries with
    | error msg => simp [E] at C
    | ok w => exact A.weightedBlocks_sound _ _ (by simpa [E] using C)

structure HybridData where
  rounds : ℕ
  positive : Option Json
  lower : LowerWitness

def HybridData.ofBoxed (D : CompactOptimalData) : HybridData :=
  ⟨D.rounds,D.positive,.boxed D.lower⟩

/-- Both compact variants avoid the boxed lower-budget system. -/
def checkCompactLower (A : RawInput) (D : HybridData) :
    Except String (CompactOptimalChecked A D.rounds) :=
  if H : 0<A.names.size then do
    if K : 0<D.rounds ∧ D.rounds≤A.names.size then
      let B := withBudget A D.rounds
      let C := B.compress H
      let J ← fromOpt "missing compressed positive certificate" D.positive
      let Q ← verifyRunDoc C.compact J
      if L : D.lower.check A (D.rounds-1)=true then
        pure ⟨fun _ => C.runNames Q,C.runNames_valid Q,by
          intro j J W
          obtain ⟨t,T,hs,X,Y⟩ := W
          exact LowerWitness.sound A (D.rounds-1) D.lower L ⟨t,by omega,hs,X,Y⟩⟩
      else throw "target-volume obstruction failed"
    else throw "invalid claimed optimum for a nonempty graph"
  else .error "volume lower proof is not applicable at optimum zero"

def checkHybridOptimal (A : RawInput) (D : HybridData) :
    Except String (CompactOptimalChecked A D.rounds) :=
  match D.lower with
  | .boxed ps => checkCompactOptimal A ⟨D.rounds,D.positive,ps⟩
  | _ => checkCompactLower A D

theorem checkHybridOptimal_exact (A : RawInput) (k : ℕ) :
    (∃ D W, D.rounds=k ∧ checkHybridOptimal A D=.ok W) ↔ k=A.burningNumber := by
  constructor
  · rintro ⟨D,W,rfl,_⟩
    exact W.number
  · intro H
    obtain ⟨D,W,V,E⟩ := (compactOptimal_exists_iff A k).mpr H
    exact ⟨HybridData.ofBoxed D,W,V,E⟩

/-- Candidate proof for the volume-only path. It never requires a boxed
    proof to be available or checks any such proof. -/
def candidateVolume (A : RawInput) (H : 0<A.names.size) (k : ℕ)
    (M : ModelCert) (U : VolumeTarget) : Except String HybridData :=
  (prepareRunModel ((withBudget A k).compress H).compact M).map
    (fun Q => ⟨k,some (writeRunDoc Q),.volume U⟩)

theorem candidateVolume_checked (A : RawInput) (H : 0<A.names.size) (k : ℕ)
    (K : 0<k ∧ k≤A.names.size) (M : ModelCert) (U : VolumeTarget)
    (L : (LowerWitness.volume U).check A (k-1)=true) (Pos : AcceptedAt A H k M) :
    ∃ D W, candidateVolume A H k M U=.ok D ∧ checkHybridOptimal A D=.ok W := by
  let C := (withBudget A k).compress H
  obtain ⟨Q,E⟩ := (prepareRunModel_exact C.compact M).mpr ((decoded_model_iff C.compact M).mpr Pos)
  let D : HybridData := ⟨k,some (writeRunDoc Q),.volume U⟩
  have Cert : ∃ W, checkHybridOptimal A D=.ok W := by
    unfold checkHybridOptimal
    simp only [D,checkCompactLower,dif_pos H,dif_pos K]
    have R : verifyRunDoc ((withBudget A k).compress H).compact (writeRunDoc Q)=.ok Q :=
      prepared_wire_replays C.compact M Q E
    simp only [fromOpt,Bind.bind,Except.bind,dif_pos L,Pure.pure,Except.pure]
    rw [R]
    exact ⟨_,rfl⟩
  obtain ⟨W,V⟩ := Cert
  refine ⟨D,W,?_,V⟩
  unfold candidateVolume
  change (prepareRunModel C.compact M).map _=.ok D
  rw [E]
  rfl

/-- Reuse the positive half of an existing pair. The caller need not have
    produced any boxed lower proof; that field is not consulted. -/
def replaceLower (A : RawInput) (D : CompactOptimalData) (T : VolumeTarget) :
    Except String HybridData := do
  let R : HybridData := ⟨D.rounds,D.positive,.volume T⟩
  let _ ← checkHybridOptimal A R
  pure R

theorem replaceLower_checked (A : RawInput) (D : CompactOptimalData) (T : VolumeTarget)
    (R : HybridData) (H : replaceLower A D T=.ok R) :
    ∃ W, checkHybridOptimal A R=.ok W := by
  unfold replaceLower at H
  let X : HybridData := ⟨D.rounds,D.positive,.volume T⟩
  change (checkHybridOptimal A X).bind _=.ok R at H
  cases E : checkHybridOptimal A X with
  | error msg => rw [E] at H; contradiction
  | ok W =>
    rw [E] at H
    obtain rfl := Except.ok.inj H
    exact ⟨W,E⟩

#print axioms LowerWitness.sound
#print axioms checkHybridOptimal_exact
#print axioms candidateVolume_checked
#print axioms replaceLower_checked
end BurningVerified.Named
