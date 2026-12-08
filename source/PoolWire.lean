import ProofPool
open Lean
set_option maxHeartbeats 4000000
namespace BurningVerified.Named
open Symbolic Refute ReplayJson

def FastOpt.pooledJson (W : FastOpt) : Json :=
  Json.mkObj ([("rounds",toJson W.rounds),("positive",W.positive),
    ("proofRefs",Json.arr ((proofRefs W.negative).map toJson).toArray)]++
    bundleFields (proofPool W.negative))

def readPooledOpt (J : Json) : Except String FastOpt := do
  let k ← natKey J "rounds"
  let P ← J.getObjVal? "positive"
  let d ← natKey J "depth"
  let pool ← readBundle d J
  let rs ← (← arrKey J "proofRefs").toList.mapM Json.getNat?
  let ps ← unpackPool pool.toArray rs
  pure ⟨k,P,ps⟩

theorem nat_arrays_roundtrip (is : List Nat) : (is.map toJson).mapM Json.getNat?=.ok is := by
  have gn (i : Nat) : (toJson i).getNat?=.ok i := rfl
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,List.mapM_cons,gn,ih]; rfl

theorem readPooledOpt_pooledJson (W : FastOpt) : readPooledOpt W.pooledJson=.ok W := by
  let pool := proofPool W.negative
  let d := (pool.map proofDepth).foldl max 0
  have P : (pool.map proofJson).mapM (readProof d)=.ok pool :=
    readProofs_depth _ _ (fun p P => foldMax_mem _ _ _ (List.mem_map.mpr ⟨p,P,rfl⟩))
  have R : readBundle d W.pooledJson=.ok pool := by
    change (do
      let arr ← (Except.ok ((pool.map proofJson).toArray) : Except String (Array Json))
      arr.toList.mapM (readProof d)) = _
    simpa only [Bind.bind,Except.bind,List.toList_toArray] using P
  change (do
    let k ← (Except.ok W.rounds : Except String ℕ)
    let p ← (Except.ok W.positive : Except String Json)
    let ps ← readBundle d W.pooledJson
    let rs ← ((proofRefs W.negative).map toJson).mapM Json.getNat?
    let certs ← unpackPool ps.toArray rs
    pure (⟨k,p,certs⟩ : FastOpt)) = _
  rw [R,nat_arrays_roundtrip]
  simp only [Bind.bind,Except.bind,pool,pool_roundtrip]
  rfl

def readEitherOpt (J : Json) : Except String FastOpt :=
  if (J.getObjVal? "proofRefs").isOk then readPooledOpt J else readFastOpt J

def FastOpt.shortJson (W : FastOpt) : Json :=
  let p := W.pooledJson
  let q := W.json
  if p.compress.utf8ByteSize ≤ q.compress.utf8ByteSize then p else q

theorem readEitherOpt_shortJson (W : FastOpt) : readEitherOpt W.shortJson=.ok W := by
  have H : (W.pooledJson.getObjVal? "proofRefs").isOk=true := rfl
  have N : (W.json.getObjVal? "proofRefs").isOk=false := rfl
  unfold FastOpt.shortJson
  dsimp only
  split
  · simpa [readEitherOpt,H] using readPooledOpt_pooledJson W
  · simpa [readEitherOpt,N] using readFastOpt_json W

theorem shortJson_size_le (W : FastOpt) :
    W.shortJson.compress.utf8ByteSize≤W.json.compress.utf8ByteSize := by
  unfold FastOpt.shortJson
  dsimp only
  split
  · assumption
  · exact le_rfl

def checkEitherData (A : RawInput) (J : Json) : Bool :=
  match readEitherOpt J with
  | .ok W => W.check A
  | .error _ => false

theorem checkEitherData_sound (A : RawInput) (J : Json) (H : checkEitherData A J=true) :
    ∃ W,readEitherOpt J=.ok W ∧ burns A W.rounds ∧ ∀ d<W.rounds,¬burns A d := by
  unfold checkEitherData at H
  split at H
  · rename_i W R
    exact ⟨W,R,W.check_sound _ H⟩
  · contradiction

def optimizeShort (raw : String) : Except String Json := do
  let A ← readRawText raw
  let W ← certifiedOptimize6 A
  pure W.shortJson

theorem optimizeShort_end_to_end (raw : String) (A : RawInput) (H : readRawText raw=.ok A) :
    ∃ W : FastOpt, optimizeShort raw=.ok W.shortJson ∧ checkEitherData A W.shortJson=true ∧
      burns A W.rounds ∧ (∀ d<W.rounds,¬burns A d) ∧
      W.shortJson.compress.utf8ByteSize≤W.json.compress.utf8ByteSize := by
  obtain ⟨W,E,V⟩ := certifiedOptimize6_certified A
  have C : W.check A=true := by simpa [checkFastOptData,readFastOpt_json] using V
  refine ⟨W,?_,by simp [checkEitherData,readEitherOpt_shortJson,C],(W.check_sound A C).1,
    (W.check_sound A C).2,shortJson_size_le W⟩
  simp [optimizeShort,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure]

def checkEitherText (raw result : String) : Bool :=
  match readRawText raw,Json.parse result with
  | .ok A,.ok J => checkEitherData A J
  | _,_ => false

theorem checkEitherText_sound (raw result : String) (H : checkEitherText raw result=true) :
    ∃ A J W, readRawText raw=.ok A ∧ Json.parse result=.ok J ∧ readEitherOpt J=.ok W ∧
      burns A W.rounds ∧ ∀ d<W.rounds,¬burns A d := by
  unfold checkEitherText at H
  split at H
  · rename_i A J P Q
    obtain ⟨W,K,F,G⟩ := checkEitherData_sound A J H
    exact ⟨A,J,W,P,Q,K,F,G⟩
  · contradiction

#print axioms readPooledOpt_pooledJson
#print axioms optimizeShort_end_to_end
#print axioms checkEitherText_sound
end BurningVerified.Named
