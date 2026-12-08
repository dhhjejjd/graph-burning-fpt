import BandWire
import GraphSlice
set_option maxHeartbeats 1800000

namespace BurningVerified.Symbolic.Refute.Transport
open Lean

inductive BandRecipe
  | explicit (r : Recipe)
  | automatic (r : BandRequest)

def replayBandRecipe (A : Numbered) : BandRecipe→Option Proof
  | .explicit r => resolve A r.leaf r.slices
  | .automatic r => certifyBand A r

theorem replayBandRecipe_sound (A : Numbered) (r : BandRecipe) (p : Proof)
    (H : replayBandRecipe A r=some p) : checkNumbered A p=true := by
  cases r with
  | explicit r => exact resolve_sound A r.leaf p r.slices H
  | automatic r => exact certifyBand_sound A r p H

def replayBandBatch : List Numbered→List BandRecipe→Option (List Proof)
  | [],[] => some []
  | A::as,r::rs => do
    let p ← replayBandRecipe A r
    let ps ← replayBandBatch as rs
    pure (p::ps)
  | _,_ => none

theorem replayBandBatch_sound (As : List Numbered) (rs : List BandRecipe) (ps : List Proof)
    (H : replayBandBatch As rs=some ps) : scan id As ps=true := by
  induction As generalizing rs ps with
  | nil =>
    cases rs with
    | nil => cases H; rfl
    | cons r rs => contradiction
  | cons A As ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      cases E : replayBandRecipe A r with
      | none => simp [replayBandBatch,E] at H
      | some p =>
        cases T : replayBandBatch As rs with
        | none => simp [replayBandBatch,E,T] at H
        | some qs =>
          have L : p::qs=ps := by simpa [replayBandBatch,E,T] using H
          subst ps
          simp [scan,replayBandRecipe_sound A r p E,ih _ _ T]

def readBandRecipe (depth : ℕ) (J : Json) : Except String BandRecipe :=
  match J.getObjVal? "automatic" with
  | .ok x => (readBandRequest x).map .automatic
  | .error _ => (readRecipe depth J).map .explicit

end BurningVerified.Symbolic.Refute.Transport

namespace BurningVerified.Named
open Lean Symbolic Symbolic.Refute Symbolic.Refute.Transport

def compileGraphBand (A : RawInput) (k : ℕ) (rs : List BandRecipe) : Option (List Proof) :=
  if H : 0<A.names.size then replayBandBatch (FastMatrix.matrices (A.compactAuto H).net k) rs
  else none

theorem compileGraphBand_sound (A : RawInput) (k : ℕ) (rs : List BandRecipe) (ps : List Proof)
    (H : compileGraphBand A k rs=some ps) : fastRefute A k ps=true := by
  unfold compileGraphBand at H
  split at H
  · rename_i E
    have U := replayBandBatch_sound _ _ _ H
    rw [FastMatrix.matrices,scan_map_eq] at U
    simpa only [fastRefute,dif_pos E,FastMatrix.refute] using U
  · contradiction

def verifyGraphBand (A : RawInput) (P : Json) (rs : List BandRecipe) : Bool :=
  match A.m with
  | 0 => rs.isEmpty && verifyFastOptimum A P []
  | k+1 => match compileGraphBand A k rs with
    | none => false
    | some ps => verifyFastOptimum A P ps

theorem verifyGraphBand_sound (A : RawInput) (P : Json) (rs : List BandRecipe)
    (H : verifyGraphBand A P rs=true) : burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  cases K : A.m with
  | zero =>
    simp only [verifyGraphBand,K,Bool.and_eq_true] at H
    simpa only [K] using verifyFastOptimum_sound A P [] H.2
  | succ k =>
    cases E : compileGraphBand A k rs with
    | none => simp [verifyGraphBand,K,E] at H
    | some ps =>
      have T := verifyFastOptimum_sound A P ps (by simpa [verifyGraphBand,K,E] using H)
      simpa only [K] using T

def readBandRecipes (depth : ℕ) (J : Json) : Except String (List BandRecipe) := do
  (← J.getArr?).toList.mapM (readBandRecipe depth)

def verifyGraphBandText (raw plan recipes : String) (depth : ℕ) : Bool :=
  match readRawText raw,Json.parse plan,Json.parse recipes >>= readBandRecipes depth with
  | .ok A,.ok P,.ok rs => verifyGraphBand A P rs
  | _,_,_ => false

theorem verifyGraphBandText_sound (raw plan recipes : String) (depth : ℕ)
    (H : verifyGraphBandText raw plan recipes depth=true) :
    ∃ A,readRawText raw=.ok A ∧ burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  unfold verifyGraphBandText at H
  split at H
  · rename_i A P rs U V W
    exact ⟨A,U,verifyGraphBand_sound A P rs H⟩
  · contradiction

#print axioms compileGraphBand_sound
#print axioms verifyGraphBandText_sound
end BurningVerified.Named
