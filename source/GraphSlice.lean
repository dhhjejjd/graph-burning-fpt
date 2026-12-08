import SliceWire
import FastMatrixRefute

set_option maxHeartbeats 1500000
namespace BurningVerified.Symbolic.Refute.Transport

/-- Compact recipe for a matrix refutation. No matrices are included. -/
structure Recipe where
  slices : List SliceRequest
  leaf : Proof

def resolve (A : Numbered) (p : Proof) : List SliceRequest→Option Proof
  | [] => if checkNumbered A p then some p else none
  | r::rs => do
    let child ← reduceWire A r
    let q ← resolve child p rs
    liftWire A r q

theorem resolve_sound (A : Numbered) (p q : Proof) (rs : List SliceRequest)
    (H : resolve A p rs=some q) : checkNumbered A q=true := by
  cases rs with
  | nil =>
    unfold resolve at H
    split at H
    · rename_i E
      cases H
      exact E
    · contradiction
  | cons r rs =>
    unfold resolve at H
    cases E : reduceWire A r with
    | none => simp [E] at H
    | some child =>
      cases T : resolve child p rs with
      | none => simp [E,T] at H
      | some t =>
        rw [E] at H
        change ((resolve child p rs).bind (liftWire A r))=some q at H
        rw [T] at H
        exact liftWire_checked A r t q H

def compatible (A : Numbered) (p : Proof) : List SliceRequest→Prop
  | [] => checkNumbered A p=true
  | r::rs => ∃ C, reduceWire A r=some C ∧ compatible C p rs

theorem resolve_complete (A : Numbered) (p : Proof) (rs : List SliceRequest)
    (H : compatible A p rs) : ∃ q,resolve A p rs=some q := by
  induction rs generalizing A with
  | nil => exact ⟨p,by simpa [resolve] using show checkNumbered A p=true from H⟩
  | cons r rs ih =>
    obtain ⟨C,E,T⟩ := H
    obtain ⟨q,Q⟩ := ih _ T
    obtain ⟨t,U,_⟩ := liftWire_total A C r q E (resolve_sound C p q rs Q)
    exact ⟨t,by simp [resolve,E,Q,U]⟩

def resolveBatch : List Numbered→List Recipe→Option (List Proof)
  | [],[] => some []
  | A::as,R::rs => do
    let p ← resolve A R.leaf R.slices
    let ps ← resolveBatch as rs
    pure (p::ps)
  | _,_ => none

theorem resolveBatch_checked (As : List Numbered) (rs : List Recipe) (ps : List Proof)
    (H : resolveBatch As rs=some ps) : scan id As ps=true := by
  induction As generalizing rs ps with
  | nil =>
    cases rs with
    | nil => cases H; rfl
    | cons a as => simp [resolveBatch] at H
  | cons A As ih =>
    cases rs with
    | nil => simp [resolveBatch] at H
    | cons r rs =>
      cases E : resolve A r.leaf r.slices with
      | none => simp [resolveBatch,E] at H
      | some p =>
        cases T : resolveBatch As rs with
        | none => simp [resolveBatch,E,T] at H
        | some qs =>
          have L : p::qs=ps := by simpa [resolveBatch,E,T] using H
          subst ps
          simp [scan,resolve_sound A r.leaf p r.slices E,ih _ _ T]

theorem scan_map_eq {α : Type*} (f : α→Numbered) (xs : List α) (ps : List Proof) :
    scan id (xs.map f) ps=scan f xs ps := by
  induction xs generalizing ps with
  | nil => cases ps <;> rfl
  | cons a as ih =>
    cases ps with
    | nil => rfl
    | cons p ps => simp [scan,ih]

def readRecipe (depth : ℕ) (J : Lean.Json) : Except String Recipe := do
  let req ← (← ReplayJson.arrKey J "slices").toList.mapM readSliceRequest
  let p ← readProof depth (← J.getObjVal? "proof")
  pure ⟨req,p⟩

def readRecipes (depth : ℕ) (J : Lean.Json) : Except String (List Recipe) := do
  (← J.getArr?).toList.mapM (readRecipe depth)

#print axioms resolve_complete
#print axioms resolveBatch_checked
end BurningVerified.Symbolic.Refute.Transport

namespace BurningVerified.Named
open Lean Symbolic Symbolic.Refute Symbolic.Refute.Transport

def compileFastMixed (A : RawInput) (k : ℕ) (rs : List Recipe) : Option (List Proof) :=
  if H : 0<A.names.size then resolveBatch (FastMatrix.matrices (A.compactAuto H).net k) rs
  else none

theorem compileFastMixed_checked (A : RawInput) (k : ℕ) (rs : List Recipe) (ps : List Proof)
    (H : compileFastMixed A k rs=some ps) : fastRefute A k ps=true := by
  unfold compileFastMixed at H
  split at H
  · rename_i E
    have U := resolveBatch_checked _ _ _ H
    rw [FastMatrix.matrices,scan_map_eq] at U
    exact (show fastRefute A k ps=true from by simpa only [fastRefute,dif_pos E,FastMatrix.refute] using U)
  · contradiction

def checkMixedOptimum (A : RawInput) (P : Json) (rs : List Recipe) : Bool :=
  match A.m with
  | 0 => rs.isEmpty && verifyFastOptimum A P []
  | k+1 =>
    match compileFastMixed A k rs with
    | none => false
    | some ps => verifyFastOptimum A P ps

theorem checkMixedOptimum_sound (A : RawInput) (P : Json) (rs : List Recipe)
    (H : checkMixedOptimum A P rs=true) : burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  cases K : A.m with
  | zero =>
    simp only [checkMixedOptimum,K,Bool.and_eq_true] at H
    simpa only [K] using verifyFastOptimum_sound A P [] H.2
  | succ k =>
    cases E : compileFastMixed A k rs with
    | none => simp [checkMixedOptimum,K,E] at H
    | some ps =>
      have T := verifyFastOptimum_sound A P ps (by simpa [checkMixedOptimum,K,E] using H)
      simpa only [K] using T

def checkMixedOptimumText (raw plan bundle : String) (depth : ℕ) : Bool :=
  match readRawText raw,Json.parse plan,Json.parse bundle >>= readRecipes depth with
  | .ok A,.ok P,.ok rs => checkMixedOptimum A P rs
  | _,_,_ => false

theorem checkMixedOptimumText_sound (raw plan bundle : String) (depth : ℕ)
    (H : checkMixedOptimumText raw plan bundle depth=true) :
    ∃ A,readRawText raw=.ok A ∧ burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  unfold checkMixedOptimumText at H
  split at H
  · rename_i A P rs U V W
    exact ⟨A,U,checkMixedOptimum_sound A P rs H⟩
  · contradiction

#print axioms compileFastMixed_checked
#print axioms checkMixedOptimumText_sound
end BurningVerified.Named
