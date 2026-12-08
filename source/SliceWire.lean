import SliceModels
import RefuteCodec
set_option maxHeartbeats 1200000

namespace BurningVerified.Symbolic.Refute.Transport
open Lean ReplayJson

structure SliceRequest where
  normal : List ℤ
  rhs : ℤ
  pos : ℕ
  neg : ℕ

def SliceRequest.n (R : SliceRequest) : ℕ := R.normal.length-1
def SliceRequest.coeffs (R : SliceRequest) (i : Fin (R.n+1)) : ℤ := modelVal R.normal i.val

def ready (A : Numbered) (R : SliceRequest) : Bool :=
  decide (R.normal.length=R.n+1 ∧ A.width=R.n+1) &&
    guard R.coeffs R.rhs R.pos R.neg A.rows

def reduceWire (A : Numbered) (R : SliceRequest) : Option Numbered :=
  if ready A R then some (childSystem R.coeffs R.rhs A.rows) else none

def liftWire (A : Numbered) (R : SliceRequest) (p : Proof) : Option Proof :=
  if ready A R then compileGuarded R.coeffs R.rhs R.pos R.neg A.rows p else none

theorem ready_spec (A : Numbered) (R : SliceRequest) (H : ready A R=true) :
    A.width=R.n+1 ∧ guard R.coeffs R.rhs R.pos R.neg A.rows=true := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at H
  exact ⟨H.1.2,H.2⟩

theorem liftWire_checked (A : Numbered) (R : SliceRequest) (p q : Proof)
    (E : liftWire A R p=some q) : checkNumbered A q=true := by
  unfold liftWire at E
  split at E
  · rename_i H
    have P := compileGuarded_sound R.coeffs R.rhs R.pos R.neg A.rows p q E
    unfold checkNumbered at P ⊢
    rw [(ready_spec A R H).1]
    exact P
  · contradiction

theorem liftWire_total (A C : Numbered) (R : SliceRequest) (p : Proof)
    (E : reduceWire A R=some C) (P : checkNumbered C p=true) :
    ∃ q,liftWire A R p=some q ∧ checkNumbered A q=true := by
  unfold reduceWire at E
  split at E
  · rename_i H
    cases E
    obtain ⟨q,Q,V⟩ := compileGuarded_success R.coeffs R.rhs R.pos R.neg A.rows p
      (ready_spec A R H).2 P
    have L : liftWire A R p=some q := by simp [liftWire,H,Q]
    exact ⟨q,L,liftWire_checked A R p q L⟩
  · contradiction

theorem reduceWire_model_iff (A C : Numbered) (R : SliceRequest)
    (E : reduceWire A R=some C) :
    (∃ xs,check A xs=true) ↔ ∃ ys,check C ys=true := by
  unfold reduceWire at E
  split at E
  · rename_i H
    cases E
    have D : A=⟨R.n+1,A.rows⟩ := congrArg (fun w => (⟨w,A.rows⟩ : Numbered)) (ready_spec A R H).1
    have T := guardedModel_iff R.coeffs R.rhs R.pos R.neg A.rows (ready_spec A R H).2
    exact ⟨fun ⟨xs,X⟩ => T.mp ⟨xs,D ▸ X⟩,fun Y=>
      let ⟨xs,X⟩ := T.mpr Y
      ⟨xs,D.symm ▸ X⟩⟩
  · contradiction

def readSliceRequest (J : Json) : Except String SliceRequest := do
  let normal ← (← arrKey J "normal").toList.mapM Json.getInt?
  let rhs ← (← J.getObjVal? "rhs").getInt?
  let pos ← natKey J "pos"
  let neg ← natKey J "neg"
  pure ⟨normal,rhs,pos,neg⟩

def liftText (matrix request certificate : String) (depth : ℕ) : Option Proof :=
  match Json.parse matrix >>= readMatrix,Json.parse request >>= readSliceRequest,
    Json.parse certificate >>= readProof depth with
  | .ok A,.ok R,.ok p => liftWire A R p
  | _,_,_ => none

theorem liftText_checked (matrix request cert : String) (depth : ℕ) (q : Proof)
    (H : liftText matrix request cert depth=some q) :
    ∃ A, (Json.parse matrix >>= readMatrix)=.ok A ∧ checkNumbered A q=true := by
  unfold liftText at H
  split at H
  · rename_i A R p EQ EG EP
    exact ⟨A,EQ,liftWire_checked A R p q H⟩
  · contradiction

#print axioms liftWire_total
#print axioms reduceWire_model_iff
#print axioms liftText_checked
end BurningVerified.Symbolic.Refute.Transport
