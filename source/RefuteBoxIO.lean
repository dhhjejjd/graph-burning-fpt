import RefuteComplete
import RefuteWire

namespace BurningVerified.Named
open Lean Symbolic.Refute HistoryIO HistoryEngine

def checkNoBurnBox (A : RawInput) (m : ℕ) (ps : List Proof) : Bool :=
  if H : 0<A.names.size then checkBoxed ((withBudget A m).compress H).compact ps
  else false

theorem checkNoBurnBox_sound (A : RawInput) (m : ℕ) (ps : List Proof)
    (R : checkNoBurnBox A m ps=true) : ¬burns A m := by
  unfold checkNoBurnBox at R
  split at R
  · rename_i H
    exact fun W => checkBoxed_sound _ ps R (((withBudget A m).compress_complete H).mpr W)
  · contradiction

theorem checkNoBurnBox_iff (A : RawInput) (m : ℕ) (H : 0<A.names.size) :
    (∃ ps, checkNoBurnBox A m ps=true) ↔ ¬burns A m := by
  simp only [checkNoBurnBox,dif_pos H]
  exact (checkBoxed_iff _).trans (not_congr ((withBudget A m).compress_complete H))

def checkOptimalBox (A : RawInput) (ns : List String) (ps : List Proof) : Bool :=
  match A.readNames ns with
  | .error _ => false
  | .ok ss =>
    checkRaw A.arcs A.m ss &&
      match ss.length with
      | 0 => ps.isEmpty
      | k+1 => checkNoBurnBox A k ps

theorem checkOptimalBox_iff (A : RawInput) (ns : List String) :
    (∃ ps, checkOptimalBox A ns ps=true) ↔
      ∃ ss, A.readNames ns=.ok ss ∧ ss.length≤A.m ∧
        Legal A.edge ss.length (stamp 0 [] ss) ∧
        (∀ v, Burned A.edge ss.length (stamp 0 [] ss) v) ∧
        ∀ k<ss.length, ¬burns A k := by
  constructor
  · rintro ⟨ps,R⟩
    unfold checkOptimalBox at R
    split at R
    · contradiction
    · rename_i ss S
      simp only [Bool.and_eq_true] at R
      obtain ⟨B,L,V⟩ := (checkRaw_iff A.arcs A.m ss).mp R.1
      refine ⟨ss,S,B,L,V,?_⟩
      intro k K W
      cases E : ss.length with
      | zero => omega
      | succ t =>
        have D : checkNoBurnBox A t ps=true := by simpa only [E] using R.2
        obtain ⟨s,S',hs,J,C⟩ := W
        exact checkNoBurnBox_sound A t ps D ⟨s,by omega,hs,J,C⟩
  · rintro ⟨ss,S,B,L,V,W⟩
    have R := (checkRaw_iff A.arcs A.m ss).mpr ⟨B,L,V⟩
    cases E : ss.length with
    | zero => exact ⟨[],by simp [checkOptimalBox,S,R,E]⟩
    | succ k =>
      have H : 0<A.names.size := by
        cases ss with
        | nil => simp at E
        | cons v _ => exact Nat.zero_lt_of_lt v.isLt
      obtain ⟨ps,P⟩ := (checkNoBurnBox_iff A k H).mpr (W k (by omega))
      exact ⟨ps,by simp [checkOptimalBox,S,R,E,P]⟩

def boxedAt (A : RawInput) (k : ℕ) : Except String (List Symbolic.Numbered) :=
  if H : 0<A.names.size then .ok (boxedSystems ((withBudget A k).compress H).compact)
  else .error "empty graph cannot be refuted"

def lowerBoxed (A : RawInput) (ns : List String) : Except String (List Symbolic.Numbered) :=
  match A.readNames ns with
  | .error msg => .error msg
  | .ok ss =>
    if checkRaw A.arcs A.m ss then
      match ss.length with
      | 0 => .ok []
      | k+1 => boxedAt A k
    else .error "the proposed firing history is not a legal cover"

def checkNoBurnBoxText (raw bundle : String) (depth : ℕ) : Bool :=
  match readRawText raw,readBundleText depth bundle with
  | .ok A,.ok ps => checkNoBurnBox A A.m ps
  | _,_ => false

theorem checkNoBurnBoxText_sound (raw cert : String) (depth : ℕ)
    (R : checkNoBurnBoxText raw cert depth=true) :
    ∃ A ps, readRawText raw=.ok A ∧ readBundleText depth cert=.ok ps ∧ ¬burns A A.m := by
  unfold checkNoBurnBoxText at R
  split at R
  · rename_i A ps P Q
    exact ⟨A,ps,P,Q,checkNoBurnBox_sound A A.m ps R⟩
  · contradiction

def checkOptimalBoxText (raw names bundle : String) (depth : ℕ) : Bool :=
  match readRawText raw,Json.parse names >>= parseNames,readBundleText depth bundle with
  | .ok A,.ok ns,.ok ps => checkOptimalBox A ns ps
  | _,_,_ => false

theorem checkOptimalBoxText_sound (raw names bundle : String) (depth : ℕ)
    (H : checkOptimalBoxText raw names bundle depth=true) :
    ∃ A ns ss, readRawText raw=.ok A ∧ (Json.parse names >>= parseNames)=.ok ns ∧
      A.readNames ns=.ok ss ∧ ss.length≤A.m ∧
      Legal A.edge ss.length (stamp 0 [] ss) ∧
      (∀ v, Burned A.edge ss.length (stamp 0 [] ss) v) ∧
      ∀ k<ss.length, ¬burns A k := by
  unfold checkOptimalBoxText at H
  split at H
  · rename_i A ns ps P Q R
    obtain ⟨ss,T,V⟩ := (checkOptimalBox_iff A ns).mp ⟨ps,H⟩
    exact ⟨A,ns,ss,P,Q,T,V⟩
  · contradiction

#print axioms checkNoBurnBox_iff
#print axioms checkOptimalBox_iff
#print axioms checkNoBurnBoxText_sound
#print axioms checkOptimalBoxText_sound
end BurningVerified.Named
