import RefuteGraph

namespace BurningVerified.Symbolic.Refute
open Lean ReplayJson

def readUses (J : Json) : Except String (List Use) := do
  (← J.getArr?).toList.mapM fun V => do
    let a ← V.getArr?
    if a.size != 2 then throw "row use must be [row,natural multiplier]"
    pure (← natAt a 0,← natAt a 1)

def readTerms (J : Json) : Except String (List (Term ℕ)) := do
  (← J.getArr?).toList.mapM fun V => do
    let a ← V.getArr?
    if a.size != 2 then throw "term must be [column,integer coefficient]"
    pure (← natAt a 0,← (← arrayAt a 1).getInt?)

def readPins (J : Json) : Except String (List Pin) := do
  (← J.getArr?).toList.mapM fun j => do
    let p ← j.getArr?
    if p.size != 3 then throw "pin must be [value,lower row,upper row]"
    pure (⟨← (← arrayAt p 0).getInt?,← natAt p 1,← natAt p 2⟩ : Pin)

def readProof : ℕ → Json → Except String Proof
  | 0,_ => .error "certificate depth limit"
  | k+1,J => do
    let a ← J.getArr?
    let kind ← natAt a 0
    match kind with
    | 0 =>
      if a.size != 2 then throw "leaf must be [0,uses]"
      pure (.close (← readUses (← arrayAt a 1)))
    | 1 =>
      if a.size != 4 then throw "cut must be [1,divisor,uses,child]"
      pure (.cut (← readUses (← arrayAt a 2)) (← natAt a 1)
        (← readProof k (← arrayAt a 3)))
    | 2 =>
      if a.size != 5 then throw "split must be [2,terms,b,left,right]"
      pure (.split (← readTerms (← arrayAt a 1)) (← (← arrayAt a 2).getInt?)
        (← readProof k (← arrayAt a 3)) (← readProof k (← arrayAt a 4)))
    | 3 =>
      if a.size != 3 then throw "fixed leaf must be [3,violated row,pins]"
      let bad ← natAt a 1
      pure (.point bad (← readPins (← arrayAt a 2)))
    | _ => throw "unknown proof rule"

def readBundle (depth : ℕ) (J : Json) : Except String (List Proof) := do
  (← arrKey J "proofs").toList.mapM (readProof depth)

def readBundleText (depth : ℕ) (s : String) := Json.parse s >>= readBundle depth

def readMatrix (J : Json) : Except String Numbered := do
  let width ← natKey J "width"
  let rows : List Row ← (← arrKey J "rows").toList.mapM fun r => do
    let rhs ← (← r.getObjVal? "rhs").getInt?
    let ts ← readTerms (← r.getObjVal? "terms")
    pure ⟨ts,rhs⟩
  pure ⟨width,rows⟩

end BurningVerified.Symbolic.Refute

namespace BurningVerified.Named
open Lean HistoryEngine Symbolic.Refute

def checkNoBurnText (raw bundle : String) (depth : ℕ) : Bool :=
  match readRawText raw,readBundleText depth bundle with
  | .ok A,.ok ps => checkNoBurn A A.m ps
  | _,_ => false

theorem checkNoBurnText_sound (raw bundle : String) (d : ℕ)
    (H : checkNoBurnText raw bundle d=true) :
    ∃ A ps, readRawText raw=.ok A ∧ readBundleText d bundle=.ok ps ∧ ¬burns A A.m := by
  unfold checkNoBurnText at H
  split at H
  · rename_i A ps P Q
    exact ⟨A,ps,P,Q,checkNoBurn_sound A A.m ps H⟩
  · contradiction

def checkOptimalText (raw names bundle : String) (depth : ℕ) : Bool :=
  match readRawText raw,Json.parse names >>= parseNames,readBundleText depth bundle with
  | .ok A,.ok ns,.ok ps => checkOptimal A ns ps
  | _,_,_ => false

theorem checkOptimalText_sound (raw names bundle : String) (d : ℕ)
    (H : checkOptimalText raw names bundle d=true) :
    ∃ A ns ss, readRawText raw=.ok A ∧ (Json.parse names >>= parseNames)=.ok ns ∧
      A.readNames ns=.ok ss ∧ ss.length≤A.m ∧
      Legal A.edge ss.length (stamp 0 [] ss) ∧
      (∀ v, Burned A.edge ss.length (stamp 0 [] ss) v) ∧
      ∀ k<ss.length, ¬burns A k := by
  unfold checkOptimalText at H
  split at H
  · rename_i A ns ps P Q R
    obtain ⟨ss,T,V⟩ := checkOptimal_sound A ns ps H
    exact ⟨A,ns,ss,P,Q,T,V⟩
  · contradiction

#print axioms checkNoBurnText_sound
#print axioms checkOptimalText_sound
end BurningVerified.Named
