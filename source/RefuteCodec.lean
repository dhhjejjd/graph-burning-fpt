import RefuteOutput
import RefuteWire

namespace BurningVerified.Symbolic.Refute
open Lean ReplayJson

theorem jsonInt (i : ℤ) : (toJson i).getInt?=.ok i := by
  cases i <;> rfl

theorem readUses_jsonUses (xs : List Use) : readUses (jsonUses xs)=.ok xs := by
  let row := fun (u : Use) => Json.arr #[toJson u.1,toJson u.2]
  let read := fun J : Json => do
    let a ← J.getArr?
    if a.size != 2 then throw "row use must be [row,natural multiplier]"
    pure (← natAt a 0,← natAt a 1)
  have J (u : Use) : read (row u)=.ok u := by cases u; rfl
  have W : (xs.map row).mapM read=.ok xs := by
    induction xs with
    | nil => rfl
    | cons u xs ih => simp only [List.map_cons,List.mapM_cons,J,ih]; rfl
  simpa only [readUses,jsonUses,row,read,Json.getArr?,Pure.pure,Bind.bind,Except.pure,Except.bind,
    List.toList_toArray] using W

theorem readTerms_jsonTerms (xs : List (Term ℕ)) : readTerms (jsonTerms xs)=.ok xs := by
  let row := fun (u : Term ℕ) => Json.arr #[toJson u.1,toJson u.2]
  let read := fun J : Json => do
    let a ← J.getArr?
    if a.size != 2 then throw "term must be [column,integer coefficient]"
    pure (← natAt a 0,← (← arrayAt a 1).getInt?)
  have J (u : Term ℕ) : read (row u)=.ok u := by
    obtain ⟨a,b⟩ := u
    cases b <;> rfl
  have W : (xs.map row).mapM read=.ok xs := by
    induction xs with
    | nil => rfl
    | cons u xs ih => simp only [List.map_cons,List.mapM_cons,J,ih]; rfl
  simpa only [readTerms,jsonTerms,row,read,Json.getArr?,Pure.pure,Bind.bind,Except.pure,Except.bind,
    List.toList_toArray] using W

theorem readPins_jsonPins (xs : List Pin) : readPins (jsonPins xs)=.ok xs := by
  let row := fun (p : Pin) => Json.arr #[toJson p.value,toJson p.lower,toJson p.upper]
  let read := fun j : Json => do
    let p ← j.getArr?
    if p.size != 3 then throw "pin must be [value,lower row,upper row]"
    pure (⟨← (← arrayAt p 0).getInt?,← natAt p 1,← natAt p 2⟩ : Pin)
  have J (u : Pin) : read (row u)=.ok u := by
    obtain ⟨a,b,c⟩ := u
    cases a <;> rfl
  have W : (xs.map row).mapM read=.ok xs := by
    induction xs with
    | nil => rfl
    | cons u xs ih => simp only [List.map_cons,List.mapM_cons,J,ih]; rfl
  simpa only [readPins,jsonPins,row,read,Json.getArr?,Pure.pure,Bind.bind,Except.pure,Except.bind,
    List.toList_toArray] using W

set_option maxHeartbeats 750000 in
theorem readProof_proofJson (p : Proof) (d : ℕ) (H : proofDepth p≤d) :
    readProof d (proofJson p)=.ok p := by
  induction p generalizing d with
  | close rows =>
    cases d with
    | zero => simp [proofDepth] at H
    | succ d =>
      change (Proof.close <$> readUses (jsonUses rows)) = _
      rw [readUses_jsonUses]; rfl
  | point bad pins =>
    cases d with
    | zero => simp [proofDepth] at H
    | succ d =>
      change (Proof.point bad <$> readPins (jsonPins pins)) = _
      rw [readPins_jsonPins]; rfl
  | cut rows k p ih =>
    cases d with
    | zero => simp [proofDepth] at H
    | succ d =>
      have D : proofDepth p≤d := by simp [proofDepth] at H; omega
      change (do
        let uses ← readUses (jsonUses rows)
        let q ← readProof d (proofJson p)
        pure (Proof.cut uses k q)) = _
      rw [readUses_jsonUses,ih d D]; rfl
  | split ts b p q ih ih' =>
    cases d with
    | zero => simp [proofDepth] at H
    | succ d =>
      have D : max (proofDepth p) (proofDepth q) ≤ d := by simp [proofDepth] at H; omega
      change (do
        let terms ← readTerms (jsonTerms ts)
        let b' ← (toJson b).getInt?
        let P ← readProof d (proofJson p)
        let Q ← readProof d (proofJson q)
        pure (Proof.split terms b' P Q)) = _
      rw [readTerms_jsonTerms,jsonInt,ih d ((le_max_left _ _).trans D),ih' d ((le_max_right _ _).trans D)]
      rfl

#print axioms readProof_proofJson
end BurningVerified.Symbolic.Refute

namespace BurningVerified.Symbolic.Refute
open Lean ReplayJson

theorem foldMax_ge (xs : List ℕ) (a : ℕ) : a≤xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_refl _
  | cons b xs ih => exact (le_max_left _ _).trans (ih (max a b))

theorem foldMax_mem (xs : List ℕ) (a b : ℕ) (H : b∈xs) : b≤xs.foldl max a := by
  induction xs generalizing a with
  | nil => contradiction
  | cons c xs ih =>
    rcases List.mem_cons.mp H with rfl|H
    · exact (le_max_right _ _).trans (foldMax_ge xs (max a b))
    · exact ih _ H

theorem readProofs_depth (ps : List Proof) (d : ℕ)
    (H : ∀ p∈ps, proofDepth p≤d) :
    (ps.map proofJson).mapM (readProof d)=.ok ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.mapM_cons,readProof_proofJson p d (H p (by simp)),
      ih (fun q Q => H q (List.mem_cons_of_mem _ Q))]
    rfl

end BurningVerified.Symbolic.Refute

namespace BurningVerified.Named
open Lean ReplayJson Symbolic.Refute HistoryEngine

def optimalJson (A : RawInput) (ns : List String) (ps : List Proof) : Json :=
  Json.mkObj ([("kind",toJson "optimal"),("verifiedBudget",toJson A.names.size),
    ("firing",namesJson ns)] ++ bundleFields ps)

def optimizeJson (A : RawInput) : Except String Json :=
  (optimizeRaw A).map (fun (ns,ps) => optimalJson A ns ps)

def parseOptimalData (J : Json) : Except String (List String × List Proof) := do
  let S ← parseNames (← J.getObjVal? "firing")
  let d ← natKey J "depth"
  let P ← readBundle d J
  pure (S,P)

theorem parseOptimalData_optimalJson (A : RawInput) (ns : List String) (ps : List Proof) :
    parseOptimalData (optimalJson A ns ps)=.ok (ns,ps) := by
  let d := (ps.map proofDepth).foldl max 0
  have P : (ps.map proofJson).mapM (readProof d)=.ok ps :=
    readProofs_depth _ _ (fun p P => foldMax_mem _ _ _ (List.mem_map.mpr ⟨p,P,rfl⟩))
  have R : readBundle d (optimalJson A ns ps)=.ok ps := by
    change (do
      let arr ← (Except.ok ((ps.map proofJson).toArray) : Except String (Array Json))
      arr.toList.mapM (readProof d)) = _
    simpa only [Bind.bind,Except.bind,List.toList_toArray] using P
  change (do
    let S ← parseNames (namesJson ns)
    let P ← readBundle d (optimalJson A ns ps)
    pure (S,P)) = _
  rw [parseNames_namesJson,R]; rfl

def checkOptimalData (A : RawInput) (J : Json) : Bool :=
  match parseOptimalData J with
  | .error _ => false
  | .ok (ns,ps) => checkOptimalBox (withBudget A A.names.size) ns ps

theorem checkOptimalData_sound (A : RawInput) (J : Json)
    (H : checkOptimalData A J=true) :
    ∃ ns ps ss, parseOptimalData J=.ok (ns,ps) ∧ A.readNames ns=.ok ss ∧
      Legal A.edge ss.length (stamp 0 [] ss) ∧
      (∀ v, Burned A.edge ss.length (stamp 0 [] ss) v) ∧
      ∀ k<ss.length, ¬burns A k := by
  unfold checkOptimalData at H
  split at H
  · contradiction
  · rename_i ns ps E
    obtain ⟨ss,S,_,L,C,N⟩ := (checkOptimalBox_iff _ _).mp ⟨ps,H⟩
    exact ⟨ns,ps,ss,E,S,L,C,N⟩

theorem optimizeJson_certified (A : RawInput) :
    ∃ J, optimizeJson A=.ok J ∧ checkOptimalData A J=true := by
  obtain ⟨ns,ps,R,V⟩ := optimizeRaw_certified A
  refine ⟨optimalJson A ns ps,?_,?_⟩
  · rw [optimizeJson,R]
    rfl
  · simp [checkOptimalData,parseOptimalData_optimalJson,V]

#print axioms parseOptimalData_optimalJson
#print axioms optimizeJson_certified
#print axioms checkOptimalData_sound
end BurningVerified.Named

namespace BurningVerified.Named
open Lean HistoryEngine

def checkOptimalResultText (raw result : String) : Bool :=
  match readRawText raw,Json.parse result with
  | .ok A,.ok J => checkOptimalData A J
  | _,_ => false

theorem checkOptimalResultText_sound (raw result : String)
    (H : checkOptimalResultText raw result=true) :
    ∃ A J ns ps ss, readRawText raw=.ok A ∧ Json.parse result=.ok J ∧
      parseOptimalData J=.ok (ns,ps) ∧ A.readNames ns=.ok ss ∧
      Legal A.edge ss.length (stamp 0 [] ss) ∧
      (∀ v, Burned A.edge ss.length (stamp 0 [] ss) v) ∧
      ∀ k<ss.length, ¬burns A k := by
  unfold checkOptimalResultText at H
  split at H
  · rename_i A J P Q
    obtain ⟨ns,ps,ss,E,N⟩ := checkOptimalData_sound A J H
    exact ⟨A,J,ns,ps,ss,P,Q,E,N⟩
  · contradiction

#print axioms checkOptimalResultText_sound
end BurningVerified.Named
