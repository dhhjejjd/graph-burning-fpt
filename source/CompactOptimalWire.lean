import CompactOptimal

namespace BurningVerified.Named
open Lean ReplayJson HistoryIO HistoryEngine Symbolic.Refute

def writeCompactOptimal (D : CompactOptimalData) : Json :=
  Json.mkObj ([("kind",toJson "optimal-interval"),("rounds",toJson D.rounds),
    ("cover",D.positive.getD Json.null)] ++ bundleFields D.lower)

def readCompactOptimal (J : Json) : Except String CompactOptimalData := do
  let kind ← (← J.getObjVal? "kind").getStr?
  if kind ≠ "optimal-interval" then throw "not a compressed optimality certificate"
  let k ← natKey J "rounds"
  let obj ← J.getObjVal? "cover"
  let bound ← natKey J "depth"
  let ps ← readBundle bound J
  let cover := match obj with
    | .null => none
    | obj => some obj
  pure ⟨k,cover,ps⟩

theorem readCompactOptimal_write (D : CompactOptimalData)
    (NonNull : D.positive≠some Json.null) :
    readCompactOptimal (writeCompactOptimal D)=.ok D := by
  let d := (D.lower.map proofDepth).foldl max 0
  have P : (D.lower.map proofJson).mapM (readProof d)=.ok D.lower :=
    readProofs_depth _ _ (fun p P => foldMax_mem _ _ _ (List.mem_map.mpr ⟨p,P,rfl⟩))
  have R : readBundle d (writeCompactOptimal D)=.ok D.lower := by
    change (do
      let arr ← (Except.ok ((D.lower.map proofJson).toArray) : Except String (Array Json))
      arr.toList.mapM (readProof d)) = _
    simpa only [Bind.bind,Except.bind,List.toList_toArray] using P
  have K : natKey (writeCompactOptimal D) "rounds"=.ok D.rounds := rfl
  have Cover : (writeCompactOptimal D).getObjVal? "cover"=.ok (D.positive.getD Json.null) := rfl
  have E : natKey (writeCompactOptimal D) "depth"=.ok d := rfl
  have CN : (match D.positive.getD Json.null with
      | .null => none
      | obj => some obj)=D.positive := by
    cases H : D.positive with
    | none => rfl
    | some J =>
      cases J <;> try rfl
      exact False.elim (NonNull H)
  have F : (writeCompactOptimal D).getObjVal? "kind"=.ok (.str "optimal-interval") := rfl
  unfold readCompactOptimal
  simp only [F,Json.getStr?,K,Cover,E,R,Bind.bind,Except.bind,Pure.pure,Except.pure,ne_self_iff_false,if_false,CN]

theorem candidateCompact_nonNull (A : RawInput) (H : 0<A.names.size) (c : Candidate)
    {D : CompactOptimalData} (E : candidateCompact A H c=.ok D) : D.positive≠some Json.null := by
  let C := (withBudget A c.rounds).compress H
  change (prepareRunModel C.compact c.model).map _=.ok D at E
  cases F : prepareRunModel C.compact c.model with
  | error e => simp [F,Except.map] at E
  | ok Q =>
    rw [F] at E
    obtain rfl := Except.ok.inj E
    intro X
    have V := Option.some.inj X
    change Json.obj _=Json.null at V
    contradiction

theorem optimizeCompact_nonNull (A : RawInput) {D : CompactOptimalData}
    (E : optimizeCompact A=.ok D) : D.positive≠some Json.null := by
  unfold optimizeCompact at E
  split at E
  · split at E
    · contradiction
    · exact candidateCompact_nonNull _ _ _ E
  · obtain rfl := Except.ok.inj E
    simp

def verifyCompactOptimalJson (A : RawInput) (J : Json) :
    Except String (Σ k, CompactOptimalChecked A k) := do
  let D ← readCompactOptimal J
  let W ← checkCompactOptimal A D
  pure ⟨D.rounds,W⟩

def optimizeCompactJson (A : RawInput) : Except String Json :=
  (optimizeCompact A).map writeCompactOptimal

theorem optimizeCompactJson_certified (A : RawInput) :
    ∃ (j : Json) (w : Sigma (CompactOptimalChecked A)),
      optimizeCompactJson A=.ok j ∧ verifyCompactOptimalJson A j=.ok w ∧
      w.1=A.burningNumber := by
  obtain ⟨D,W,E,V,K⟩ := optimizeCompact_certified A
  refine ⟨writeCompactOptimal D,⟨D.rounds,W⟩,?_,?_,K⟩
  · rw [optimizeCompactJson,E]
    rfl
  · have S := readCompactOptimal_write D (optimizeCompact_nonNull A E)
    simp [verifyCompactOptimalJson,S,V,Bind.bind,Except.bind,Pure.pure,Except.pure]

def optimalIntervalFromText (raw : String) : Except String Json := do
  let A ← readRawText raw
  optimizeCompactJson A

def checkOptimalIntervalText (raw result : String) : Except String ℕ := do
  let A ← readRawText raw
  let J ← Json.parse result
  let B ← verifyCompactOptimalJson A J
  pure B.1

def optimalIntervalNames (raw result : String) : Except String (List String) := do
  let A ← readRawText raw
  let J ← Json.parse result
  let B ← verifyCompactOptimalJson A J
  pure (B.2.names ())

theorem checkOptimalIntervalText_sound (raw result : String) (k : ℕ)
    (E : checkOptimalIntervalText raw result=.ok k) :
    ∃ A, readRawText raw=.ok A ∧ k=A.burningNumber := by
  unfold checkOptimalIntervalText at E
  cases G : readRawText raw with
  | error s => simp [G,Bind.bind,Except.bind] at E
  | ok A =>
    simp only [G,Bind.bind,Except.bind] at E
    cases J : Json.parse result with
    | error s => simp [J] at E
    | ok j =>
      rw [J] at E
      change (verifyCompactOptimalJson A j).bind (fun w => Except.ok w.1)=Except.ok k at E
      cases C : verifyCompactOptimalJson A j with
      | error s => rw [C] at E; contradiction
      | ok W =>
        rw [C] at E
        have Wk := Except.ok.inj E
        exact ⟨A,rfl,Wk.symm.trans W.2.number⟩

theorem optimalIntervalNames_sound (raw result : String) (ns : List String)
    (E : optimalIntervalNames raw result=.ok ns) :
    ∃ A ss, readRawText raw=.ok A ∧
      (parseNames (namesJson ns) >>= A.readNames)=.ok ss ∧
      ss.length=A.burningNumber ∧ Legal A.edge ss.length (stamp 0 [] ss) ∧
      ∀ v, Burned A.edge ss.length (stamp 0 [] ss) v := by
  unfold optimalIntervalNames at E
  cases G : readRawText raw with
  | error s => simp [G,Bind.bind,Except.bind] at E
  | ok A =>
    simp only [G,Bind.bind,Except.bind] at E
    cases J : Json.parse result with
    | error s => simp [J] at E
    | ok j =>
      rw [J] at E
      change (verifyCompactOptimalJson A j).bind (fun w => Except.ok (w.2.names ()))=Except.ok ns at E
      cases C : verifyCompactOptimalJson A j with
      | error s => rw [C] at E; contradiction
      | ok W =>
        rw [C] at E
        obtain rfl := Except.ok.inj E
        obtain ⟨ss,S,T,L,B⟩ := W.2.history
        refine ⟨A,ss,rfl,?_,T.trans W.2.number,T.symm ▸ L,fun x => T.symm ▸ B x⟩
        rwa [parseNames_namesJson]

#print axioms optimalIntervalNames_sound
#print axioms readCompactOptimal_write
#print axioms optimizeCompactJson_certified
#print axioms checkOptimalIntervalText_sound
end BurningVerified.Named
