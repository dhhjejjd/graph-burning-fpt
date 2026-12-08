import HybridOptimal

namespace BurningVerified.Named
open Lean ReplayJson HistoryIO Symbolic.Refute

def targetJson : VolumeTarget → Json
  | .all => .null
  | .labels ns => namesJson ns

def readTarget : Json → Except String VolumeTarget
  | .null => .ok .all
  | j => (parseNames j).map VolumeTarget.labels

theorem readTarget_json (T : VolumeTarget) : readTarget (targetJson T)=.ok T := by
  cases T with
  | all => rfl
  | labels ns =>
    change (parseNames (namesJson ns)).map VolumeTarget.labels=.ok (.labels ns)
    rw [parseNames_namesJson]
    rfl

def weightedEntryJson (x : String × ℕ) : Json := .arr #[.str x.1,toJson x.2]

def readWeightedEntry (j : Json) : Except String (String×ℕ) := do
  match (← j.getArr?).toList with
  | [name,weight] => pure ⟨← name.getStr?,← weight.getNat?⟩
  | _ => throw "weighted entry needs a name and a natural number"

theorem readWeightedEntry_json (p : String × ℕ) :
    readWeightedEntry (weightedEntryJson p)=.ok p := by
  rcases p with ⟨name,w⟩
  simp [readWeightedEntry,weightedEntryJson,Json.getArr?,Json.getStr?,
    json_nat_roundtrip,Bind.bind,Except.bind,Pure.pure,Except.pure]

def weightsJson (xs : List (String × ℕ)) : Json :=
  Json.arr (xs.map weightedEntryJson).toArray

def readWeights (j : Json) : Except String (List (String×ℕ)) := do
  (← j.getArr?).toList.mapM readWeightedEntry

theorem readWeights_json (xs : List (String×ℕ)) : readWeights (weightsJson xs)=.ok xs := by
  simp only [readWeights,weightsJson,Json.getArr?,Bind.bind,Except.bind,Pure.pure,Except.pure]
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.mapM_cons,readWeightedEntry_json,ih]
    rfl

def writeHybrid (D : HybridData) : Json :=
  let root := [("rounds",toJson D.rounds),("cover",D.positive.getD Json.null)]
  match D.lower with
  | .boxed ps => writeCompactOptimal ⟨D.rounds,D.positive,ps⟩
  | .volume U => Json.mkObj (("kind",toJson "optimal-volume")::("targets",targetJson U)::root)
  | .weighted w => Json.mkObj (("kind",toJson "optimal-weighted")::("weights",weightsJson w)::root)

def readHybrid (J : Json) : Except String HybridData := do
  let kind ← (← J.getObjVal? "kind").getStr?
  if kind="optimal-interval" then
    (readCompactOptimal J).map HybridData.ofBoxed
  else
    let k ← natKey J "rounds"
    let obj ← J.getObjVal? "cover"
    let P := match obj with
      | .null => none
      | j => some j
    if kind="optimal-volume" then
      let T ← readTarget (← J.getObjVal? "targets")
      pure ⟨k,P,.volume T⟩
    else if kind="optimal-weighted" then
      let w ← readWeights (← J.getObjVal? "weights")
      pure ⟨k,P,.weighted w⟩
    else throw "unrecognized optimality certificate kind"

theorem readHybrid_writeHybrid (D : HybridData) (N : D.positive≠some Json.null) :
    readHybrid (writeHybrid D)=.ok D := by
  obtain ⟨k,P,L⟩ := D
  have NP : P≠some Json.null := N
  have PN : (match P.getD Json.null with
    | .null => none
    | x => some x)=P := by
    cases E : P with
    | none => rfl
    | some j =>
      cases j <;> try rfl
      exact False.elim (NP E)
  cases L with
  | boxed ps =>
    let base : CompactOptimalData := ⟨k,P,ps⟩
    have Kind : (writeCompactOptimal base).getObjVal? "kind"=.ok (.str "optimal-interval") := rfl
    have R := readCompactOptimal_write base NP
    change readHybrid (writeCompactOptimal base)=_
    simp only [readHybrid,Kind,Json.getStr?,Bind.bind,Except.bind,Pure.pure,Except.pure,if_pos rfl,R]
    rfl
  | volume T =>
    let D : HybridData := ⟨k,P,.volume T⟩
    have Kind : (writeHybrid D).getObjVal? "kind"=.ok (.str "optimal-volume") := rfl
    have K : natKey (writeHybrid D) "rounds"=.ok k := rfl
    have C : (writeHybrid D).getObjVal? "cover"=.ok (P.getD Json.null) := rfl
    have W : (writeHybrid D).getObjVal? "targets"=.ok (targetJson T) := rfl
    change readHybrid (writeHybrid D)=_
    simp only [readHybrid,Kind,Json.getStr?,Bind.bind,Except.bind,Pure.pure,Except.pure,
      if_neg (by decide : "optimal-volume"≠"optimal-interval"),if_true,K,C,W,readTarget_json,PN]
  | weighted xs =>
    let D : HybridData := ⟨k,P,.weighted xs⟩
    have Kind : (writeHybrid D).getObjVal? "kind"=.ok (.str "optimal-weighted") := rfl
    have K : natKey (writeHybrid D) "rounds"=.ok k := rfl
    have C : (writeHybrid D).getObjVal? "cover"=.ok (P.getD Json.null) := rfl
    have W : (writeHybrid D).getObjVal? "weights"=.ok (weightsJson xs) := rfl
    change readHybrid (writeHybrid D)=_
    simp only [readHybrid,Kind,Json.getStr?,Bind.bind,Except.bind,Pure.pure,Except.pure,
      if_neg (by decide : "optimal-weighted"≠"optimal-interval"),
      if_neg (by decide : "optimal-weighted"≠"optimal-volume"),if_true,K,C,W,readWeights_json,PN]

def verifyHybrid (A : RawInput) (J : Json) :
    Except String (Sigma (CompactOptimalChecked A)) := do
  let D ← readHybrid J
  let W ← checkHybridOptimal A D
  pure ⟨D.rounds,W⟩

theorem verifyHybrid_sound (A : RawInput) (J : Json) (Q : Sigma (CompactOptimalChecked A))
    (_H : verifyHybrid A J=.ok Q) : Q.1=A.burningNumber := Q.2.number

theorem verifyHybrid_write (A : RawInput) (D : HybridData) (W : CompactOptimalChecked A D.rounds)
    (N : D.positive≠some Json.null) (E : checkHybridOptimal A D=.ok W) :
    verifyHybrid A (writeHybrid D)=.ok ⟨D.rounds,W⟩ := by
  simp [verifyHybrid,readHybrid_writeHybrid D N,E,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem verifyHybrid_complete (A : RawInput) :
    ∃ (J : Json) (Q : Sigma (CompactOptimalChecked A)),
      verifyHybrid A J=.ok Q ∧ Q.1=A.burningNumber := by
  obtain ⟨D,W,E,V,K⟩ := optimizeCompactFast_certified A
  have U : checkHybridOptimal A (HybridData.ofBoxed D)=.ok W := V
  exact ⟨writeHybrid (HybridData.ofBoxed D),⟨D.rounds,W⟩,
    verifyHybrid_write A (HybridData.ofBoxed D) W (optimizeCompactFast_nonNull A E) U,K⟩

#print axioms readHybrid_writeHybrid
#print axioms verifyHybrid_complete
end BurningVerified.Named
