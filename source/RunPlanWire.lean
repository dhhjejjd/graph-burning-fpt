import RunModelIO
import RunPlanCheck

namespace BurningVerified.HistoryIO
open Lean Corridors ReplayJson BurningOrdinary.Batch

def readRun (j : Json) : Except String Run := do
  match (← j.getArr?).toList with
  | [a,b] => pure ⟨← a.getNat?,← b.getNat?⟩
  | _ => throw "an interval requires exactly two endpoints"

def readRunSource (P : GraphInput) (j : Json) : Except String P.net.Source := do
  let r ← natKey j "radius"
  let v ← (← arrKey j "center").toList.mapM Json.getNat?
  match v with
  | [0,a] => if H : a<P.h then pure ⟨r,Home.mark ⟨a,H⟩⟩ else throw "invalid special marker"
  | [1,e,x] =>
    if E : e<P.c then
      let c : Fin P.c := ⟨e,E⟩
      if X : x<P.net.len c then pure ⟨r,Home.inside c x X⟩
      else throw "special corridor position out of range"
    else throw "invalid special corridor"
  | _ => throw "invalid special center"

def wireHome {P : GraphInput} (s : P.net.Home) : List ℕ :=
  match s with
  | .mark a => [0,a.val]
  | .inside e x _ => [1,e.val,x]

def writeRunSource {P : GraphInput} (s : P.net.Source) : Json :=
  Json.mkObj [("radius",toJson s.r),("center",Json.arr (((wireHome (P:=P) s.home).map toJson).toArray))]

def writeRun (r : Run) : Json := Json.arr #[toJson r.lo,toJson r.hi]

def writeRunRow (rs : List Run) : Json := Json.arr ((rs.map writeRun).toArray)

def writeRunDoc {P : GraphInput} (W : RunModelPlan P) : Json :=
  let srcs := W.sources.map (writeRunSource (P:=P))
  let rows := (List.ofFn W.rows).map writeRunRow
  Json.mkObj [("m",toJson P.m),("vertices",toJson P.net.numberVertices),
    ("specials",Json.arr srcs.toArray),("rows",Json.arr rows.toArray)]

/-- Verify a supplied standalone interval certificate, without re-running the
    integer model solver or the odd partition constructor. -/
def verifyRunDoc (P : GraphInput) (j : Json) : Except String (RunModelPlan P) := do
  let bound ← natKey j "m"
  if bound≠P.m then throw "certificate budget does not match graph input"
  let ss ← (← arrKey j "specials").toList.mapM (readRunSource P)
  let rows ← (← arrKey j "rows").toList.mapM (fun row => do
    (← row.getArr?).toList.mapM readRun)
  if H : rows.length=P.c then
    let R : Fin P.c → List Run := fun i => rows.get ⟨i.val,by rw [H]; exact i.isLt⟩
    if C : P.net.checkRunPlan P.m ss R=true then
      let A := P.net.checkRunPlan_sound ss R C
      pure ⟨ss,R,A.1,A.2⟩
    else throw "invalid coverage or overlapping radii"
  else throw "wrong number of corridor rows"

theorem verifyRunDoc_sound (P : GraphInput) (j : Json) (Q : RunModelPlan P)
    (_H : verifyRunDoc P j=.ok Q) :
    HistoryEngine.coversBudget P.net.Edge P.m Q.plan :=
  Q.covers

theorem verifyRunDoc_fire (P : GraphInput) (j : Json) (Q : RunModelPlan P)
    (_H : verifyRunDoc P j=.ok Q) :
    P.net.checkHistory P.m (P.net.generateFrom P.m Q.plan)=true :=
  P.net.generateFrom_ok _ _ Q.covers

#print axioms verifyRunDoc_sound

theorem readRun_writeRun (r : Run) : readRun (writeRun r)=.ok r := by
  cases r
  simp [readRun,writeRun,Json.getArr?,json_nat_roundtrip,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem arrKey_writeRunSource (P : GraphInput) (s : P.net.Source) :
    arrKey (writeRunSource s) "center"=.ok (((wireHome (P:=P) s.home).map toJson).toArray) := by
  rfl

theorem readRunSource_write (P : GraphInput) (s : P.net.Source) :
    readRunSource P (writeRunSource s)=.ok s := by
  have Radius : natKey (writeRunSource s) "radius"=.ok s.r := rfl
  unfold readRunSource
  rw [Radius,arrKey_writeRunSource]
  simp only [Bind.bind,Except.bind,List.toList_toArray,json_nums_roundtrip]
  cases s with
  | mk r home =>
    cases home with
    | mark a => simp [wireHome,a.isLt,Pure.pure,Except.pure]
    | inside e x X => simp [wireHome,e.isLt,X,Pure.pure,Except.pure]

theorem readRunRow_write (xs : List Run) :
    (do let a ← (writeRunRow xs).getArr?; a.toList.mapM readRun) = .ok xs := by
  simp only [writeRunRow,Json.getArr?,Bind.bind,Except.bind,Pure.pure,Except.pure,List.toList_toArray]
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.mapM_cons,readRun_writeRun,ih]
    rfl

theorem readRunSources_write (P : GraphInput) (ss : List P.net.Source) :
    (ss.map (writeRunSource (P:=P))).mapM (readRunSource P)=.ok ss := by
  induction ss with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.mapM_cons,readRunSource_write,ih]
    rfl

theorem readRunRows_write (rows : List (List Run)) :
    (rows.map writeRunRow).mapM (fun row : Json => do
      (← row.getArr?).toList.mapM readRun) = .ok rows := by
  induction rows with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.mapM_cons,readRunRow_write,ih]
    rfl


theorem verifyRunDoc_writeRunDoc (P : GraphInput) (W : RunModelPlan P)
    (H : P.net.checkRunPlan P.m W.sources W.rows=true) :
    verifyRunDoc P (writeRunDoc W)=.ok W := by
  have A : natKey (writeRunDoc W) "m"=.ok P.m := rfl
  have B : arrKey (writeRunDoc W) "specials"=.ok
      (W.sources.map (writeRunSource (P:=P))).toArray := rfl
  have C : arrKey (writeRunDoc W) "rows"=.ok
      ((List.ofFn W.rows).map writeRunRow).toArray := rfl
  unfold verifyRunDoc
  simp only [A,B,C,Bind.bind,Except.bind,Pure.pure,Except.pure,
    List.toList_toArray,ne_self_iff_false,if_false,readRunSources_write,readRunRows_write]
  have RR := readRunRows_write (List.ofFn W.rows)
  simp only [Bind.bind,Except.bind] at RR
  rw [RR]
  simp [List.get_ofFn,H]

#print axioms verifyRunDoc_writeRunDoc
end BurningVerified.HistoryIO
