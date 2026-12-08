import FastRunProjection
import ThinRunClosure

namespace BurningVerified.FastRecovery
open BurningVerified.HistoryIO Symbolic Symbolic.Thin BurningVerified.Named
open Lean

def readProjection (P : GraphInput) (j : Json) : Except String (List P.net.Source) := do
  (← ReplayJson.arrKey j "specials").toList.mapM (readRunSource P)

def writeProjection {P : GraphInput} (ss : List P.net.Source) : Json :=
  Json.mkObj [("specials",Json.arr ((ss.map (writeRunSource (P:=P))).toArray))]

theorem readProjection_write (P : GraphInput) (ss : List P.net.Source) :
    readProjection P (writeProjection ss)=.ok ss := by
  have H : ReplayJson.arrKey (writeProjection ss) "specials"=.ok
      ((ss.map (writeRunSource (P:=P))).toArray) := rfl
  simp only [readProjection,H,Bind.bind,Except.bind]
  exact readRunSources_write P ss

theorem prepareFast_sparse (P : GraphInput) {ss : List P.net.Source} {W : RunModelPlan P}
    (E : prepareFast P ss=.ok W) : verifySparseDoc P (writeSparseDoc W)=.ok W := by
  obtain ⟨_,_,S,_⟩ := prepareFast_desc P E
  unfold verifySparseDoc
  rw [inflateSparseDoc_complete W ((shortRowsOk_exact W.rows).mp S)]
  exact prepareFast_wire P E

def fastProjectionPlan (P : GraphInput) (j : Json) : Except String Json := do
  let ss ← readProjection P j
  let W ← prepareFast P ss
  pure (writeSparseDoc W)

theorem fastProjectionPlan_verified (P : GraphInput) (j J : Json)
    (E : fastProjectionPlan P j=.ok J) :
    ∃ W, verifySparseDoc P J=.ok W := by
  unfold fastProjectionPlan at E
  cases R : readProjection P j with
  | error e => simp [R,Bind.bind,Except.bind] at E
  | ok ss =>
    cases K : prepareFast P ss with
    | error e => simp [R,K,Bind.bind,Except.bind] at E
    | ok W =>
      simp only [R,K,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at E
      exact ⟨W,E ▸ prepareFast_sparse P K⟩

theorem fastProjectionPlan_iff (P : GraphInput) :
    (∃ j J, fastProjectionPlan P j=.ok J) ↔
    ∃ t≤P.m, ∃ history, Legal P.net.Edge t history ∧ ∀ v, Burned P.net.Edge t history v := by
  constructor
  · rintro ⟨j,J,E⟩
    obtain ⟨W,V⟩ := fastProjectionPlan_verified P j J E
    exact (sparse_doc_iff P).mp ⟨J,W,V⟩
  · intro B
    obtain ⟨ss,W,E⟩ := (prepareFast_iff_burns P).mpr B
    exact ⟨writeProjection ss,writeSparseDoc W,by simp [fastProjectionPlan,readProjection_write,
      E,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

def fastRawProjectionPlan {A : RawInput} (C : Compression A) (j : Json) : Except String Json := do
  let ss ← readProjection C.compact j
  let W ← prepareFast C.compact ss
  pure (writeRawRun C W)

theorem fastRawProjectionPlan_verified {A : RawInput} (C : Compression A) (j J : Json)
    (E : fastRawProjectionPlan C j=.ok J) :
    ∃ W,checkRawRun C J=.ok W := by
  unfold fastRawProjectionPlan at E
  cases R : readProjection C.compact j with
  | error e => simp [R,Bind.bind,Except.bind] at E
  | ok ss =>
    cases K : prepareFast C.compact ss with
    | error e => simp [R,K,Bind.bind,Except.bind] at E
    | ok W =>
      simp only [R,K,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at E
      refine ⟨W,?_⟩
      rw [← E]
      unfold checkRawRun
      have X : (writeRawRun C W).getObjVal? "compression"=.ok (compressionJson C) := rfl
      have Y : (writeRawRun C W).getObjVal? "plan"=.ok (writeRunDoc W) := rfl
      simp [X,Y,prepareFast_wire C.compact K]

theorem fastRawProjectionPlan_sound {A : RawInput} (C : Compression A) (j J : Json)
    (E : fastRawProjectionPlan C j=.ok J) :
    ∃ t≤A.m, ∃ history, Legal A.edge t history ∧ ∀ v, Burned A.edge t history v := by
  obtain ⟨W,V⟩ := fastRawProjectionPlan_verified C j J E
  exact checkRawRun_sound C J W V

#print axioms fastRawProjectionPlan_sound
#print axioms fastProjectionPlan_verified
#print axioms fastProjectionPlan_iff
end BurningVerified.FastRecovery
