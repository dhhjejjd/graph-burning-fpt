import ColumnModel
import ReplayJson

namespace BurningVerified.Symbolic.Compact.IO
open Lean Corridors ReplayJson

structure Input where
  h : ℕ
  c : ℕ
  es : Fin c → EdgeSpec h
  mark0 : Fin h
  m : ℕ

def Input.net (P : Input) : Corridors (Fin P.h) (Fin P.c) := graphOf P.es

/-- A corridor input, not an untrusted model or a supplied matrix. -/
def parseInput (J : Json) : Except String Input := do
  let h ← natKey J "h"
  let mark0 : Fin h ← if H : 0<h then pure ⟨0,H⟩ else throw "no markers"
  let E ← arrKey J "edges"
  let es ← fromOpt "invalid edge list" (allFin (fun e => (readEdge h E[e]).toOption))
  let m ← natKey J "m"
  pure ⟨h,E.size,es,mark0,m⟩

def toJsonRow (r : SparseRow ℕ) : Json :=
  Json.mkObj [("terms",toJson r.terms),("rhs",toJson r.rhs)]

def toJsonMatrix (A : Numbered) : Json :=
  Json.mkObj [("width",toJson A.width),("rows",Json.arr (A.rows.toArray.map toJsonRow))]

def Input.systems (P : Input) : List Numbered := emitNumbered P.net P.m

def Input.export (P : Input) : Json :=
  Json.arr (P.systems.toArray.map toJsonMatrix)

structure Certificate where
  branch : ℕ
  values : List ℤ

def parseCertificate (J : Json) : Except String Certificate := do
  let n ← natKey J "branch"
  let values ← (← arrKey J "values").toList.mapM Json.getInt?
  pure ⟨n,values⟩

/-- Always rebuild the selected matrix from P; never trust a supplied matrix. -/
def Input.accept (P : Input) (M : Certificate) : Bool :=
  match P.systems[M.branch]? with
  | none => false
  | some A => check A M.values

theorem Input.checked_iff (P : Input) :
    (∃ M, P.accept M=true) ↔
    ∃ t≤P.m, ∃ ss, Legal P.net.Edge t ss ∧ ∀ v, Burned P.net.Edge t ss v := by
  rw [corridor_compact_iff P.net (.mark P.mark0),← emit_numbered_iff P.net P.m]
  constructor
  · rintro ⟨M,A⟩
    unfold Input.accept at A
    split at A
    · contradiction
    · rename_i sys S
      exact ⟨sys,List.mem_of_getElem? S,M.values,A⟩
  · rintro ⟨A,S,xs,X⟩
    obtain ⟨i,I⟩ := List.mem_iff_getElem?.mp S
    exact ⟨⟨i,xs⟩,by simp [Input.accept, Input.systems, I, X]⟩

def parseInputText (text : String) : Except String Input := Json.parse text >>= parseInput

def parseCertText (text : String) : Except String Certificate := Json.parse text >>= parseCertificate

def acceptsText (graph model : String) : Bool :=
  match parseInputText graph,parseCertText model with
  | .ok P,.ok M => P.accept M
  | _,_ => false

theorem checked_text_sound (graph model : String) (H : acceptsText graph model=true) :
    ∃ P, parseInputText graph=.ok P ∧
      (∀ z, ¬P.net.Edge z z) ∧
      ∃ t≤P.m, ∃ ss, Legal P.net.Edge t ss ∧ ∀ v, Burned P.net.Edge t ss v := by
  unfold acceptsText at H
  split at H
  · rename_i P M E _
    exact ⟨P,E,graphOf_simple P.es,P.checked_iff.mp ⟨M,H⟩⟩
  · contradiction

theorem original_numbered_iff {V : Type*} [Fintype V]
    (E : V → V → Prop) (sym : Std.Symm E) (ir : ∀ v, ¬E v v) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      (∀ a b, C.Edge a b ↔ E (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal E t history ∧ ∀ v, Burned E t history v) ↔
        ∃ A∈emitNumbered C m, ∃ xs, check A xs=true := by
  obtain ⟨h,c,C,iso,S,T⟩ := every_finite_simple_compact_iff E sym ir
  exact ⟨h,c,C,iso,S,fun m => (T m).trans (emit_numbered_iff C m).symm⟩

#print axioms Input.checked_iff
#print axioms checked_text_sound
#print axioms original_numbered_iff
end BurningVerified.Symbolic.Compact.IO
