import HistoryIO
import CompactIO

namespace BurningVerified.HistoryIO
open Lean Corridors
abbrev GraphInput := BurningVerified.Symbolic.Compact.IO.Input

def checkWire (P : GraphInput) (limit : ℕ) (J : Json) : Bool :=
  if limit<P.net.numberVertices then false
  else match readSeq P.net J with
    | .error _ => false
    | .ok seq => P.net.checkHistory P.m seq

theorem checkWire_exact (P : GraphInput) (limit : ℕ) (J : Json) :
    checkWire P limit J=true ↔
      P.net.numberVertices≤limit ∧ ∃ seq, readSeq P.net J=.ok seq ∧
        seq.length≤P.m ∧ Legal P.net.Edge seq.length (HistoryEngine.stamp 0 [] seq) ∧
          ∀ v, Burned P.net.Edge seq.length (HistoryEngine.stamp 0 [] seq) v := by
  by_cases L : limit<P.net.numberVertices
  · have M : ¬P.net.numberVertices≤limit := by omega
    simp [checkWire,L,M]
  · have M : P.net.numberVertices≤limit := by omega
    cases R : readSeq P.net J with
    | error msg => simp [checkWire,L,R]
    | ok seq => simp [checkWire,L,M,R,P.net.checkHistory_iff]

def checkText (graph hist : String) (limit : ℕ) : Bool :=
  match Symbolic.Compact.IO.parseInputText graph,Json.parse hist with
  | .ok P,.ok J => checkWire P limit J
  | _,_ => false

theorem checkText_sound (graph hist : String) (limit : ℕ) (H : checkText graph hist limit=true) :
    ∃ P J seq, Symbolic.Compact.IO.parseInputText graph=.ok P ∧
      Json.parse hist=.ok J ∧ readSeq P.net J=.ok seq ∧ seq.length≤P.m ∧
      Legal P.net.Edge seq.length (HistoryEngine.stamp 0 [] seq) ∧
        ∀ v, Burned P.net.Edge seq.length (HistoryEngine.stamp 0 [] seq) v := by
  unfold checkText at H
  split at H
  · rename_i P J RP RJ
    obtain ⟨_,seq,R,A⟩ := (checkWire_exact P limit J).mp H
    exact ⟨P,J,seq,RP,RJ,R,A⟩
  · contradiction

#print axioms checkText_sound
end BurningVerified.HistoryIO
