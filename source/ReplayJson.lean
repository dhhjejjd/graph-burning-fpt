import ReplayCheck
import Lean.Data.Json

namespace BurningVerified.ReplayJson
open Lean Corridors

def fromOpt {A : Type _} (failure : String) : Option A → Except String A
  | none => .error failure
  | some a => .ok a

def arrayAt (A : Array Json) (i : Nat) : Except String Json :=
  fromOpt ("missing array position " ++ toString i) A[i]?

def natAt (A : Array Json) (i : Nat) : Except String Nat := do
  (← arrayAt A i).getNat?

def natKey (J : Json) (k : String) : Except String Nat := do
  (← J.getObjVal? k).getNat?

def arrKey (J : Json) (k : String) : Except String (Array Json) := do
  (← J.getObjVal? k).getArr?

structure EdgeSpec (h : Nat) where
  a : Fin h
  b : Fin h
  n : Nat
  pos : 0<n
  direct_no_loop : n=1 → a≠b

def readEdge (h : Nat) (J : Json) : Except String (EdgeSpec h) := do
  let a ← J.getArr?
  if a.size != 3 then throw "edge needs exactly 3 fields"
  let i ← natAt a 0
  let j ← natAt a 1
  let n ← natAt a 2
  if I : i<h then
    if J : j<h then
      if N : 0<n then
        if K : n=1 → (⟨i,I⟩ : Fin h)≠⟨j,J⟩ then
          pure ⟨⟨i,I⟩,⟨j,J⟩,n,N,K⟩
        else throw "length-one self edge"
      else throw "zero-length corridor"
    else throw "bad right endpoint"
  else throw "bad left endpoint"

def graphOf {h c : Nat} (es : Fin c → EdgeSpec h) : Corridors (Fin h) (Fin c) :=
  ⟨fun e => (es e).a,fun e => (es e).b,fun e => (es e).n,fun e => (es e).pos⟩

theorem graphOf_simple {h c : Nat} (es : Fin c → EdgeSpec h) (v : (graphOf es).Vertex) :
    ¬ (graphOf es).Edge v v :=
  (graphOf es).edgeIrrefl (fun e => (es e).direct_no_loop) v

structure Problem where
  h : Nat
  c : Nat
  es : Fin c → EdgeSpec h
  mark0 : Fin h
  m : Nat
  ss : List (Source (graphOf es))
  blocks : List (Chunk (Fin c))

def readSource {h c : Nat} (G : Corridors (Fin h) (Fin c)) (m : Nat)
    (long : List (Fin c)) (r k x : Nat) : Except String (Source G) := do
  if r>=m then throw "special radius out of range"
  if H : k<h then
    if x=0 then pure ⟨r,Home.mark ⟨k,H⟩⟩ else throw "marker coordinate must be zero"
  else
    let e ← fromOpt "bad special home corridor" long[k-h]?
    if X : x<G.len e then
      if x=0 then throw "internal coordinate must be positive"
      else pure ⟨r,Home.inside e x X⟩
    else throw "internal coordinate too large"

def readBlock {c : Nat} (long : List (Fin c)) (J : Json) : Except String (Chunk (Fin c)) := do
  let A ← J.getArr?
  if A.size != 5 then throw "block needs exactly 5 fields"
  let a ← natAt A 0
  let b ← natAt A 1
  let k ← natAt A 2
  let s ← natAt A 3
  let e ← fromOpt "bad block corridor" long[k]?
  let tail ← arrayAt A 4
  let n ← match tail with
    | .null => pure none
    | J => some <$> J.getNat?
  pure ⟨e,a,b,s,n⟩

/-- Read the original compact-cover JSON, not a translator's new graph.
    Only coverage-relevant fields are used. The solver metadata is untrusted. -/
def parseProblem (J : Json) : Except String Problem := do
  let h ← natKey J "h"
  let mark0 : Fin h ← if H : 0<h then pure ⟨0,H⟩ else throw "no markers"
  let E ← arrKey J "edges"
  let es ← fromOpt "invalid edge list" (allFin (fun e => (readEdge h E[e]).toOption))
  let G := graphOf es
  let long := (List.finRange E.size).filter (fun e => decide (1<G.len e))
  let m ← natKey J "m"
  let B ← J.getObjVal? "branch"
  let homes ← (← arrKey B "homes").toList.mapM Json.getNat?
  let rr ← (← arrKey J "radii").toList.mapM Json.getNat?
  let xx ← (← arrKey J "positions").toList.mapM Json.getNat?
  if homes.length != rr.length || homes.length != xx.length then throw "special arrays differ"
  let ss ← (rr.zip (homes.zip xx)).mapM (fun (r,k,x) => readSource G m long r k x)
  let blocks ← (← arrKey J "blocks").toList.mapM (readBlock long)
  pure ⟨h,E.size,es,mark0,m,ss,blocks⟩

def Problem.accept (P : Problem) : Bool :=
  (ReplayInput.verify (graphOf P.es) P.m P.ss P.blocks).isSome

theorem Problem.accept_sound (P : Problem) (H : P.accept=true) :
    ∃ t≤P.m, ∃ s, Legal (graphOf P.es).Edge t s ∧
      ∀ v, Burned (graphOf P.es).Edge t s v :=
  ReplayInput.verified (graphOf P.es) P.m P.ss P.blocks (.inl P.mark0) H

theorem parsed_accept_sound (J : Json) (P : Problem)
    (parse : parseProblem J = .ok P) (H : P.accept=true) :
    (∀ v, ¬ (graphOf P.es).Edge v v) ∧
      ∃ t≤P.m, ∃ s, Legal (graphOf P.es).Edge t s ∧
      ∀ v, Burned (graphOf P.es).Edge t s v :=
  ⟨graphOf_simple P.es,P.accept_sound H⟩

def acceptsText (text : String) : Bool :=
  match Json.parse text >>= parseProblem with
  | .error _ => false
  | .ok P => P.accept

theorem accepted_text (text : String) (H : acceptsText text=true) :
    ∃ P : Problem, (Json.parse text >>= parseProblem)=.ok P ∧
      (∀ v, ¬ (graphOf P.es).Edge v v) ∧
      ∃ t≤P.m, ∃ s, Legal (graphOf P.es).Edge t s ∧
        ∀ v, Burned (graphOf P.es).Edge t s v := by
  unfold acceptsText at H
  split at H
  · contradiction
  · rename_i P E
    exact ⟨P,E,graphOf_simple P.es,P.accept_sound H⟩

#print axioms accepted_text
#print axioms parsed_accept_sound
end BurningVerified.ReplayJson
