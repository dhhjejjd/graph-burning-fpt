import FastMatrixStream

namespace BurningVerified.Symbolic.FastMatrix
open HistoryIO FastRecovery Corridors

def endpointNeighbours (P : GraphInput) (e : Fin P.c) : List P.net.Home :=
  if H : 1<P.net.len e then
    [.inside e 1 H,.inside e (P.net.len e-1) (by omega)]
  else []

def seedHomes (P : GraphInput) : List P.net.Home :=
  ((List.finRange P.h).map Home.mark) ++ ((List.finRange P.c).flatMap (endpointNeighbours P))

/-- Only a positive shortcut. It tries the largest special radius, optionally
    with a radius-zero ball at a marker. Any failed attempt is inconclusive. -/
def seedSources (P : GraphInput) : List (List P.net.Source) :=
  ((seedHomes P).flatMap fun a =>
    let first : P.net.Source := ⟨P.m-1,a⟩
    let one := [first]
    one :: (if 1<P.m then (List.finRange P.h).map (fun j => [first,⟨0,.mark j⟩]) else [])).take 64

def trySeedList (P : GraphInput) :
    List (List P.net.Source) → Option (List P.net.Source × RunModelPlan P)
  | [] => none
  | a::as =>
    match prepareFast P a with
    | .ok W => some (a,W)
    | .error _ => trySeedList P as

def trySeed (P : GraphInput) : Option (List P.net.Source × RunModelPlan P) :=
  trySeedList P (seedSources P)

theorem trySeedList_ok (P : GraphInput) (ss : List (List P.net.Source))
    (a : List P.net.Source) (W : RunModelPlan P) (H : trySeedList P ss=some (a,W)) :
    prepareFast P a=.ok W := by
  induction ss with
  | nil => contradiction
  | cons b bs ih =>
    cases E : prepareFast P b with
    | error e => exact ih (by simpa [trySeedList,E] using H)
    | ok X =>
      simp only [trySeedList,E,Option.some.injEq,Prod.mk.injEq] at H
      obtain ⟨rfl,rfl⟩ := H
      exact E

theorem trySeed_ok (P : GraphInput) (a : List P.net.Source) (W : RunModelPlan P)
    (H : trySeed P=some (a,W)) : prepareFast P a=.ok W :=
  trySeedList_ok P _ a W H

#print axioms trySeed_ok
end BurningVerified.Symbolic.FastMatrix
