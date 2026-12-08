import ThinRunIO

namespace BurningVerified.Symbolic.Thin
open Corridors HistoryIO Lean ReplayJson BurningOrdinary.Batch

theorem prepared_centers_interior (P : GraphInput) (M : ModelCert) (Q : RunModelPlan P)
    (E : prepareRunModel P M=.ok Q) :
    ∀ s∈Q.sources, P.net.InteriorHome s.home := by
  unfold prepareRunModel at E
  split at E
  · contradiction
  · rename_i D K
    split at E
    · contradiction
    · obtain rfl := Except.ok.inj E
      intro s S
      let J := decode_valid P.net K
      obtain ⟨i,rfl⟩ := (decodedSources_mem P.net D.2 J.2 s).mp S
      have OK := (positions_nat P.net J.2.1.1).2.2.2.1
      exact homeAt_interior P.net _ OK i

def strictHome {P : GraphInput} (a : P.net.Home) : Bool :=
  match a with
  | .mark _ => true
  | .inside _ x _ => decide (0<x)

theorem strictHome_exact {P : GraphInput} (a : P.net.Home) :
    strictHome (P:=P) a=true ↔ P.net.InteriorHome a := by
  cases a <;> simp [strictHome,InteriorHome]

def shortEmpty {P : GraphInput} (Q : RunModelPlan P) : Bool :=
  (List.finRange P.c).all fun e => if P.net.len e≤1 then (Q.rows e).isEmpty else true

theorem shortEmpty_exact {P : GraphInput} (Q : RunModelPlan P) :
    shortEmpty Q=true ↔ ∀ e,P.net.len e≤1 → Q.rows e=[] := by
  simp only [shortEmpty,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro H e E
    simpa [E,List.isEmpty_iff] using H e
  · intro H e
    by_cases E : P.net.len e≤1
    · simp [E,H e E]
    · simp [E]

/-- Independent verifier: no matrix, no branch id, and no interval expansion.
    Also require the metadata and canonical shape emitted by the thin path. -/
def verifyThinRunDoc (P : GraphInput) (j : Json) : Except String (RunModelPlan P) := do
  let n ← natKey j "vertices"
  if n≠P.net.numberVertices then throw "certificate vertex count does not match graph input"
  let Q ← verifyRunDoc P j
  if !(Q.sources.all (fun s => strictHome s.home)) then throw "noncanonical special center"
  if !shortEmpty Q then throw "ordinary intervals on a corridor without interior vertices"
  pure Q

theorem verifyThinRunDoc_sound (P : GraphInput) (j : Json) (Q : RunModelPlan P)
    (H : verifyThinRunDoc P j=.ok Q) :
    HistoryEngine.coversBudget P.net.Edge P.m Q.plan ∧
      natKey j "vertices"=.ok P.net.numberVertices ∧
      (∀ s∈Q.sources,P.net.InteriorHome s.home) ∧
      (∀ e,P.net.len e≤1 → Q.rows e=[]) := by
  refine ⟨Q.covers,?_⟩
  unfold verifyThinRunDoc at H
  cases V : natKey j "vertices" with
  | error e => simp [V,Bind.bind,Except.bind] at H
  | ok n =>
    by_cases E : n=P.net.numberVertices
    · cases A : verifyRunDoc P j with
      | error a => simp [V,E,A,Bind.bind,Except.bind] at H
      | ok W =>
        by_cases B : W.sources.all (fun s => strictHome s.home)=true
        · by_cases C : shortEmpty W=true
          · simp [V,E,A,B,C,Bind.bind,Except.bind,Pure.pure,Except.pure] at H
            subst Q
            exact ⟨by simp [E],fun s S => (strictHome_exact s.home).mp ((List.all_eq_true.mp B) s S),
              (shortEmpty_exact W).mp C⟩
          · simp [V,E,A,B,C,Bind.bind,Except.bind] at H
        · simp [V,E,A,B,Bind.bind,Except.bind] at H
    · simp [V,E,Bind.bind,Except.bind] at H

theorem prepared_verified (P : GraphInput) (M : ModelCert) (Q : RunModelPlan P)
    (E : prepareRunModel P M=.ok Q) : verifyThinRunDoc P (writeRunDoc Q)=.ok Q := by
  have V : natKey (writeRunDoc Q) "vertices"=.ok P.net.numberVertices := rfl
  have A : Q.sources.all (fun s => strictHome s.home)=true := List.all_eq_true.mpr (fun s H =>
    (strictHome_exact s.home).mpr (prepared_centers_interior P M Q E s H))
  have B : shortEmpty Q=true := (shortEmpty_exact Q).mpr (prepared_short_empty P M Q E)
  simp [verifyThinRunDoc,V,prepared_wire_replays P M Q E,A,B,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- A separately checkable wire certificate exists exactly for positive
    burning instances of the compressed input. -/
theorem thinRunDoc_iff (P : GraphInput) :
    (∃ j Q,verifyThinRunDoc P j=.ok Q) ↔
    ∃ t≤P.m, ∃ ss, Legal P.net.Edge t ss ∧ ∀ v, Burned P.net.Edge t ss v := by
  constructor
  · rintro ⟨_,Q,_⟩
    exact legal_of_cover Q.plan Q.covers
  · intro H
    obtain ⟨M,Q,E⟩ := (recoverPlan_iff_burnable P).mpr H
    exact ⟨writeRunDoc Q,Q,prepared_verified P M Q E⟩

#print axioms prepared_centers_interior
#print axioms verifyThinRunDoc_sound
#print axioms prepared_verified
#print axioms thinRunDoc_iff
end BurningVerified.Symbolic.Thin
