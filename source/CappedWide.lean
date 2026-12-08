import FuelThreshold
import WideAdaptive

namespace BurningVerified.Named
open Lean Volume

inductive CappedRoute where
  | skipped
  | feasible
  | refuted
  | abstained
  deriving DecidableEq

def CappedRoute.label : CappedRoute → String
  | .skipped => "skipped"
  | .feasible => "feasible"
  | .refuted => "refuted"
  | .abstained => "unknown-used-adaptive"

structure CappedSeed where
  start : AdaptiveStart
  route : CappedRoute
  seedNodes : ℕ

/-- On unknown use the default three-round strategy, never install the
    four-round negative witness. Initial graph-bound names are reused on a
    conclusive negative; positive names are returned by the limited search. -/
def chooseCappedSeed (A : RawInput) (fuel : ℕ) : CappedSeed :=
  if 4<A.names.size then
    let P := A.limitedNames 4 fuel none
    let n := fuel-P.remaining
    match P.answer with
    | none => ⟨adaptiveStart A,.abstained,n⟩
    | some none =>
      let init := AdaptiveUpper.names ((directIndices A).map (fun i => A.names[i]))
      ⟨⟨5,A.names.size,init,.four,1⟩,.refuted,n⟩
    | some (some xs) => ⟨⟨0,4,.names xs,.tiny,1⟩,.feasible,n⟩
  else ⟨wideStart A,.skipped,0⟩

theorem chooseCappedSeed_reference (A : RawInput) (fuel : ℕ) :
    let C := chooseCappedSeed A fuel
    C.start = if C.route=.abstained then adaptiveStart A else wideStart A := by
  unfold chooseCappedSeed
  by_cases S : 4<A.names.size
  · simp only [if_pos S]
    cases E : (A.limitedNames 4 fuel none).answer with
    | none => rfl
    | some q =>
      have R : A.solvePruned 4=q :=
        (A.solvePruned_eq 4).trans ((A.limitedNames_valid 4 fuel none).2 q E).symm
      cases q <;> simp [wideStart,S,R]
  · simp [S]

theorem chooseCappedSeed_bound (A : RawInput) (fuel : ℕ) :
    (chooseCappedSeed A fuel).seedNodes≤fuel := by
  unfold chooseCappedSeed
  by_cases N : 4<A.names.size
  · simp only [if_pos N]
    cases X : (A.limitedNames 4 fuel none).answer with
    | none => exact Nat.sub_le _ _
    | some q => cases q <;> exact Nat.sub_le _ _
  · simp [N]

theorem chooseCappedSeed_abstains_iff (A : RawInput) (fuel : ℕ) :
    (chooseCappedSeed A fuel).route=.abstained ↔
      4<A.names.size ∧ fuel<(A.prunedMeter 4 none).2 := by
  unfold chooseCappedSeed
  by_cases N : 4<A.names.size
  · simp only [if_pos N,true_and]
    have B := A.limitedNames_threshold 4 fuel none
    cases D : (A.limitedNames 4 fuel none).answer with
    | none =>
      simp only [D,Option.isSome_none,Bool.false_eq_true,false_iff] at B
      simp [N,Nat.lt_of_not_ge B]
    | some q =>
      have T : (A.prunedMeter 4 none).2≤fuel := B.mp (by simp [D])
      cases q <;> simp [D,not_lt_of_ge T]
  · simp [N]

def optimizeFromStart (A : RawInput) (t : AdaptiveStart) : Except String AdaptiveResult :=
  if H : 0<A.names.size then
    let R := adaptiveBisect A H t.lo t.hi t.upper t.lower
    (R.upper.reify A H R.rounds).map fun xs =>
      ⟨⟨R.rounds,xs,R.lower⟩,R.probes+t.probes,R.hardCalls⟩
  else .ok ⟨⟨0,[],.tiny⟩,0,0⟩

theorem optimizeFromStart_adaptive (A : RawInput) :
    optimizeFromStart A (adaptiveStart A)=optimizeAdaptive A := rfl

theorem optimizeFromStart_wide (A : RawInput) :
    optimizeFromStart A (wideStart A)=optimizeWide A := rfl

structure CappedResult where
  result : AdaptiveResult
  route : CappedRoute
  seedNodes : ℕ

def optimizeCapped (A : RawInput) (fuel : ℕ) : Except String CappedResult :=
  let C := chooseCappedSeed A fuel
  (optimizeFromStart A C.start).map fun R => ⟨R,C.route,C.seedNodes⟩

theorem optimizeCapped_certified (A : RawInput) (fuel : ℕ) :
    ∃ C W, optimizeCapped A fuel=.ok C ∧ checkAdaptive A C.result.certificate=.ok W ∧
      C.result.certificate.rounds=A.burningNumber ∧ C.seedNodes≤fuel ∧
      (C.route=.abstained → optimizeAdaptive A=.ok C.result) ∧
      (C.route≠.abstained → optimizeWide A=.ok C.result) := by
  let t := chooseCappedSeed A fuel
  have R := chooseCappedSeed_reference A fuel
  have N := chooseCappedSeed_bound A fuel
  change t.start=(if t.route=.abstained then adaptiveStart A else wideStart A) at R
  by_cases B : t.route=.abstained
  · have P : t.start=adaptiveStart A := R.trans (if_pos B)
    obtain ⟨D,W,E,V,K,_,_,_⟩ := optimizeAdaptive_certified A
    refine ⟨⟨D,t.route,t.seedNodes⟩,W,?_,V,K,N,fun _ => E,?_⟩
    · change (optimizeFromStart A t.start).map _=.ok _
      rw [P,optimizeFromStart_adaptive,E]
      rfl
    · intro L
      exact (L B).elim
  · have P : t.start=wideStart A := R.trans (if_neg B)
    obtain ⟨D,W,E,V,K,_,_,_⟩ := optimizeWide_certified A
    refine ⟨⟨D,t.route,t.seedNodes⟩,W,?_,V,K,N,?_,fun _ => E⟩
    · change (optimizeFromStart A t.start).map _=.ok _
      rw [P,optimizeFromStart_wide,E]
      rfl
    · intro L
      exact (B L).elim

def optimizeCappedJson (A : RawInput) (fuel : ℕ) : Except String Json :=
  (optimizeCapped A fuel).map (fun C => writeAdaptive C.result.certificate)

theorem optimizeCappedJson_certified (A : RawInput) (fuel : ℕ) :
    ∃ J, ∃ (W : Sigma (CompactOptimalChecked A)),
      optimizeCappedJson A fuel=.ok J ∧ verify34 A J=.ok W ∧ W.1=A.burningNumber := by
  obtain ⟨C,W,E,V,N,_,_,_⟩ := optimizeCapped_certified A fuel
  have K : (writeAdaptive C.result.certificate).getObjVal? "kind"=.ok (.str "optimal-adaptive-names") := rfl
  exact ⟨writeAdaptive C.result.certificate,⟨C.result.certificate.rounds,W⟩,
    by simp [optimizeCappedJson,E,Except.map],
    by simp only [verify34,K,readAdaptive_write,V,Bind.bind,Except.bind,Pure.pure,Except.pure],N⟩

#print axioms chooseCappedSeed_reference
#print axioms chooseCappedSeed_abstains_iff
#print axioms optimizeCapped_certified
#print axioms optimizeCappedJson_certified
end BurningVerified.Named
