import LLLTransition3
import AffineSpatialSolver
set_option maxHeartbeats 4300000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport ReducedScan

theorem lllPropose_next (T : Tet) (n : ℕ) (s : Bool) (U : Basis3) :
    lllPropose T (n+1) s U =
      match lllStep T s U with
      | .inl v => some v
      | .inr (s',v) => lllPropose T n s' v := by
  cases s
  · let V := size₂ T U
    let m := metricOf T V
    let P := m.g₂ < (3/4-m.m₁₂^2)*m.g₁
    change (if P then lllPropose T n false (swap₁₂ V) else lllPropose T n true V) =
      (match ((if P then Sum.inr (false,swap₁₂ V) else Sum.inr (true,V)) :
          Basis3 ⊕ (Bool × Basis3)) with
        | .inl v => some v
        | .inr (b,v) => lllPropose T n b v)
    by_cases H : P <;> simp [H]
  · let V := size₃₁ T (size₃₂ T U)
    let m := metricOf T V
    let P := m.g₃ < (3/4-m.m₂₃^2)*m.g₂
    change (if P then lllPropose T n false (swap₂₃ V) else some V) =
      (match ((if P then Sum.inr (false,swap₂₃ V) else Sum.inl V) :
          Basis3 ⊕ (Bool × Basis3)) with
        | .inl v => some v
        | .inr (b,v) => lllPropose T n b v)
    by_cases H : P <;> simp [H]

theorem lll_total_of_rank (T : Tet) (D : T.det≠0) (fuel : ℕ)
    (second : Bool) (U : Basis3) (R : PhaseGood T second U) (Enough : phaseRank T second U<fuel) :
    ∃ V,lllPropose T fuel second U=some V ∧ V.Unimodular ∧ (metricOf T V).Reduced := by
  induction fuel generalizing second U with
  | zero => omega
  | succ n ih =>
    rw [lllPropose_next]
    have H := lll_step_valid T second U D R
    cases S : lllStep T second U with
    | inl V =>
      rw [S] at H
      exact ⟨V,rfl,H⟩
    | inr next =>
      obtain ⟨s,V⟩ := next
      rw [S] at H
      have ⟨G,K⟩ := H
      exact ih s V G (by omega)

def lllBudget (T : Tet) : ℕ := phaseRank T false identity3+1

theorem identity3_unimodular : identity3.Unimodular := Or.inl (by decide)

theorem certifiedBasis3 (T : Tet) (D : T.det≠0) :
    ∃ V,lllPropose T (lllBudget T) false identity3=some V ∧
      V.Unimodular ∧ (metricOf T V).Reduced :=
  lll_total_of_rank T D _ _ _ ⟨identity3_unimodular,by simp⟩ (Nat.lt_succ_self _)

def recommendedFuel (base : List Row) : ℕ := lllBudget (bestTet (vertices (base.map rowData)))

theorem recommendedFuel_suffices (base : List Row)
    (H : 0<(bestTet (vertices (base.map rowData))).score) :
    ReductionReady (recommendedFuel base) base :=
  certifiedBasis3 _ (abs_pos.mp H)

/-- No flatness theorem, external lattice algorithm, or supplied frame is
    a premise of this runnable three-column solver. -/
def elementaryNative (base : List Row) : Option Planar.Answer :=
  elementaryAll3 (recommendedFuel base) base

theorem elementaryNative_total (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) :
    ∃ r,elementaryNative base=some r ∧ SliceOkay ⟨3,base⟩ 1322 2643 r :=
  elementaryAll3_total (recommendedFuel base) base W B (recommendedFuel_suffices base)

theorem elementaryNative_checked (base : List Row) (r : Planar.Answer)
    (H : elementaryNative base=some r) : SliceOkay ⟨3,base⟩ 1322 2643 r :=
  elementaryAll3_checked _ _ _ H

#print axioms lll_total_of_rank
#print axioms elementaryNative_total
end BurningVerified.Symbolic.Refute.Spatial
