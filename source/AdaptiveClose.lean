import TightScore
import DimShape
set_option maxHeartbeats 2200000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

theorem producer_is_close (A : Numbered) (p : Proof) (H : completeProducer A=some p) :
    ∃ js,p=.close js := by
  obtain ⟨o,_,E⟩ := Option.map_eq_some_iff.mp H
  exact ⟨o.use,E.symm⟩

theorem zero_window_three_nodes {n : ℕ} (solve : Numbered→Option Proof)
    (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ) (p : Proof)
    (H : windowWith solve a base lo 0=some p) :
    (proofShape p).nodes=3 ∧ (proofShape p).leaves=2 := by
  unfold windowWith at H
  cases L : completeProducer ⟨n+1,low (denseTerms a) (lo-1)::base⟩ with
  | none => simp [L] at H
  | some l =>
    cases U : completeProducer ⟨n+1,windowEnd a base lo 0⟩ with
    | none => simp [L,U] at H
    | some u =>
      have H' : compileWindow a base lo [] l u=some p := by simpa [L,U,windowChildren] using H
      obtain ⟨E,F⟩ := compileWindow_counts a base lo [] l u p H'
      obtain ⟨ls,rfl⟩ := producer_is_close _ _ L
      obtain ⟨us,rfl⟩ := producer_is_close _ _ U
      exact ⟨by simpa [proofShape,Shape.nodes,nodeSum,padTotal] using E,
        by simpa [proofShape,Shape.leaves,leafSum] using F⟩

theorem adaptive_window_of_proof {n : ℕ} (base : List Row)
    (W : wellScoped (n+1) base) (F : RationalFeasible base)
    (l u : ℚ) (L : (normalBand base (adaptive n base)).lower=some l)
    (U : (normalBand base (adaptive n base)).upper=some u)
    (p : Proof) (H : adaptiveProof ⟨n+1,base⟩=some p) :
    windowWith (fun c=>proveDim adaptive n c.rows) (adaptive n base) base (ceilR l)
      (windowCount (ceilR l) u.floor)=some p := by
  let a := adaptive n base
  let D := normalBand base a
  have N : D.empty=false := normalBand_nonempty a base W F
  have J : D.finiteLevels=some (ceilR l,u.floor) :=
    (D.finiteLevels_spec _ _).mpr ⟨l,u,L,U,rfl,rfl⟩
  change exactBandProof (fun c=>proveDim adaptive n c.rows) a base=some p at H
  have A : scopeCheck (n+1) base=true := (scoped_exact _ _).mpr W
  have P : divisor a=1 := adaptive_primitive n base
  change (directionBand ⟨n+1,base⟩ (denseTerms a)).empty=false at N
  change (directionBand ⟨n+1,base⟩ (denseTerms a)).finiteLevels=some (ceilR l,u.floor) at J
  simpa [exactBandProof,A,P,N,J] using H

theorem adaptive_proof_fractional_three {n : ℕ} (base : List Row)
    (W : wellScoped (n+1) base) (F : RationalFeasible base) (G : BoundedRelaxation ⟨n+1,base⟩)
    (H : ∃ a∈firstAxis n base::candidates n base, ∃ q : ℚ,
      (∀ k : ℤ,(k:ℚ)≠q) ∧ ∀ v,System v base → lin v (denseTerms a)=q) :
    ∃ p, adaptiveProof ⟨n+1,base⟩=some p ∧ checkNumbered ⟨n+1,base⟩ p=true ∧
      (proofShape p).nodes=3 ∧ (proofShape p).leaves=2 := by
  have I : ¬∃ xs,check ⟨n+1,base⟩ xs=true := by
    rintro ⟨xs,X⟩
    obtain ⟨a,_,q,Q,T⟩ := H
    have J := T _ (check_rational_model ⟨n+1,base⟩ xs X)
    rw [lin_int] at J
    exact Q _ J
  obtain ⟨p,P⟩ := (adaptiveProof_exact _ W G).mpr I
  obtain ⟨l,u,L,U,Z⟩ := adaptive_fractional_zero base W F G H
  have J := adaptive_window_of_proof base W F l u L U p P
  rw [Z] at J
  exact ⟨p,P,adaptiveProof_sound _ _ P,zero_window_three_nodes _ _ _ _ _ J⟩

#print axioms adaptive_proof_fractional_three
end BurningVerified.Symbolic.Refute.Transport
