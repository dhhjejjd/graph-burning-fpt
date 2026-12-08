import ChartWindow
set_option maxHeartbeats 3100000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

def chartChildren {n : ℕ} (base : List Row) (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ) :
    List Numbered :=
  let b := primitiveNormal a
  let l := ceilR (chartRange C b).1
  windowChildren b base l (windowCount l (chartRange C b).2.floor)

def chartCompile {n : ℕ} (solve : Numbered→Option Proof) (base : List Row)
    (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ) (T : ℕ) : Option Proof :=
  if checkSimplexBox base C && checkAuxDirection C a T then
    let b := primitiveNormal a
    let l := ceilR (chartRange C b).1
    windowWith solve b base l (windowCount l (chartRange C b).2.floor)
  else none

theorem chartCompile_sound {n : ℕ} (solve : Numbered→Option Proof) (base : List Row)
    (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ) (T : ℕ) (p : Proof)
    (E : chartCompile solve base C a T=some p) : checkNumbered ⟨n+1,base⟩ p=true := by
  unfold chartCompile at E
  split at E
  · rename_i H
    have W := (Bool.and_eq_true_iff.mp H).1
    simp only [checkSimplexBox,Bool.and_eq_true] at W
    exact windowWith_sound _ _ _ _ _ p ((scoped_exact _ _).mp W.1.1.1) E
  · contradiction

theorem chartChildren_count {n : ℕ} (base : List Row)
    (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ) (T : ℕ) (H : checkAuxDirection C a T=true) :
    (chartChildren base C a).length≤4*(n+1)*T+1 := by
  unfold chartChildren
  dsimp only
  rw [children_length]
  exact chartRange_count C a T H

theorem chartCompile_total {n : ℕ} (solve : Numbered→Option Proof) (base : List Row)
    (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ) (T : ℕ)
    (S : checkSimplexBox base C=true) (D : checkAuxDirection C a T=true)
    (K : ∀ c∈chartChildren base C a,∃ p,solve c=some p ∧ checkNumbered c p=true) :
    ∃ p,chartCompile solve base C a T=some p ∧ checkNumbered ⟨n+1,base⟩ p=true := by
  let b := primitiveNormal a
  let l := (chartRange C b).1
  let u := (chartRange C b).2
  have S' := S
  simp only [checkSimplexBox,Bool.and_eq_true] at S'
  have W := (scoped_exact _ _).mp S'.1.1.1
  have A := (checkAuxDirection_sound C a T D).1
  have G : l≤u := by
    unfold l u chartRange
    dsimp only
    linarith only [projectionRadius_nonneg C b]
  obtain ⟨L,U⟩ := interval_tails b base l u G (chartRange_covers _ _ _ S'.1.1.2)
  obtain ⟨p,P,Q⟩ := windowWith_total solve b base _ _ W A L U K
  exact ⟨p,by simpa [chartCompile,S,D,b,l,u] using P,Q⟩

#print axioms chartCompile_total
#print axioms chartCompile_sound
#print axioms chartChildren_count
end BurningVerified.Symbolic.Refute.Transport
