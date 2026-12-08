import AutoBandWindow
set_option maxHeartbeats 2100000
namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice
open Fourier

def autoBand {n : ℕ} (solve : Numbered→Option Proof) (a : Fin (n+1)→ℤ)
    (base : List Row) (cap : ℕ) : Option Proof :=
  if scopeCheck (n+1) base && decide (divisor a=1) then
    let B := directionBand ⟨n+1,base⟩ (denseTerms a)
    if B.empty then completeProducer ⟨n+1,base⟩
    else match B.finiteLevels with
      | none => none
      | some (lo,hi) =>
        let size := windowCount lo hi
        if size≤cap then windowWith solve a base lo size else none
  else none

theorem autoBand_sound {n : ℕ} (solve : Numbered→Option Proof) (a : Fin (n+1)→ℤ)
    (base : List Row) (cap : ℕ) (p : Proof)
    (H : autoBand solve a base cap=some p) : checkNumbered ⟨n+1,base⟩ p=true := by
  unfold autoBand at H
  split at H
  · rename_i G
    simp only [Bool.and_eq_true] at G
    have W := (scoped_exact _ _).mp G.1
    dsimp only at H
    split at H
    · exact completeProducer_sound _ W _ H
    · split at H
      · contradiction
      · split at H
        · exact windowWith_sound _ _ _ _ _ _ W H
        · contradiction
  · contradiction

theorem autoBand_rational_no {n : ℕ} (solve : Numbered→Option Proof) (a : Fin (n+1)→ℤ)
    (base : List Row) (cap : ℕ) (W : wellScoped (n+1) base) (P : divisor a=1)
    (H : ¬RationalFeasible base) :
    ∃ p,autoBand solve a base cap=some p ∧ checkNumbered ⟨n+1,base⟩ p=true := by
  have E : (directionBand ⟨n+1,base⟩ (denseTerms a)).empty=true := by
    apply (RationalBand.empty_exact _).mpr
    rintro ⟨x,X⟩
    obtain ⟨v,V,_⟩ := (directionBand_exact _ _ W (dense_scope a) x).mp X
    exact H ⟨v,V⟩
  obtain ⟨p,R⟩ := (completeProducer_exact ⟨n+1,base⟩ W).mpr H
  exact ⟨p,by simp [autoBand,(scoped_exact _ _).mpr W,P,E,R],
    completeProducer_sound _ W _ R⟩

theorem autoBand_finite_success {n : ℕ} (solve : Numbered→Option Proof)
    (a : Fin (n+1)→ℤ) (base : List Row) (cap : ℕ)
    (W : wellScoped (n+1) base) (P : divisor a=1)
    (F : (directionBand ⟨n+1,base⟩ (denseTerms a)).empty=false) (lo hi : ℤ)
    (E : (directionBand ⟨n+1,base⟩ (denseTerms a)).finiteLevels=some (lo,hi))
    (C : windowCount lo hi≤cap)
    (S : ∀ c∈windowChildren a base lo (windowCount lo hi),
      ∃ p,solve c=some p ∧ checkNumbered c p=true) :
    ∃ p,autoBand solve a base cap=some p ∧ checkNumbered ⟨n+1,base⟩ p=true := by
  have K := (directionBand ⟨n+1,base⟩ (denseTerms a)).gap_count lo hi E F
  obtain ⟨L,U⟩ := band_tails a base lo hi W (by omega) E
  obtain ⟨p,R,Q⟩ := windowWith_total solve a base lo _ W P L U S
  exact ⟨p,by simp [autoBand,(scoped_exact _ _).mpr W,P,F,E,C,R],Q⟩

theorem autoBand_no_integer_level {n : ℕ} (solve : Numbered→Option Proof)
    (a : Fin (n+1)→ℤ) (base : List Row) (cap : ℕ)
    (W : wellScoped (n+1) base) (P : divisor a=1)
    (F : (directionBand ⟨n+1,base⟩ (denseTerms a)).empty=false) (lo hi : ℤ)
    (E : (directionBand ⟨n+1,base⟩ (denseTerms a)).finiteLevels=some (lo,hi))
    (D : hi<lo) : ∃ p,autoBand solve a base cap=some p ∧
      checkNumbered ⟨n+1,base⟩ p=true := by
  have Z : windowCount lo hi=0 := by
    unfold windowCount
    omega
  apply autoBand_finite_success solve a base cap W P F lo hi E
  · simp [Z]
  · simp [Z,windowChildren]

def narrowProof {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (cap : ℕ) : Option Proof :=
  autoBand (certifiedWithCuts 192) a base cap

theorem narrowProof_sound {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (cap : ℕ)
    (p : Proof) (E : narrowProof a base cap=some p) :
    checkNumbered ⟨n+1,base⟩ p=true :=
  autoBand_sound _ _ _ _ _ E

#print axioms autoBand_sound
#print axioms autoBand_finite_success
#print axioms autoBand_no_integer_level
end BurningVerified.Symbolic.Refute.Transport
