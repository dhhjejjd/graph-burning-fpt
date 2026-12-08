import SliceWindow
import FourierWitness

namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice

/-- Width- and direction-bounded driver. The unbounded search for useful
    directions/intervals and purely integer child proofs is not assumed. -/
def autoWindow {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ) (size : ℕ) :
    Option Proof := do
  if scopeCheck (n+1) base && decide (divisor a=1) then
    let p ← Fourier.completeProducer ⟨n+1,low (denseTerms a) (lo-1)::base⟩
    let q ← Fourier.completeProducer ⟨n+1,windowEnd a base lo size⟩
    let ps ← (windowChildren a base lo size).mapM (Fourier.certifiedWithCuts 192)
    compileWindow a base lo ps p q
  else none

theorem autoWindow_sound {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (size : ℕ) (q : Proof) (E : autoWindow a base lo size=some q) :
    checkNumbered ⟨n+1,base⟩ q=true := by
  unfold autoWindow at E
  split at E
  · rename_i S
    simp only [Bool.and_eq_true] at S
    cases L : Fourier.completeProducer ⟨n+1,low (denseTerms a) (lo-1)::base⟩ with
    | none => simp [L] at E
    | some below =>
      cases H : Fourier.completeProducer ⟨n+1,windowEnd a base lo size⟩ with
      | none => simp [L,H] at E
      | some above =>
        cases T : (windowChildren a base lo size).mapM (Fourier.certifiedWithCuts 192) with
        | none => simp [L,H,T] at E
        | some ps =>
          simp only [L,H,T] at E
          exact compileWindow_sound a base lo ps below above q
            ((scoped_exact _ _).mp S.1) E
  · contradiction

#print axioms autoWindow_sound
end BurningVerified.Symbolic.Refute.Transport
