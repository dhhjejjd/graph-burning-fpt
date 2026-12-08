import AutoBand
import RefuteCodec
set_option maxHeartbeats 1700000

namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice
open Fourier Lean ReplayJson

structure BandRequest where
  normal : List ℤ
  cap : ℕ

def BandRequest.n (R : BandRequest) : ℕ := R.normal.length-1
def BandRequest.raw (R : BandRequest) (i : Fin (R.n+1)) : ℤ := modelVal R.normal i.val
def BandRequest.normalized (R : BandRequest) : Fin (R.n+1)→ℤ := primitiveNormal R.raw

def bandReady (A : Numbered) (R : BandRequest) : Bool :=
  decide (R.normal.length=R.n+1 ∧ A.width=R.n+1) &&
    decide (0<divisor R.raw) && scopeCheck A.width A.rows

def inspectBand (A : Numbered) (R : BandRequest) : Option RationalBand :=
  if bandReady A R then some (directionBand A (denseTerms R.normalized)) else none

def certifyBand (A : Numbered) (R : BandRequest) : Option Proof :=
  if bandReady A R then narrowProof R.normalized A.rows R.cap else none

theorem bandReady_spec (A : Numbered) (R : BandRequest) (G : bandReady A R=true) :
    A.width=R.n+1 ∧ 0<divisor R.raw ∧ wellScoped A.width A.rows := by
  simp only [bandReady,Bool.and_eq_true,decide_eq_true_eq,scoped_exact] at G
  exact ⟨G.1.1.2,G.1.2,G.2⟩

theorem bandReady_primitive (A : Numbered) (R : BandRequest) (G : bandReady A R=true) :
    divisor R.normalized=1 := by
  apply primitiveNormal_primitive
  by_contra! H
  have Z : R.raw=(fun _=>0) := funext H
  have D := (bandReady_spec A R G).2.1
  rw [Z] at D
  have K : divisor (fun _ : Fin (R.n+1)=>0)=0 := by
    have F := normalForm_spec (fun _ : Fin (R.n+1) => 0)
      ((normalForm (fun _ : Fin (R.n+1) => 0)).symm (1,0))
    rw [AddEquiv.apply_symm_apply] at F
    have J : (0:ℤ)=(divisor (fun _ : Fin (R.n+1)=>0):ℤ) := by
      simpa [form] using F
    exact_mod_cast J.symm
  omega

theorem inspectBand_exact (A : Numbered) (R : BandRequest) (B : RationalBand)
    (H : inspectBand A R=some B) (x : ℚ) :
    B.Contains x ↔ ∃ v,System v A.rows ∧ lin v (denseTerms R.normalized)=x := by
  unfold inspectBand at H
  split at H
  · rename_i G
    cases H
    obtain ⟨W,_,S⟩ := bandReady_spec A R G
    exact directionBand_exact _ _ S (fun t T=> W.symm ▸ dense_scope _ t T) x
  · contradiction

theorem certifyBand_sound (A : Numbered) (R : BandRequest) (p : Proof)
    (H : certifyBand A R=some p) : checkNumbered A p=true := by
  unfold certifyBand at H
  split at H
  · rename_i G
    have X := narrowProof_sound R.normalized A.rows R.cap p H
    unfold checkNumbered at X ⊢
    rw [(bandReady_spec A R G).1]
    exact X
  · contradiction

def readBandRequest (J : Json) : Except String BandRequest := do
  let a ← (← arrKey J "normal").toList.mapM Json.getInt?
  let c ← natKey J "maxLevels"
  pure ⟨a,c⟩

def certifyBandText (matrix request : String) : Option Proof :=
  match Json.parse matrix >>= readMatrix,Json.parse request >>= readBandRequest with
  | .ok A,.ok R => certifyBand A R
  | _,_ => none

theorem certifyBandText_sound (matrix request : String) (p : Proof)
    (H : certifyBandText matrix request=some p) :
    ∃ A,(Json.parse matrix >>= readMatrix)=.ok A ∧ checkNumbered A p=true := by
  unfold certifyBandText at H
  split at H
  · rename_i A R U V
    exact ⟨A,U,certifyBand_sound A R p H⟩
  · contradiction

#print axioms bandReady_primitive
#print axioms inspectBand_exact
#print axioms certifyBandText_sound
end BurningVerified.Symbolic.Refute.Transport
