import BandGraph
import ThinNamed

namespace BurningVerified.Named
open Symbolic

def RawInput.bandFeasible (A : RawInput) : Prop :=
  if H : 0<A.names.size then BandSymbolicFeasible (A.compactAuto H).net A.m else True

theorem RawInput.bandFeasible_exact (A : RawInput) :
    A.bandFeasible ↔ ∃ t≤A.m, ∃ ss, Legal A.edge t ss ∧ ∀ v, Burned A.edge t ss v := by
  by_cases H : 0<A.names.size
  · rw [RawInput.bandFeasible,dif_pos H]
    exact (corridor_burning_band_iff (A.compactAuto H).net (.mark (A.compactAuto H).mark0)).symm.trans
      (burns_iff_equiv (A.autoEquiv H) (A.autoEquiv_edges H) A.m)
  · simp only [RawInput.bandFeasible, dif_neg H, true_iff]
    have Z : A.names.size=0 := by omega
    exact ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast Z v)⟩

#print axioms RawInput.bandFeasible_exact
end BurningVerified.Named
