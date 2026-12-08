import CachedPair
import NamedVolume

namespace BurningVerified.Named
open HistoryEngine

private theorem pair_burns_card (A : RawInput) : burns A A.names.size := by
  obtain ⟨B,L,C⟩ := (checkRaw_iff A.arcs _ _).mp (directIndices_valid A)
  exact ⟨_,B,_,L,C⟩

def RawInput.pairBlocks (A : RawInput) (budget : ℕ) (T : Finset (Fin A.names.size)) : Bool :=
  if 2≤budget ∧ budget<A.names.size then Volume.pairTest (arcBool A.arcs) T (budget-2)
  else false

theorem RawInput.pairBlocks_sound (A : RawInput) (budget : ℕ) (T : Finset (Fin A.names.size))
    (F : A.pairBlocks budget T=true) : ¬burns A budget := by
  unfold RawInput.pairBlocks at F
  split at F
  next H =>
    rintro B
    have S : budget-2+2=budget := by omega
    change Volume.pairTest _ _ _=true at F
    have Bound := (Volume.pairTest_spec _ _ _).mp F
    have J : ∃ t≤budget-2+2, ∃ h, Legal A.edge t h ∧ ∀ v, Burned A.edge t h v := by
      rw [S]
      exact B
    obtain ⟨c,d,C⟩ := Volume.pair_residual_bound (arcBool A.arcs) ⟨0,by omega⟩
      (fun _ _ => Iff.rfl) T (budget-2) J
    exact (not_le_of_gt (Bound c d)) C
  · contradiction

theorem RawInput.pairBlocks_two (A : RawInput) :
    A.pairBlocks 2 Finset.univ=true ↔ ¬burns A 2 := by
  refine ⟨A.pairBlocks_sound 2 Finset.univ,?_⟩
  intro F
  by_cases B : 2<A.names.size
  · simp only [RawInput.pairBlocks,le_refl,B,and_self,if_true]
    exact (Volume.pairTest_two_exact (arcBool A.arcs) ⟨0,by omega⟩ (fun _ _ => Iff.rfl)).mpr F
  · obtain ⟨t,T,h,L,C⟩ := pair_burns_card A
    exact (F ⟨t,by omega,h,L,C⟩).elim

#print axioms RawInput.pairBlocks_two

theorem RawInput.pairBlocks_three (A : RawInput) :
    A.pairBlocks 3 Finset.univ=true ↔ ¬burns A 3 := by
  refine ⟨A.pairBlocks_sound 3 Finset.univ,?_⟩
  intro F
  by_cases B : 3<A.names.size
  · simp only [RawInput.pairBlocks,show 2≤3 by decide,B,and_self,if_true]
    exact (Volume.pairTest_three_exact (arcBool A.arcs) ⟨0,by omega⟩ (fun _ _ => Iff.rfl)).mpr F
  · obtain ⟨t,T,h,L,C⟩ := pair_burns_card A
    exact (F ⟨t,by omega,h,L,C⟩).elim

#print axioms RawInput.pairBlocks_sound
#print axioms RawInput.pairBlocks_three
end BurningVerified.Named
