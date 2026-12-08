import AffineCapacity

namespace BurningVerified.CapacityList
open scoped BigOperators

def apart (x y : ℤ) : Prop := x+1≤y ∨ y+1≤x

def LinearGlobal {m} (S : RSet m) (ys : RawGroups) : Prop :=
  ys.flatten.Pairwise (fun x y => x = -1 ∨ y = -1 ∨ apart x y) ∧
    ∀ x∈ys.flatten, ∀ r∈S, apart x (r.val:ℤ)

theorem apart_iff_ne (x y : ℤ) : apart x y ↔ x≠y := by unfold apart; omega

theorem linear_global_iff {m} (S : RSet m) (ys : RawGroups) :
    LinearGlobal S ys ↔ RawGlobal S ys := by
  simp only [LinearGlobal,RawGlobal,apart_iff_ne]
  rfl

/-- A coarse uniform dimension bound covering all special-radius choices
    of cardinality at most h; it doesn't require policy monotonicity. -/
def uniformSlots (h c : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (h+1), (verifiedPolicy (c-1)).slotBound q c

theorem uniform_slot_bound {m} {S : RSet m} {ds : List ℕ} {xss : AffineGroups}
    (h : ℕ) (small : S.card ≤ h)
    (A : AffineChecks m (orderedDemands ds) (clipped S ds) xss) :
    xss.flatten.length ≤ uniformSlots h ds.length := by
  apply (affine_slot_bound S ds A).trans
  exact Finset.single_le_sum
    (f := fun q => (verifiedPolicy (ds.length-1)).slotBound q ds.length)
    (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

theorem duplicate_vacancy_ok (m : ℕ) :
    RawGlobal (∅ : RSet m) ([[-1],[-1]] : RawGroups) := by simp [RawGlobal,noRealRepeat]

theorem repeated_real_radius_rejected (m : ℕ) :
    ¬ RawGlobal (∅ : RSet m) ([[0],[0]] : RawGroups) := by
  simp [RawGlobal,noRealRepeat]

#print axioms linear_global_iff
#print axioms uniform_slot_bound
end BurningVerified.CapacityList
