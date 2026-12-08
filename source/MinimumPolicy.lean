import CapacityPolicy

namespace BurningVerified.CapacityList
open BurningPartition

/-- Executable selection uses the same least admissible exponent as the
    original mathematical threshold. -/
theorem findExponent_eq_min (p q : ℕ) : findExponent p q = minExponent p q := by
  let R := List.range (explicitBound p q+1)
  let pred := fun n : ℕ => decide (admissible p q n)
  let k := minExponent p q
  have elig : k∈R := List.mem_range.mpr (Nat.lt_succ_of_le (minExponent_min p q _ (explicitBound_valid p q)))
  have yes : pred k=true := decide_eq_true (minExponent_ok p q)
  change (R.find? pred).getD _ = k
  cases E : R.find? pred with
  | none => exact ((List.find?_eq_none.mp E) k elig yes).elim
  | some a =>
    change a = k
    obtain ⟨F,as,bs,split,stop⟩ := List.find?_eq_some_iff_append.mp E
    have kLe : k ≤ a := minExponent_min p q a (of_decide_eq_true F)
    have increasing : (as ++ a :: bs).Pairwise (·<·) := by
      rw [← split]
      exact List.pairwise_lt_range
    have mem := List.mem_append.mp (split ▸ elig)
    rcases mem with H | H
    · have no := stop k H
      simp [yes] at no
    · rcases List.mem_cons.mp H with H | H
      · exact H.symm
      · have J := (List.pairwise_cons.mp (List.pairwise_append.mp increasing).2.1).1 k H
        omega

theorem findExponent_mono {p q p' q' : ℕ} (hp : p≤p') (hq : q≤q') :
    findExponent p q ≤ findExponent p' q' := by
  simp only [findExponent_eq_min]
  exact minExponent_min p q _ (admissible_mono hp hq (minExponent_ok p' q'))

theorem verified_cap_mono (p : ℕ) {Q Q' : ℕ} (h : Q≤Q') :
    (verifiedPolicy p).cap Q ≤ (verifiedPolicy p).cap Q' := by
  unfold Policy.cap Policy.cut verifiedPolicy
  apply Nat.sqrt_le_sqrt
  apply Nat.sub_le_sub_right
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (findExponent_mono le_rfl h)) _

theorem verified_slotBound_mono (p n : ℕ) {Q Q' : ℕ} (h : Q≤Q') :
    (verifiedPolicy p).slotBound Q n ≤ (verifiedPolicy p).slotBound Q' n := by
  induction n generalizing Q Q' with
  | zero => simp [Policy.slotBound]
  | succ n ih =>
    simp only [Policy.slotBound]
    have c := verified_cap_mono p h
    exact Nat.add_le_add c (ih (Nat.add_le_add h c))

#print axioms verified_slotBound_mono
#print axioms findExponent_eq_min
end BurningVerified.CapacityList
