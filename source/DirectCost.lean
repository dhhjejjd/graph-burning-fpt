import DirectBranchCut
set_option maxHeartbeats 1500000
namespace BurningVerified.Symbolic.Refute.Transport

def useMass (us : List Use) : ℕ := (us.map Prod.snd).sum

theorem useHead_magnitude (hs : List ℤ) (us : List Use) (h : ℤ) (B : ℕ)
    (M : ∀ t∈hs,t.natAbs≤B) (E : useHead hs us=some h) :
    h.natAbs≤B*useMass us := by
  induction us generalizing h with
  | nil => cases E; simp [useMass]
  | cons u us ih =>
    obtain ⟨i,d⟩ := u
    cases I : hs[i]? with
    | none => simp [useHead,I] at E
    | some s =>
      cases J : useHead hs us with
      | none => simp [useHead,I,J] at E
      | some q =>
        have F : (d:ℤ)*s+q=h := by simpa [useHead,I,J] using E
        subst h
        have Q := M s (List.mem_of_getElem? I)
        have T := ih q J
        have U := Int.natAbs_add_le ((d:ℤ)*s) q
        rw [Int.natAbs_mul] at U
        simp only [Int.natAbs_natCast] at U
        have K := Nat.mul_le_mul_left d Q
        change _≤B*(d+useMass us)
        rw [Nat.mul_add,mul_comm B d]
        omega

theorem extraUse_magnitude (hs : List ℤ) (us : List Use) (h : ℤ) (B i j : ℕ)
    (M : ∀ t∈hs,t.natAbs≤B) (E : useHead hs us=some h) :
    ∀ u∈extraUse i j h,u.2≤B*useMass us := by
  have T := useHead_magnitude hs us h B M E
  intro u U
  unfold extraUse at U
  split at U
  · simp at U
  · split at U
    · cases List.mem_singleton.mp U
      exact (Int.toNat_le.mpr Int.le_natAbs).trans T
    · cases List.mem_singleton.mp U
      have H : (-h).toNat≤(-h).natAbs := Int.toNat_le.mpr Int.le_natAbs
      rw [Int.natAbs_neg] at H
      exact H.trans T

#print axioms useHead_magnitude
#print axioms extraUse_magnitude
end BurningVerified.Symbolic.Refute.Transport
