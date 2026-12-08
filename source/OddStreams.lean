import OrdinaryPacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BurningOrdinary

def odd (r : ℕ) : ℕ := 2*r+1

/-- Eligible items in [base, base+n), in descending order. -/
def stream (holes reserve : Finset ℕ) (base : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 =>
    if base+n ∈ holes ∨ base+n ∈ reserve then stream holes reserve base n
    else (base+n) :: stream holes reserve base n

theorem mem_stream (H R : Finset ℕ) (a n x : ℕ) :
    x ∈ stream H R a n ↔ a ≤ x ∧ x < a+n ∧ x ∉ H ∧ x ∉ R := by
  induction n with
  | zero => simp [stream]; omega
  | succ n ih =>
    by_cases h : a+n ∈ H ∨ a+n ∈ R
    · simp only [stream, if_pos h, ih]
      constructor
      · rintro ⟨A,B,C,D⟩
        exact ⟨A,by omega,C,D⟩
      · rintro ⟨A,B,C,D⟩
        have ne : x ≠ a+n := by rintro rfl; exact h.elim C D
        exact ⟨A,by omega,C,D⟩
    · have h := not_or.mp h
      simp only [stream, not_or.mpr h, if_false, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨A,B,C,D⟩)
        · exact ⟨by omega,by omega,h.1,h.2⟩
        · exact ⟨A,by omega,C,D⟩
      · rintro ⟨A,B,C,D⟩
        by_cases hx : x = a+n
        · exact Or.inl hx
        · exact Or.inr ⟨A,by omega,C,D⟩

theorem stream_nodup (H R : Finset ℕ) (a n : ℕ) : (stream H R a n).Nodup := by
  induction n with
  | zero => simp [stream]
  | succ n ih =>
    simp only [stream.eq_2]
    split <;> rename_i hh
    · exact ih
    · refine List.nodup_cons.mpr ⟨?_,ih⟩
      simp [mem_stream]

theorem stream_split (H R : Finset ℕ) (a n k : ℕ) :
    stream H R a (n+k) = stream H R (a+n) k ++ stream H R a n := by
  induction k with
  | zero => simp [stream]
  | succ k ih =>
    simp only [Nat.add_succ, stream.eq_2, Nat.add_assoc, ih]
    split <;> rfl

theorem mass_eq_toFinset (xs : List ℕ) (hu : xs.Nodup) :
    mass odd xs = ∑ x ∈ xs.toFinset, odd x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp hu
    rw [mass_cons, ih hd, List.toFinset_cons, Finset.sum_insert (by simpa using ha)]

/-- Numerical supply at index r, established from actual eligible radii.
    This allows any reserve with all its indices below U. -/
theorem stream_room (H R : Finset ℕ) (U p r : ℕ)
    (reserveLow : ∀ a ∈ R, a < U)
    (hr : 8*(p+H.card+1) ≤ r)
    (hU : U+4*(p+H.card+1) ≤ r+1) :
    p*odd r < mass odd (stream H R 0 (r+1)) := by
  let lo := max U (r/2+1)
  let S := (Finset.range (r+1) \ Finset.range lo) \ H
  have hlo : lo+4*(p+H.card+1) ≤ r+1 := by dsimp [lo]; omega
  have hsubset : S ⊆ (stream H R 0 (r+1)).toFinset := by
    intro a ha
    simp only [S, Finset.mem_sdiff, Finset.mem_range] at ha
    have hge : lo ≤ a := by omega
    rw [List.mem_toFinset, mem_stream]
    refine ⟨Nat.zero_le a, by omega, ha.2, ?_⟩
    intro h
    have hb := reserveLow a h
    dsimp [lo] at hge
    omega
  have hcard : 4*p+4 ≤ S.card := by
    have e : (Finset.range (r+1) \ Finset.range lo).card =
        r+1-lo := by
      rw [Finset.card_sdiff_of_subset, Finset.card_range, Finset.card_range]
      exact Finset.range_mono (by omega)
    have D := Finset.card_sdiff_add_card_inter (Finset.range (r+1) \ Finset.range lo) H
    have I := Finset.card_le_card
      (Finset.inter_subset_right : (Finset.range (r+1) \ Finset.range lo) ∩ H ⊆ H)
    change S.card + _ = _ at D
    omega
  have hmass : S.card*r ≤ ∑ x ∈ S, odd x := by
    rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a ha
    simp only [S, Finset.mem_sdiff, Finset.mem_range] at ha
    have hge : lo ≤ a := by omega
    dsimp [lo,odd] at *
    omega
  have hspan := Finset.sum_le_sum_of_subset hsubset (f := odd)
  have hprod := Nat.mul_le_mul_right r hcard
  rw [← mass_eq_toFinset _ (stream_nodup H R 0 (r+1))] at hspan
  have hp : p * 1 ≤ p * r := Nat.mul_le_mul_left p (by omega)
  have hf : r > 0 := by omega
  apply lt_of_lt_of_le _ (le_trans hprod (le_trans hmass hspan))
  unfold odd
  calc
    p*(2*r+1) = 2*(p*r)+p := by ring
    _ ≤ 3*(p*r) := by simp at hp; omega
    _ < (4*p+4)*r := by nlinarith

/-- In a descending scan the unread lower stream is exactly the full stream
    below the present item, not just a lower bound on its length. -/
theorem odd_supply (H R : Finset ℕ) (U p K n : ℕ)
    (reserveLow : ∀ a ∈ R, a < U)
    (hk : 8*(p+H.card+1) ≤ K)
    (hUK : U+4*(p+H.card+1) ≤ K+1) :
    TailSupply odd p (mass odd (stream H R 0 K)) (stream H R K n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [stream.eq_2]
    split
    · exact ih
    · rename_i hs
      refine ⟨?_,ih⟩
      have J := stream_room H R U p (K+n) reserveLow (by omega) (by omega)
      rw [show K+n+1 = K+(n+1) by omega, stream_split H R 0 K (n+1)] at J
      simpa only [Nat.zero_add, stream.eq_2, if_neg hs, mass_append] using J

/-- The first two stages for odd radii, parameterized by the actual reserved
    items and by already netted budgets. The cut list starts with carry 0. -/
theorem ordinary_stages (H R : Finset ℕ) (U K n : ℕ) (bs : List ℕ)
    (reserveLow : ∀ a ∈ R, a < U)
    (hk : 8*(bs.length+H.card+1) ≤ K)
    (hUK : U+4*(bs.length+H.card+1) ≤ K+1)
    (total : bs.sum = mass odd (stream H R 0 (K+n))) :
    ∃ placements ds,
      largeGroups odd (stream H R K n) bs = some (placements,ds) ∧
      LargeOK odd (stream H R K n) bs placements ds ∧
      let out := smallGroups odd ds 0 (stream H R 0 K).reverse
      (out.map Prod.fst).flatten = (stream H R 0 K).reverse ∧
        SmallOK odd (2*K) 0 ds out := by
  have bal := total
  rw [stream_split, Nat.zero_add, mass_append] at bal
  obtain ⟨placed,ds,eq,large,hm,_⟩ := largeGroups_spec odd
    (mass odd (stream H R 0 K)) (stream H R K n) bs bal
    (odd_supply H R U bs.length K n reserveLow hk hUK)
  refine ⟨placed,ds,eq,large,?_⟩
  apply smallGroups_spec odd (2*K) (by omega) (fun a => by unfold odd; omega) ds 0
  · simpa [mass,List.map_reverse, List.sum_reverse] using hm.symm
  · simp
  · intro a ha
    rw [List.mem_reverse, mem_stream] at ha
    unfold odd
    omega

/-- When the input ends inside the small-item range, there is nothing
    to first-fit. No fictitious radii are added. -/
theorem ordinary_stages_general (H R : Finset ℕ) (U K m : ℕ) (bs : List ℕ)
    (reserveLow : ∀ a ∈ R, a < U)
    (hk : 8*(bs.length+H.card+1) ≤ K)
    (hUK : U+4*(bs.length+H.card+1) ≤ K+1)
    (total : bs.sum = mass odd (stream H R 0 m)) :
    ∃ placements ds,
      largeGroups odd (stream H R K (m-K)) bs = some (placements,ds) ∧
      LargeOK odd (stream H R K (m-K)) bs placements ds ∧
      let out := smallGroups odd ds 0 (stream H R 0 (min m K)).reverse
      (out.map Prod.fst).flatten = (stream H R 0 (min m K)).reverse ∧
        SmallOK odd (2*K) 0 ds out := by
  by_cases g : K ≤ m
  · rw [Nat.min_eq_right g]
    apply ordinary_stages H R U K (m-K) bs reserveLow hk hUK
    simpa [Nat.add_sub_of_le g] using total
  · have e : m-K=0 := by omega
    rw [e,Nat.min_eq_left (by omega),stream.eq_1]
    refine ⟨[],bs,rfl,LargeOK.nil bs,?_⟩
    apply smallGroups_spec odd (2*K) (by omega) (fun a => by unfold odd; omega) bs 0
    · simpa [mass,List.map_reverse,List.sum_reverse] using total.symm
    · simp
    · intro a ha
      rw [List.mem_reverse,mem_stream] at ha
      unfold odd
      omega

theorem stream_large_small (H R : Finset ℕ) (K m : ℕ) :
    stream H R K (m-K) ++ stream H R 0 (min m K) = stream H R 0 m := by
  by_cases g : K ≤ m
  · rw [Nat.min_eq_right g]
    simpa [Nat.add_sub_of_le g] using (stream_split H R 0 K (m-K)).symm
  · have e : m-K=0 := by omega
    simp [e,Nat.min_eq_left (by omega : m ≤ K),stream]

#print axioms stream_room
#print axioms ordinary_stages
end BurningOrdinary
