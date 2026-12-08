import DirectionBand
set_option maxHeartbeats 1900000
namespace BurningVerified.Symbolic.Refute.Fourier

/-- This separate check deliberately distinguishes conflicting rational
    inequalities from a nonempty open unit slab with no integer level. -/
def RationalBand.empty (B : RationalBand) : Bool :=
  !B.constantsOK || (match B.lower, B.upper with
    | some l,some u => decide (u<l)
    | _,_ => false)

theorem RationalBand.empty_exact (B : RationalBand) :
    B.empty=true ↔ ¬∃ x,B.Contains x := by
  rcases B with ⟨l,u,c⟩
  cases c <;> cases l <;> cases u
  all_goals try simp [RationalBand.empty,RationalBand.Contains]
  all_goals try rename_i a; exact ⟨a,le_rfl⟩
  rename_i a b
  constructor
  · intro H x L
    exact H.trans_le L
  · intro H
    exact lt_of_not_ge (fun E=>not_lt_of_ge E (H a le_rfl))

def ceilR (x : ℚ) : ℤ := -(-x).floor

theorem ceilR_sandwich (x : ℚ) : (ceilR x:ℚ)-1<x ∧ x≤(ceilR x:ℚ) := by
  constructor
  · have H := Rat.lt_floor_add_one (-x)
    rw [Int.cast_add,Int.cast_one] at H
    simp only [ceilR,Int.cast_neg]
    linarith
  · have H := Rat.floor_le (-x)
    simpa only [ceilR,Int.cast_neg,neg_neg] using (neg_le_neg H)

theorem floorR_sandwich (x : ℚ) : (x.floor:ℚ)≤x ∧ x<(x.floor:ℚ)+1 :=
  ⟨Rat.floor_le _,by simpa only [Int.cast_add,Int.cast_one] using Rat.lt_floor_add_one x⟩

theorem ceilR_le_iff (x : ℚ) (z : ℤ) : ceilR x≤z ↔ x≤(z:ℚ) := by
  have ⟨L,U⟩ := ceilR_sandwich x
  constructor
  · intro H
    exact U.trans (by exact_mod_cast H)
  · intro H
    by_contra! C
    have J : z≤ceilR x-1 := by omega
    have K : (z:ℚ)≤(ceilR x:ℚ)-1 := by exact_mod_cast J
    exact (not_lt_of_ge (H.trans K)) L

theorem le_floorR_iff (x : ℚ) (z : ℤ) : z≤x.floor ↔ (z:ℚ)≤x := by
  have ⟨L,U⟩ := floorR_sandwich x
  constructor
  · intro H
    exact (by exact_mod_cast H : (z:ℚ)≤(x.floor:ℚ)).trans L
  · intro H
    by_contra! C
    have J : x.floor+1≤z := by omega
    have K : (x.floor:ℚ)+1≤(z:ℚ) := by exact_mod_cast J
    exact (not_lt_of_ge (K.trans H)) U

def RationalBand.finiteLevels (B : RationalBand) : Option (ℤ×ℤ) := do
  let l ← B.lower
  let u ← B.upper
  pure (ceilR l,u.floor)

theorem RationalBand.finiteLevels_spec (B : RationalBand) (lo hi : ℤ) :
    B.finiteLevels=some (lo,hi) ↔
    ∃ l u,B.lower=some l ∧ B.upper=some u ∧ lo=ceilR l ∧ hi=u.floor := by
  cases L : B.lower <;> cases U : B.upper <;>
    simp [RationalBand.finiteLevels,L,U,Prod.mk.injEq,eq_comm]

theorem RationalBand.finiteLevels_exact (B : RationalBand) (lo hi : ℤ)
    (E : B.finiteLevels=some (lo,hi)) (C : B.constantsOK=true) (z : ℤ) :
    B.Contains (z:ℚ) ↔ lo≤z ∧ z≤hi := by
  obtain ⟨l,u,L,U,rfl,rfl⟩ := (B.finiteLevels_spec _ _).mp E
  simp [RationalBand.Contains,C,L,U,ceilR_le_iff,le_floorR_iff]

theorem RationalBand.finiteLevels_tails (B : RationalBand) (lo hi : ℤ)
    (E : B.finiteLevels=some (lo,hi)) {x : ℚ} (X : B.Contains x) :
    (lo:ℚ)-1<x ∧ x<(hi:ℚ)+1 := by
  obtain ⟨l,u,L,U,rfl,rfl⟩ := (B.finiteLevels_spec _ _).mp E
  exact ⟨(ceilR_sandwich _).1.trans_le (X.2.1 _ L),
    (X.2.2 _ U).trans_lt (floorR_sandwich _).2⟩

theorem RationalBand.consistent (B : RationalBand) (E : B.empty=false) :
    B.constantsOK=true := by
  cases C : B.constantsOK <;> simp_all [RationalBand.empty]

theorem RationalBand.gap_count (B : RationalBand) (lo hi : ℤ)
    (E : B.finiteLevels=some (lo,hi)) (Fe : B.empty=false) :
    hi=lo-1 ∨ lo≤hi := by
  by_contra! D
  obtain ⟨x,X⟩ := not_not.mp (fun H => by
    have T := B.empty_exact.mpr H
    simp [Fe] at T)
  have H := B.finiteLevels_tails lo hi E X
  have J : hi+1≤lo-1 := by omega
  have K : (hi:ℚ)+1≤(lo:ℚ)-1 := by exact_mod_cast J
  exact (not_lt_of_ge K) (H.1.trans H.2)

theorem directionBand_levels (A : Numbered) (ts : List (Term ℕ))
    (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width)
    (Fe : (directionBand A ts).empty=false) (lo hi z : ℤ)
    (E : (directionBand A ts).finiteLevels=some (lo,hi)) :
    (∃ v,System v A.rows ∧ lin v ts=(z:ℚ)) ↔ lo≤z ∧ z≤hi :=
  (directionBand_exact A ts W S _).symm.trans
    ((directionBand A ts).finiteLevels_exact lo hi E ((directionBand A ts).consistent Fe) z)

#print axioms RationalBand.empty_exact
#print axioms RationalBand.gap_count
#print axioms directionBand_levels
end BurningVerified.Symbolic.Refute.Fourier
