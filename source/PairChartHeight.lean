import BezoutHeight
set_option maxHeartbeats 4200000
namespace BurningVerified.Symbolic.Refute.Lattice

theorem int_gcdA_bound (a b : ℤ) : (a.gcdA b).natAbs≤max 1 b.natAbs := by
  cases a <;> simpa [Int.gcdA] using (natBezout_bounds _ b.natAbs).1

theorem int_gcdB_bound (a b : ℤ) : (a.gcdB b).natAbs≤max 1 a.natAbs := by
  cases b <;> simpa [Int.gcdB] using (natBezout_bounds a.natAbs _).2

theorem gcd_division_bound (x a b : ℤ) (P : 0<a.gcd b) (D : (a.gcd b:ℤ)∣x) :
    (x/(a.gcd b:ℤ)).natAbs≤x.natAbs := by
  have H := congrArg Int.natAbs (Int.ediv_mul_cancel D)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at H
  exact (Nat.le_mul_of_pos_right _ P).trans_eq H

theorem two_term_bound (a b x y : ℤ) (K M : ℕ)
    (A : a.natAbs≤K) (B : b.natAbs≤K) (X : x.natAbs≤M) (Y : y.natAbs≤M) :
    (a*x+b*y).natAbs≤(2*K)*M := by
  have p := Nat.mul_le_mul A X
  have q := Nat.mul_le_mul B Y
  have t := Int.natAbs_add_le (a*x) (b*y)
  rw [Int.natAbs_mul,Int.natAbs_mul] at t
  nlinarith only [p,q,t]

theorem pairNormal_bounds (a b : ℤ) (x : ℤ×ℤ) (K M : ℕ)
    (K0 : 1≤K) (A : a.natAbs≤K) (B : b.natAbs≤K) (X : x.1.natAbs≤M) (Y : x.2.natAbs≤M) :
    let z := pairNormal a b x
    let w := (pairNormal a b).symm x
    (z.1.natAbs≤(2*K)*M ∧ z.2.natAbs≤(2*K)*M) ∧
      w.1.natAbs≤(2*K)*M ∧ w.2.natAbs≤(2*K)*M := by
  by_cases E : a.gcd b=0
  · simp only [pairNormal,dif_pos E]
    change (x.1.natAbs≤_ ∧ x.2.natAbs≤_) ∧ x.1.natAbs≤_ ∧ x.2.natAbs≤_
    have H : M≤(2*K)*M := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨⟨X.trans H,Y.trans H⟩,X.trans H,Y.trans H⟩
  · have P : 0<a.gcd b := Nat.pos_of_ne_zero E
    have D := (gcd_division_bound a a b P (Int.gcd_dvd_left a b)).trans A
    have F := (gcd_division_bound b a b P (Int.gcd_dvd_right a b)).trans B
    have U := (int_gcdA_bound a b).trans (max_le K0 B)
    have V := (int_gcdB_bound a b).trans (max_le K0 A)
    simp only [pairNormal,dif_neg E]
    change (((a/(a.gcd b:ℤ))*x.1+(b/(a.gcd b:ℤ))*x.2).natAbs≤_ ∧
      (-(a.gcdB b)*x.1+(a.gcdA b)*x.2).natAbs≤_) ∧
      (a.gcdA b*x.1-(b/(a.gcd b:ℤ))*x.2).natAbs≤_ ∧
      (a.gcdB b*x.1+(a/(a.gcd b:ℤ))*x.2).natAbs≤_
    -- keep the exact Bézout multiplier order of pairUnit, also for the inverse
    exact ⟨⟨two_term_bound _ _ _ _ K M D F X Y,
      two_term_bound _ _ _ _ K M (by simpa using V) U X Y⟩,
      (by simpa only [neg_mul,← sub_eq_add_neg] using
        two_term_bound (a.gcdA b) (-(b/(a.gcd b:ℤ))) x.1 x.2 K M U (by simpa using F) X Y),
      two_term_bound _ _ _ _ K M V D X Y⟩

#print axioms pairNormal_bounds
end BurningVerified.Symbolic.Refute.Lattice
