import ChartSweep
set_option maxHeartbeats 4200000
namespace BurningVerified.Symbolic.Refute.Lattice

theorem abs_sub_opposite (s t : ℤ) (q : ℕ) (H : s*t≤0) :
    (t-(q:ℤ)*s).natAbs=t.natAbs+q*s.natAbs := by
  have Q : 0≤(q:ℤ) := by positivity
  apply Int.ofNat_inj.mp
  push_cast
  by_cases S : 0<s
  · have U : 0≤s := S.le
    have V : t≤0 := by
      by_contra! P
      exact (not_lt_of_ge H) (mul_pos S P)
    rw [abs_of_nonneg U,abs_of_nonpos V,abs_of_nonpos (sub_nonpos.mpr (V.trans (mul_nonneg Q U)))]
    ring
  · have U : s≤0 := le_of_not_gt S
    by_cases E : s=0
    · simp [E]
    · have V : 0≤t := by
        by_contra! P
        exact (not_lt_of_ge H) (mul_pos_of_neg_of_neg (lt_of_le_of_ne U E) P)
      rw [abs_of_nonpos U,abs_of_nonneg V,abs_of_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos Q U).trans V))]
      ring

theorem next_opposite (s t : ℤ) (q : ℕ) (H : s*t≤0) :
    (t-(q:ℤ)*s)*s≤0 := by
  have Q : 0≤(q:ℤ) := by positivity
  have J := mul_nonneg Q (mul_self_nonneg s)
  rw [sub_mul]
  have K : t*s≤0 := by rwa [mul_comm]
  linarith only [K,J]

def bezWeight (r u : ℕ) (s t : ℤ) : ℕ := u*s.natAbs+r*t.natAbs

theorem bezWeight_step (r u : ℕ) (s t : ℤ) (H : s*t≤0) :
    bezWeight (u%r) r (t-((u/r:ℕ):ℤ)*s) s=bezWeight r u s t := by
  unfold bezWeight
  rw [abs_sub_opposite _ _ _ H,Nat.mul_add]
  have E := Nat.div_add_mod u r
  have O : r*(u/r)+u%r=u := E
  calc
    r*t.natAbs+r*(u/r*s.natAbs)+u%r*s.natAbs =
      (r*(u/r)+u%r)*s.natAbs+r*t.natAbs := by ring
    _ = _ := by rw [O]

theorem xgcdAux_coeff_bound (r u : ℕ) (R : 0<r) (U : 0<u)
    (s t s' t' : ℤ) (S : s*s'≤0) (T : t*t'≤0) :
    let z := Nat.xgcdAux r s t u s' t'
    z.2.1.natAbs≤bezWeight r u s s' ∧ z.2.2.natAbs≤bezWeight r u t t' := by
  induction r using Nat.strong_induction_on generalizing u s t s' t' with
  | h r ih =>
    dsimp only
    rw [Nat.xgcdAux_rec R]
    by_cases E : u%r=0
    · rw [E,Nat.xgcd_zero_left]
      unfold bezWeight
      constructor
      · exact (Nat.le_mul_of_pos_left _ U).trans (Nat.le_add_right _ _)
      · exact (Nat.le_mul_of_pos_left _ U).trans (Nat.le_add_right _ _)
    · have G := ih (u%r) (Nat.mod_lt _ R) r (Nat.pos_of_ne_zero E) R
        (s'-((u/r:ℕ):ℤ)*s) (t'-((u/r:ℕ):ℤ)*t) s t
        (next_opposite s s' _ S) (next_opposite t t' _ T)
      rw [bezWeight_step _ _ _ _ S,bezWeight_step _ _ _ _ T] at G
      exact G

theorem natBezout_bounds (r u : ℕ) :
    (Nat.gcdA r u).natAbs≤max 1 u ∧ (Nat.gcdB r u).natAbs≤max 1 r := by
  rcases Nat.eq_zero_or_pos r with rfl|R
  · simp
  rcases Nat.eq_zero_or_pos u with rfl|U
  · simp [R.ne']
  have H := xgcdAux_coeff_bound r u R U 1 0 0 1 (by norm_num) (by norm_num)
  change (Nat.gcdA r u).natAbs≤_ ∧ (Nat.gcdB r u).natAbs≤_ at H
  simpa [bezWeight,max_eq_right (Nat.succ_le_of_lt R),max_eq_right (Nat.succ_le_of_lt U)] using H

#print axioms natBezout_bounds
end BurningVerified.Symbolic.Refute.Lattice
