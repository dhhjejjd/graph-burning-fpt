import WeightedVolume
import WeightedStrict
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BurningVerified.Volume

open scoped BigOperators

/-- Finite weak duality for fractional coverage: taking the maximum
    weight over the alternatives in each group is valid even if the
    group chooses a probability distribution rather than one center. -/
theorem fractional_weight_bound {R C V : Type*} [Fintype R] [Fintype C]
    [Fintype V] [DecidableEq V] (box : R → C → Finset V)
    (x : R → C → ℚ) (w : V → ℚ) (cap : R → ℚ)
    (HX : ∀ r c,0≤x r c) (HW : ∀ v,0≤w v)
    (Budget : ∀ r, (∑ c,x r c)=1)
    (Cover : ∀ v, 1≤∑ r,∑ c, if v∈box r c then x r c else 0)
    (Bound : ∀ r c, (∑ v∈box r c,w v)≤cap r) :
    (∑ v,w v)≤∑ r,cap r := by
  classical
  have term (r : R) (c : C) :
      (∑ v,w v*(if v∈box r c then x r c else 0)) =
        (∑ v∈box r c,w v)*x r c := by
    simp only [mul_ite,mul_zero,← Finset.sum_filter]
    have E : (Finset.univ.filter (fun v => v∈box r c))=box r c := by ext; simp
    rw [E,Finset.sum_mul]
  calc
    (∑ v,w v) ≤ ∑ v,w v*(∑ r,∑ c, if v∈box r c then x r c else 0) := by
      apply Finset.sum_le_sum
      intro v _
      simpa using mul_le_mul_of_nonneg_left (Cover v) (HW v)
    _ = ∑ r,∑ c,(∑ v∈box r c,w v)*x r c := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c _ => term r c)
    _ ≤ ∑ r,∑ c,cap r*x r c :=
      Finset.sum_le_sum (fun r _ => Finset.sum_le_sum
        (fun c _ => mul_le_mul_of_nonneg_right (Bound r c) (HX r c)))
    _ = ∑ r,cap r := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← Finset.mul_sum,Budget,mul_one]

#print axioms fractional_weight_bound

def FractionalBallCover {n : ℕ} (edge : Fin n → Fin n → Bool) (k : ℕ) : Prop :=
  ∃ x : Fin k → Fin n → ℚ,
    (∀ r c,0≤x r c) ∧ (∀ r, (∑ c,x r c)=1) ∧
    ∀ v,1≤∑ r,∑ c, if v∈ballSet edge c r.val then x r c else 0

theorem weighted_rejects_fractional {n : ℕ} (edge : Fin n → Fin n → Bool)
    (w : Fin n → ℕ) (k : ℕ)
    (F : (weightedProfile edge w k).sum<weightMass w Finset.univ) :
    ¬FractionalBallCover edge k := by
  rintro ⟨x,A,B,C⟩
  have H := fractional_weight_bound (fun (r : Fin k) (v : Fin n) => ballSet edge v r.val)
    x (fun v => (w v : ℚ)) (fun r => (weightedCapacity edge w r.val : ℚ))
    A (fun v => Nat.cast_nonneg _) B C (fun r v => by
      change (∑ a∈ballSet edge v r.val, (w a : ℚ))≤_
      rw [← Nat.cast_sum]
      exact_mod_cast weightedCapacity_bound edge w r.val v)
  have J : (∑ r : Fin k,(weightedCapacity edge w r.val:ℚ)) =
      ((weightedProfile edge w k).sum:ℚ) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => (weightedCapacity edge w r : ℚ)) k,weightedProfile_exact,sum_list_range,Nat.cast_sum]
  rw [J,← Nat.cast_sum] at H
  exact (not_le_of_gt F) (by exact_mod_cast H)

#print axioms weighted_rejects_fractional

namespace StrictExample

theorem fractional_rejects : ¬FractionalBallCover edge 3 := by
  apply weighted_rejects_fractional edge specialWeights
  rw [weighted_numbers.1,weighted_numbers.2]
  decide

#print axioms fractional_rejects
end StrictExample
end BurningVerified.Volume
