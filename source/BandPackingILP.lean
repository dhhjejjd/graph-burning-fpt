import BandSchedule
import SymbolicInteger

open scoped BigOperators

namespace BurningVerified.Symbolic
open CapacityList BurningBand BurningPartition

def RadiusProfileOK {q : ℕ} (n : ℕ) (sig : Fin q → Option ℕ) (r : Fin q→ℕ) : Prop :=
  ∀ i, match sig i with
  | none => n ≤ r i
  | some k => k<n ∧ r i=k

def lowBlocked {q : ℕ} (sig : Fin q→Option ℕ) : Finset ℕ :=
  ((List.ofFn sig).filterMap id).toFinset

theorem mem_lowBlocked {q : ℕ} {sig : Fin q→Option ℕ} {k : ℕ} :
    k ∈ lowBlocked sig ↔ ∃ i, sig i=some k := by
  simp only [lowBlocked,List.mem_toFinset,List.mem_filterMap,id_eq,List.mem_ofFn]
  exact ⟨fun ⟨_,⟨i,rfl⟩,E⟩ => ⟨i,E⟩,fun ⟨i,E⟩ => ⟨_,⟨i,rfl⟩,E⟩⟩

theorem mem_asNat_reserved {m q : ℕ} {r : Fin q→ℕ} (R : ∀ i,r i<m) (k : ℕ) :
    k ∈ asNat (reserved R) ↔ ∃ i, r i=k := by
  simp only [mem_asNat,reserved,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨_,⟨i,rfl⟩,E⟩ => ⟨i,E⟩,fun ⟨i,E⟩ => ⟨_,⟨i,rfl⟩,E⟩⟩

theorem radiusProfile_complete {q : ℕ} (n : ℕ) (r : Fin q → ℕ) :
    ∃ sig, RadiusProfileOK n sig r := by
  refine ⟨fun i => if r i<n then some (r i) else none, ?_⟩
  intro i
  by_cases H : r i<n
  · simp [H]
  · simpa [H] using Nat.le_of_not_gt H

theorem lowBlocked_agree {m q : ℕ} {r : Fin q→ℕ} (R : ∀ i,r i<m)
    (sig : Fin q → Option ℕ) {n : ℕ} (P : RadiusProfileOK n sig r) (k : ℕ)
    (K : k<n) : k ∈ lowBlocked sig ↔ k ∈ asNat (reserved R) := by
  rw [mem_lowBlocked,mem_asNat_reserved R]
  apply exists_congr
  intro i
  have H := P i
  cases E : sig i with
  | none =>
    rw [E] at H
    simp only [reduceCtorEq,false_iff]
    intro J
    omega
  | some v =>
    rw [E] at H
    change v<n ∧ r i=v at H
    simp only [Option.some.injEq,H.2]

/-- For a branch with guessed small demands and special-radius profile,
    the DP fee is a constant. The last guard is a single affine inequality
    in the actual special radii and symbolic tail demands. -/
theorem profilePackingExact {m q s t D p : ℕ}
    {r : Fin q→ℕ} (R : ∀ i,r i<m) (I : Function.Injective r)
    (d : Profile s) (e : Profile t) (top : ∀ i, d i ≤ D)
    (sig : Fin q→Option ℕ) (P : RadiusProfileOK (min m (D/2+s+q)) sig r)
    (K : t ≤ p+1)
    (cut : t ≤ 1 ∨
      ∀ i, (2^findExponent p (q+∑ j, (d j).sqrt))^2 ≤ e i) :
    Fit (reserved R) (List.ofFn d ++ List.ofFn e) ↔
    ∃ cost, solve m q D (lowBlocked sig) d = some cost ∧
      (cost : ℤ) + (∑ i, (2*(r i : ℤ)+1)) + (∑ i, (e i : ℤ)) ≤ (m : ℤ)^2 := by
  have C := card_reserved R I
  let Q := q+∑ j, (d j).sqrt
  have A : (reserved R).card + (∑ i, (d i).sqrt) ≤ Q := by rw [C]
  have V : t ≤ 1 ∨ admissible (t-1) Q (findExponent p Q) ∧
      ∀ i, (2^findExponent p Q)^2 ≤ e i :=
    cut.imp id (fun J => ⟨admissible_mono (by omega) le_rfl (findExponent_valid p Q),J⟩)
  rw [fit_with_dp (reserved R) d e C.le top A V]
  have W := solve_same_blocked d m q D (lowBlocked_agree R sig P)
  rw [W]
  apply exists_congr
  intro cost
  apply and_congr_right
  intro _
  rw [← reserved_mass R I]
  exact_mod_cast Iff.rfl

#print axioms lowBlocked_agree
#print axioms profilePackingExact
end BurningVerified.Symbolic
