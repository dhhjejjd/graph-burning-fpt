import MediumExact
import BandPackingILP
import CompactCutoff

namespace BurningVerified.CapacityList
open BurningBand BurningPartition
open scoped BigOperators

def tinyLimit (p q : ℕ) : ℕ := (64*(p+q+1))^2
def tripleHoles (p q : ℕ) : ℕ := q+p*(64*(p+q+1)+3)
def tailLimit (p q : ℕ) : ℕ :=
  max (tinyLimit p q) ((2^findExponent p (tripleHoles p q))^2)

theorem tinyLimit_enough (p q : ℕ) : 16*(tripleHoles p q+1) ≤ tinyLimit p q := by
  let x := p+q+1
  have X : 1 ≤ x := by dsimp [x]; omega
  have P : p≤x := by dsimp [x]; omega
  have Q : q+1≤x := by dsimp [x]; omega
  have Z := Nat.mul_le_mul_right (64*x+3) P
  have R := Nat.mul_le_mul_left x X
  change 16*(q+p*(64*x+3)+1)≤(64*x)^2
  nlinarith

theorem tailLimit_polynomial (p q : ℕ) :
    tailLimit p q ≤ max (tinyLimit p q) ((4096*(p+tripleHoles p q+2)^2)^2) := by
  unfold tailLimit
  apply max_le_max le_rfl
  apply Nat.pow_le_pow_left _ 2
  have H := chosen_cutoff_quadratic p (tripleHoles p q)
  omega

theorem tiny_sqrt_le {p q d : ℕ} (H : d < tinyLimit p q) :
    d.sqrt≤64*(p+q+1) := by
  have J := Nat.sqrt_le_sqrt H.le
  simpa [tinyLimit] using J

/-- Fixed tiny/middle/large split. The medium demand values are never
    external choices of the arithmetic compiler: only their interval
    and their contribution to this one total-capacity guard matter. -/
theorem fit_three_band {m p q s : ℕ} (S : RSet m) (small : BurningBand.Profile s) (mid tail : List ℕ)
    (Q : S.card≤q) (C : s+mid.length+tail.length≤p) (horizon : tailLimit p q≤m)
    (low : ∀ i, small i < tinyLimit p q)
    (medium : ∀ d∈mid, tinyLimit p q ≤ d ∧ d < tailLimit p q)
    (large : ∀ d∈tail, tailLimit p q ≤ d) :
    Fit S (List.ofFn small ++ mid ++ tail) ↔
      ∃ fee, solve m q (tinyLimit p q) (asNat S) small = some fee ∧
        fee + mass S + mid.sum + tail.sum ≤ m^2 := by
  have A : ∀ i, small i ≤ tinyLimit p q := fun i => (low i).le
  have E : List.ofFn (profileOf (mid++tail)) = mid++tail := of_profileOf _
  rw [List.append_assoc,←E,split_append]
  rw [E]
  constructor
  · rintro ⟨O,V,J,K,L⟩
    have F := (NatValid_iff S small O).mpr ⟨V,J,K⟩
    have Q' : (asNat S).card≤q := by simpa [asNat] using Q
    obtain ⟨fee,H,B⟩ := (solve_bounded Q' A _).mpr ⟨_,F,le_rfl⟩
    have W := L.budget
    have R := mass_le (Corridors.unavailable S O)
    have M : mass (Corridors.unavailable S O) = mass S+∑ i, mass (O i) :=
      Corridors.unavailable_weight S O V J
    rw [freeMass,M,List.sum_append] at W
    rw [M] at R
    simp only [cost,mass_asNat] at B
    exact ⟨fee,H,by omega⟩
  · rintro ⟨fee,H,B⟩
    obtain ⟨O,V,J,K,U,W⟩ := pull_minimum S small Q A H
    let B0 := Corridors.unavailable S O
    let cap := 64*(p+q+1)
    have D : (∑ i : Fin s, (small i).sqrt) ≤ s*cap := by
      calc
        _ ≤ ∑ _i : Fin s, cap := Finset.sum_le_sum (fun i _ => tiny_sqrt_le (low i))
        _ = _ := by simp
    have Hc : B0.card ≤ S.card+∑ i, (small i).sqrt := Corridors.unavailable_card_bound _ _ _ U
    have L : B0.card+3*mid.length ≤ tripleHoles p q := by
      have Sx := Nat.mul_le_mul_right cap (by omega : s≤p)
      have Sy := Nat.mul_le_mul_left 3 (by omega : mid.length≤p)
      unfold tripleHoles
      change B0.card+3*mid.length ≤ q+p*(cap+3)
      rw [Nat.mul_add]
      omega
    have Dmid (d : ℕ) (D : d ∈ mid) : 16*(tripleHoles p q+1)≤d ∧ d<m :=
      ⟨(tinyLimit_enough p q).trans (medium d D).1,(medium d D).2.trans_le horizon⟩
    obtain ⟨T,Th,Tmass,attach⟩ := medium_list B0 mid L Dmid
    have Ht : T.card≤tripleHoles p q := Th.trans L
    have W0 : mass B0=mass S+fee := by
      have R : mass B0 = mass S+∑ i, mass (O i) := Corridors.unavailable_weight S O V J
      rwa [W] at R
    have Ft : tail.sum ≤ freeMass T := by
      rw [freeMass,Tmass,W0]
      omega
    refine ⟨O,V,J,K,attach tail ?_⟩
    cases tail with
    | nil => exact .nil _
    | cons d ds =>
      have pol := admissible_mono (show ds.length≤p by simp only [List.length_cons] at C; omega)
        Ht (findExponent_valid p (tripleHoles p q))
      apply large_fit T d ds (findExponent p (tripleHoles p q)) pol _ Ft
      intro v V
      exact (Nat.le_max_right _ _).trans (large v V)

#print axioms tinyLimit_enough
#print axioms tailLimit_polynomial
#print axioms fit_three_band
end BurningVerified.CapacityList
