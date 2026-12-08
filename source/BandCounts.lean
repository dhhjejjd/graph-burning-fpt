import BandDP
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

namespace BurningBand
open scoped BigOperators

theorem prune_keys_nodup {s} (rs : List (Row s)) : ((prune rs).map Prod.fst).Nodup := by
  unfold prune
  rw [List.map_filterMap]
  apply List.Pairwise.filterMap _ _ (List.nodup_dedup _)
  intro a b N x E y F
  cases A : best (labels rs a) <;> cases B : best (labels rs b) <;> simp_all

theorem rows_keys_nodup {s} (d : Profile s) (H : Finset ℕ) (n : ℕ) :
    ((rows d H n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows]
    split
    · exact ih
    · exact prune_keys_nodup _

theorem key_bounded {s} (d : Profile s) (H : Finset ℕ) (n : ℕ)
    (x : Profile s) (hx : x ∈ (rows d H n).map Prod.fst) (i : Fin s) : x i ≤ d i := by
  obtain ⟨⟨_,c⟩,M,rfl⟩ := List.mem_map.mp hx
  obtain ⟨F,_,E,_⟩ := (rows_hit d H n _ c).mp ⟨c,M,le_rfl⟩
  rw [← E]
  exact Nat.min_le_left _ _

theorem rows_count {s} (d : Profile s) (H : Finset ℕ) (n : ℕ) :
    (rows d H n).length ≤ ∏ i, (d i+1) := by
  classical
  let ks := (rows d H n).map Prod.fst
  let Z : Profile s → (∀ i, Fin (d i+1)) :=
    fun x i => ⟨min (x i) (d i),Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have inj : Set.InjOn Z (↑ks.toFinset : Set (Profile s)) := by
    intro x X y Y E
    have X' : x ∈ ks := List.mem_toFinset.mp X
    have Y' : y ∈ ks := List.mem_toFinset.mp Y
    funext i
    have L := congrArg Fin.val (congrFun E i)
    change min (x i) (d i) = min (y i) (d i) at L
    rwa [Nat.min_eq_left (key_bounded _ _ _ _ X' i),
      Nat.min_eq_left (key_bounded _ _ _ _ Y' i)] at L
  have C := Finset.card_le_card_of_injOn Z
    (by intro x _; exact Finset.mem_univ (Z x)) inj
  rw [List.toFinset_card_of_nodup (rows_keys_nodup _ _ _), List.length_map,
    Finset.card_univ, Fintype.card_pi] at C
  simpa using C

theorem extend_count {s} (d : Profile s) (r : ℕ) (rs : List (Row s)) :
    (extend d r rs).length = rs.length * (s+1) := by
  simp only [extend,List.length_append,List.length_flatMap,List.length_map,List.length_finRange]
  rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_succ,Nat.add_comm]

theorem proposals_count {s} (d : Profile s) (H : Finset ℕ) (n : ℕ) :
    (extend d n (rows d H n)).length ≤ (∏ i, (d i+1))*(s+1) := by
  rw [extend_count]
  exact Nat.mul_le_mul_right _ (rows_count d H n)

/-- Special radii outside the band never affect the computed minimum. -/
theorem rows_same_blocked {s} (d : Profile s) {H H' : Finset ℕ} (n : ℕ)
    (A : ∀ r<n, r ∈ H ↔ r ∈ H') : rows d H n = rows d H' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rows,rows,ih (fun r R => A r (by omega))]
    simp only [A n (Nat.lt_succ_self n)]

theorem solve_same_blocked {s} (d : Profile s) {H H' : Finset ℕ} (m q D : ℕ)
    (A : ∀ r<min m (D/2+s+q), r ∈ H ↔ r ∈ H') :
    solve m q D H d = solve m q D H' d := by
  unfold solve
  rw [rows_same_blocked _ _ A]

#print axioms rows_count
#print axioms proposals_count
#print axioms solve_same_blocked
end BurningBand
