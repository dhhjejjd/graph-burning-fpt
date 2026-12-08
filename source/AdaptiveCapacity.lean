import CapacityList
import CapacityPolicy

namespace BurningVerified.CapacityList
open Corridors BurningPartition
open scoped BigOperators
set_option linter.unusedSectionVars false

/-- Records only the explicitly allocated prefix. Demand list entries
    after the slot schedule ends are intentionally not assigned here. -/
inductive Prefix {m : ℕ} : RSet m → List ℕ → List ℕ → List (RSet m) → RSet m → Prop
  | nil (S : RSet m) (ds : List ℕ) : Prefix S ds [] [] S
  | cons {S A T : RSet m} {d cap : ℕ} {ds caps : List ℕ} {blocks : List (RSet m)}
      (avoid : Disjoint A S) (enough : d ≤ mass A) (small : A.card ≤ cap)
      (later : Prefix (S∪A) ds caps blocks T) :
      Prefix S (d::ds) (cap::caps) (A::blocks) T

theorem Prefix.block_count {m} {S T : RSet m} {ds caps blocks}
    (cert : Prefix S ds caps blocks T) : blocks.length = caps.length := by
  induction cert <;> simp [*]

theorem Prefix.card_bound {m} {S T : RSet m} {ds caps blocks}
    (cert : Prefix S ds caps blocks T) : T.card ≤ S.card + caps.sum := by
  induction cert with
  | nil => simp
  | @cons S A T d cap ds caps blocks avoid enough small _ ih =>
    have C := Finset.card_union_le S A
    simp only [List.sum_cons]
    omega

theorem Prefix.mass_eq {m} {S T : RSet m} {ds caps blocks}
    (cert : Prefix S ds caps blocks T) : mass T = mass S + (blocks.map mass).sum := by
  induction cert with
  | nil => simp
  | cons avoid enough small _ ih =>
    rw [ih,mass_union avoid.symm]
    simp only [List.map_cons,List.sum_cons,Nat.add_assoc]

theorem can_advance_bound {m p} (P : Policy p) {Q : ℕ} {S A : RSet m}
    (h : S.card ≤ Q) (a : A.card ≤ P.cap Q) : (S∪A).card ≤ P.next Q :=
  (Finset.card_union_le S A).trans (Nat.add_le_add h a)

theorem Prefix.finish_iff {m} {S T : RSet m} {ds caps blocks}
    (cert : Prefix S ds caps blocks T) :
    (ds.drop caps.length).sum ≤ freeMass T ↔
      (ds.drop caps.length).sum + mass S + (blocks.map mass).sum ≤ m^2 := by
  have h := mass_le T
  have E := cert.mass_eq
  unfold freeMass
  omega

/-- The deterministic mixed schedule is complete and sound for sorted
    demands. Only the bounded prefix requires radial ownership witnesses;
    the suffix requires one total-capacity inequality. -/
theorem adaptive_sorted_iff {m p : ℕ} (P : Policy p)
    (S : RSet m) (Q : ℕ) (ds : List ℕ)
    (hQ : S.card ≤ Q) (hP : ds.length ≤ p+1)
    (ordered : ds.Pairwise (· ≤ ·)) :
    Fit S ds ↔
    ∃ blocks T, Prefix S ds (P.schedule Q ds) blocks T ∧
      (ds.drop (P.schedule Q ds).length).sum ≤ freeMass T := by
  induction ds generalizing S Q with
  | nil =>
    constructor
    · intro _
      exact ⟨[],S,Prefix.nil S [],by simp⟩
    · intro _
      exact .nil _
  | cons d ds ih =>
    obtain ⟨sortedHead,sortedTail⟩ := List.pairwise_cons.mp ordered
    have p' : ds.length ≤ p := by simp only [List.length_cons] at hP; omega
    have tp : ds.length ≤ p+1 := by omega
    by_cases small : d < P.cut Q
    · simp only [Policy.schedule.eq_2,if_pos small,List.length_cons,List.drop_succ_cons]
      constructor
      · intro F
        cases F with
        | @cons _ A _ _ avoid enough tail =>
          obtain ⟨B,sub,cover,b⟩ := thin_small_cover A d enough
          have b' : B.card ≤ P.cap Q := by
            exact b.trans (Nat.sqrt_le_sqrt (by omega : d ≤ P.cut Q-1))
          have fit' := tail.relax (Finset.union_subset_union (show S ⊆ S from le_rfl) sub)
          obtain ⟨rest,T,place,tt⟩ := (ih (S∪B) (P.next Q) (can_advance_bound P hQ b') tp sortedTail).mp fit'
          exact ⟨B::rest,T,Prefix.cons (avoid.mono_left sub) cover b' place,tt⟩
      · rintro ⟨blocks,T,cert,last⟩
        cases cert with
        | @cons _ B _ _ _ _ _ _ avoid cover b rest =>
          exact .cons avoid cover ((ih (S∪B) (P.next Q) (can_advance_bound P hQ b) tp sortedTail).mpr
            ⟨_,T,rest,last⟩)
    · simp only [Policy.schedule.eq_2,if_neg small,List.length_nil,List.drop_zero]
      constructor
      · intro F
        exact ⟨[],S,Prefix.nil S (d::ds),F.budget⟩
      · rintro ⟨blocks,T,cert,budget⟩
        cases cert
        have A : admissible ds.length S.card (P.exponent Q) := admissible_mono p' hQ (P.valid Q)
        apply large_fit S d ds (P.exponent Q) A _ budget
        intro e he
        change P.cut Q ≤ e
        rcases List.mem_cons.mp he with rfl | he
        · omega
        · exact (by omega : P.cut Q≤d).trans (sortedHead e he)

def orderedDemands (ds : List ℕ) : List ℕ := ds.mergeSort (fun a b => decide (a≤b))

theorem orderedDemands_perm (ds : List ℕ) : (orderedDemands ds).Perm ds :=
  List.mergeSort_perm _ _

theorem orderedDemands_sorted (ds : List ℕ) : (orderedDemands ds).Pairwise (·≤·) := by
  unfold orderedDemands
  simpa only [decide_eq_true_eq] using
    (List.pairwise_mergeSort (le:=fun a b : ℕ => decide (a≤b))
      (fun a b c ab bc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by rcases le_total a b with h | h <;> simp [h]) ds)

/-- No supplied sorting witness or upper parameter is needed. The final
    inequality uses only addition and the explicit slot charges. -/
theorem adaptive_capacity_iff {m : ℕ} (S : RSet m) (ds : List ℕ) :
    let es := orderedDemands ds
    let P := verifiedPolicy (ds.length-1)
    let caps := P.schedule S.card es
    Fit S ds ↔ ∃ blocks T, Prefix S es caps blocks T ∧
      (es.drop caps.length).sum + mass S + (blocks.map mass).sum ≤ m^2 := by
  let es := orderedDemands ds
  have same : es.Perm ds := orderedDemands_perm ds
  have sorted := orderedDemands_sorted ds
  have cnt : es.length ≤ ds.length-1+1 := by rw [same.length_eq]; omega
  let P := verifiedPolicy (ds.length-1)
  have L := adaptive_sorted_iff P S S.card es le_rfl cnt sorted
  constructor
  · intro f
    obtain ⟨blocks,T,H,B⟩ := L.mp (f.permute same.symm)
    exact ⟨blocks,T,H,H.finish_iff.mp B⟩
  · rintro ⟨blocks,T,H,B⟩
    exact (L.mpr ⟨blocks,T,H,H.finish_iff.mpr B⟩).permute same

#print axioms Prefix.mass_eq
#print axioms adaptive_sorted_iff
#print axioms adaptive_capacity_iff
end BurningVerified.CapacityList
