import BandTail
import BandCounts
import CompactCutoff

namespace BurningVerified.CapacityList
open scoped BigOperators
open BurningPartition BurningBand

theorem findExponent_le_admissible (p q n : ℕ) (A : admissible p q n) :
    findExponent p q ≤ n := by
  let xs := List.range (explicitBound p q+1)
  have H : xs.Pairwise (· ≤ ·) := List.pairwise_lt_range.imp Nat.le_of_lt
  by_cases M : n ≤ explicitBound p q
  · obtain ⟨i,E,L⟩ := find_le_candidate xs (fun i => decide (admissible p q i)) H n
      (List.mem_range.mpr (by omega)) (decide_eq_true A)
    unfold findExponent
    change ((xs.find? _).getD _) ≤ n
    rw [E]
    exact L
  · exact (by
      unfold findExponent
      change ((xs.find? _).getD _) ≤ n
      cases E : xs.find? (fun n => decide (admissible p q n)) with
      | none => simp only [Option.getD_none]; omega
      | some i =>
        simp only [Option.getD_some]
        have I := List.mem_range.mp (List.mem_of_find?_eq_some E)
        omega)

theorem cutoff_growth (p q d : ℕ) (L : d < (2^findExponent p q)^2) :
    findExponent p (q+d.sqrt) ≤ findExponent p q+3 := by
  let n := findExponent p q
  let x : ℕ := 2^n
  have A : admissible p q n := findExponent_valid _ _
  rcases A with ⟨X,U,V⟩
  change 16 ≤ 2*x at X
  change 8*(p+1+q+1) ≤ 2*x at U
  change 2*(q+p*(24*(n+1)+1))+2 < (2*x)/4 at V
  have N : 3 ≤ n := by
    by_contra! N
    have Z : x ≤ 4 := (Nat.pow_le_pow_iff_right (by decide)).mpr (by omega : n≤2)
    omega
  have sq : d.sqrt^2 ≤ d := by simpa [pow_two] using Nat.sqrt_le' d
  have B : d.sqrt ≤ x := by
    by_contra! B
    have Z := Nat.pow_le_pow_left B.le 2
    change d < x^2 at L
    omega
  have P : 144*p ≤ 2*(q+p*(24*(n+1)+1))+2 := by
    have Z := Nat.mul_le_mul_left p (show 96 ≤ 24*(n+1)+1 by omega)
    omega
  apply findExponent_le_admissible
  change admissible p (q+d.sqrt) (n+3)
  have E : 2*2^(n+3) = 16*x := by
    rw [Nat.pow_add]
    norm_num
    dsimp [x]
    omega
  have W : p*(24*(n+3+1)+1) = p*(24*(n+1)+1)+72*p := by ring
  unfold admissible
  rw [E,W]
  omega

/-- Record the deterministic prefix, stopping before a singleton tail as
    its allocation needs no high-demand cutoff. Update holes by the exact
    per-demand square-root bound, not by the wider threshold bound. -/
def splitBands (p : ℕ) :
    ℕ → List ℕ → List ℕ × List ℕ × ℕ
  | Q, [] => ([],[],Q)
  | Q, [d] => ([],[d],Q)
  | Q, d::e::ds =>
    if d < (2^findExponent p Q)^2 then
      let a := splitBands p (Q+d.sqrt) (e::ds)
      (d::a.1,a.2.1,a.2.2)
    else ([],d::e::ds,Q)

theorem splitBands_spec (p Q : ℕ) (ds : List ℕ)
    (ordered : ds.Pairwise (·≤·)) (bound : ds.length ≤ p+1) :
    let (small,tail,R) := splitBands p Q ds
    ds = small ++ tail ∧ R = Q + (small.map Nat.sqrt).sum ∧
      (tail.length ≤ 1 ∨ admissible (tail.length-1) R (findExponent p R) ∧
        ∀ d ∈ tail, (2^findExponent p R)^2 ≤ d) ∧
      (∀ d ∈ small, d < (2^(findExponent p Q+3*ds.length))^2) := by
  induction ds generalizing Q with
  | nil => simp [splitBands]
  | cons d ds ih =>
    cases ds with
    | nil => simp [splitBands]
    | cons e ds =>
      by_cases small : d < (2^findExponent p Q)^2
      · simp only [splitBands,if_pos small]
        dsimp

        let a := splitBands p (Q+d.sqrt) (e::ds)
        have K := ih (Q+d.sqrt) (List.pairwise_cons.mp ordered).2
          (by simp only [List.length_cons] at bound ⊢; omega)
        change e::ds = a.1 ++ a.2.1 ∧ a.2.2 = Q+d.sqrt+(a.1.map Nat.sqrt).sum ∧ _ at K
        obtain ⟨E,U,V,T⟩ := K
        change d::e::ds = (d::a.1) ++ a.2.1 ∧
          a.2.2 = Q+((d::a.1).map Nat.sqrt).sum ∧ _ ∧ _
        refine ⟨by rw [List.cons_append,← E],by simp [U,Nat.add_assoc],V,?_⟩
        intro x X
        have N : findExponent p (Q+d.sqrt)+3*(e::ds).length ≤
            findExponent p Q+3*(d::e::ds).length := by
          have H := cutoff_growth p Q d small
          simp only [List.length_cons]
          omega
        rcases List.mem_cons.mp X with rfl | X
        · exact small.trans_le (Nat.pow_le_pow_left
            ((Nat.pow_le_pow_iff_right (by decide)).mpr (by omega)) _)
        · exact (T x X).trans_le (Nat.pow_le_pow_left
            ((Nat.pow_le_pow_iff_right (by decide)).mpr N) _)
      · simp only [splitBands,if_neg small,List.nil_append,List.map_nil,List.sum_nil,
          Nat.add_zero,true_and,List.not_mem_nil,IsEmpty.forall_iff,
          forall_const,and_true]
        refine Or.inr ⟨admissible_mono (by simp only [List.length_cons] at bound ⊢; omega)
          le_rfl (findExponent_valid p Q),?_⟩
        intro x X
        rcases List.mem_cons.mp X with rfl | X
        · omega
        · exact (not_lt.mp small).trans ((List.pairwise_cons.mp ordered).1 _ X)

def profileOf (ds : List ℕ) : Profile ds.length := fun i => ds[i.val]

theorem of_profileOf (ds : List ℕ) : List.ofFn (profileOf ds) = ds := @List.ofFn_getElem ℕ ds

theorem sqrt_profileOf (ds : List ℕ) :
    (∑ i, (profileOf ds i).sqrt) = (ds.map Nat.sqrt).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (Nat.sqrt ∘ profileOf ds)).sum = _
  rw [← List.map_ofFn,of_profileOf]

def packingDP {m : ℕ} (S : RSet m) (ds : List ℕ) : Bool :=
  let es := orderedDemands ds
  let (small,tail,_) := splitBands (es.length-1) S.card es
  match solve m S.card (small.max?.getD 0) (asNat S) (profileOf small) with
  | none => false
  | some c => decide (c+mass S+tail.sum ≤ m^2)

theorem packingDP_exact {m : ℕ} (S : RSet m) (ds : List ℕ) :
    packingDP S ds = true ↔ Fit S ds := by
  let es := orderedDemands ds
  have V := orderedDemands_perm ds
  let p := es.length-1
  obtain ⟨a,t,Q,E⟩ : ∃ a t Q, splitBands p S.card es = (a,t,Q) := by
    rcases z : splitBands p S.card es with ⟨a,t,Q⟩
    exact ⟨a,t,Q,rfl⟩
  have N : es.length ≤ p+1 := by dsimp [p]; omega
  have T := splitBands_spec p S.card es (orderedDemands_sorted _) N
  rw [E] at T
  obtain ⟨Z,R,U,_⟩ := T
  have D : ∀ i, profileOf a i ≤ a.max?.getD 0 := by
    intro i
    exact List.le_max?_getD_of_mem (List.getElem_mem i.isLt)
  have H : S.card + (∑ i, (profileOf a i).sqrt) ≤ Q := by rw [sqrt_profileOf,R]
  have B : t.length ≤ 1 ∨ admissible (t.length-1) Q (findExponent p Q) ∧
      ∀ i, (2^findExponent p Q)^2 ≤ profileOf t i :=
    U.imp id (fun ⟨A,C⟩ => ⟨A,fun i => C _ (List.getElem_mem i.isLt)⟩)
  have W := fit_with_dp S (profileOf a) (profileOf t) le_rfl D H B
  rw [of_profileOf,of_profileOf,←Z,←List.sum_ofFn,of_profileOf] at W
  unfold packingDP
  dsimp only
  rw [show splitBands ((orderedDemands ds).length-1) S.card (orderedDemands ds) = _ from E]
  change (match solve m S.card (a.max?.getD 0) (asNat S) (profileOf a) with
    | none => false | some c => decide (c+mass S+t.sum ≤ m^2)) = true ↔ Fit S ds
  have W' : Fit S ds ↔ Fit S es := ⟨fun H => H.permute V.symm,fun H => H.permute V⟩
  rw [W',W]
  cases G : solve m S.card (a.max?.getD 0) (asNat S) (profileOf a) <;> simp

#print axioms cutoff_growth
#print axioms splitBands_spec
#print axioms packingDP_exact
end BurningVerified.CapacityList
