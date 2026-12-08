import BoundedSearch
import HybridBisect

namespace BurningVerified.Named
open Lean ReplayJson HistoryIO HistoryEngine Symbolic.Refute

inductive AdaptiveUpper where
  | names (xs : List String)
  | model (M : ModelCert)

def AdaptiveUpper.Valid (U : AdaptiveUpper) (A : RawInput) (H : 0<A.names.size) (k : ℕ) : Prop :=
  match U with
  | .names xs => (withBudget A k).checkNames xs=true
  | .model M => AcceptedAt A H k M

def AdaptiveUpper.reify (U : AdaptiveUpper) (A : RawInput) (H : 0<A.names.size) (k : ℕ) :
    Except String (List String) :=
  match U with
  | .names xs => .ok xs
  | .model M => ((withBudget A k).compress H).modelHistory M A.names.size

theorem AdaptiveUpper.reify_checked (U : AdaptiveUpper) (A : RawInput)
    (H : 0<A.names.size) (k : ℕ) (K : k≤A.names.size) (P : U.Valid A H k) :
    ∃ xs, U.reify A H k=.ok xs ∧ (withBudget A k).checkNames xs=true := by
  cases U with
  | names xs => exact ⟨xs,rfl,P⟩
  | model M =>
    obtain ⟨xs,E⟩ := modelHistory_total_at A H k K M P
    exact ⟨xs,E,((withBudget A k).compress H).modelHistory_valid M A.names.size xs E⟩

inductive AdaptiveLower where
  | tiny
  | pair
  | four
  | hybrid (W : LowerWitness)

def AdaptiveLower.check (L : AdaptiveLower) (A : RawInput) (k : ℕ) : Bool :=
  match L with
  | .tiny => if k≤2 then (A.solveTiny k).isNone else false
  | .pair => A.pairBlocks k Finset.univ
  | .four => if k=4 then (A.solveBounded 4).isNone else false
  | .hybrid W => W.check A k

theorem AdaptiveLower.sound (L : AdaptiveLower) (A : RawInput) (k : ℕ)
    (E : L.check A k=true) : ¬burns A k := by
  cases L with
  | tiny =>
    by_cases B : k≤2
    · have C : A.solveTiny k=none := by simpa [AdaptiveLower.check,B] using E
      exact (A.solveTiny_empty_iff k).mp C
    · simp [AdaptiveLower.check,B] at E
  | pair => exact A.pairBlocks_sound _ _ E
  | four =>
    by_cases C : k=4
    · subst k
      exact (A.solveBounded_empty_iff 4).mp (by simpa [AdaptiveLower.check] using E)
    · simp [AdaptiveLower.check,C] at E
  | hybrid W => exact W.sound A k E

abbrev AdaptivePrior (A : RawInput) (lo : ℕ) (L : AdaptiveLower) :=
  lo=0 ∨ L.check A (lo-1)=true

def adaptiveProbe (A : RawInput) (H : 0<A.names.size) (k : ℕ) :
    (AdaptiveUpper ⊕ AdaptiveLower) × ℕ :=
  if k≤2 then
    (match A.solveTiny k with
     | .some ns => .inl (.names ns)
     | .none => .inr .tiny,0)
  else if k=3 then
    (match A.solveThree with
     | .some ns => .inl (.names ns)
     | .none => .inr .pair,0)
  else
    let P := hybridProbe A H k
    (P.1.map AdaptiveUpper.model AdaptiveLower.hybrid,P.2)

theorem adaptiveProbe_valid (A : RawInput) (H : 0<A.names.size) (k : ℕ) :
    match (adaptiveProbe A H k).1 with
    | .inl U => U.Valid A H k
    | .inr L => L.check A k=true := by
  unfold adaptiveProbe
  by_cases B : k≤2
  · simp only [if_pos B]
    cases E : A.solveTiny k with
    | none => simp [AdaptiveLower.check,E,B]
    | some ns => exact A.solveTiny_checked k ns E
  · simp only [if_neg B]
    by_cases D : k=3
    · subst k
      simp only [if_pos rfl]
      cases E : A.solveThree with
      | none => exact A.pairBlocks_three.mpr (A.solveThree_empty_iff.mp E)
      | some ns => exact A.solveThree_checked ns E
    · simp only [if_neg D]
      have V := hybridProbe_valid A H k
      cases E : (hybridProbe A H k).1 <;> rw [E] at V <;> exact V

theorem adaptiveProbe_cost (A : RawInput) (H : 0<A.names.size) (k : ℕ) :
    (adaptiveProbe A H k).2≤1 := by
  unfold adaptiveProbe
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · exact hybridProbe_cost A H k

theorem adaptiveProbe_small (A : RawInput) (H : 0<A.names.size) (k : ℕ) (K : k≤3) :
    (adaptiveProbe A H k).2=0 := by
  unfold adaptiveProbe
  by_cases B : k≤2
  · simp [B]
  · have C : k=3 := by omega
    simp [B,C]

structure AdaptiveSearch where
  rounds : ℕ
  upper : AdaptiveUpper
  lower : AdaptiveLower
  probes : ℕ
  hardCalls : ℕ

def adaptiveBisect (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : AdaptiveUpper) (lower : AdaptiveLower) : AdaptiveSearch :=
  if D : lo<hi then
    let mid := lo+(hi-lo)/2
    let P := adaptiveProbe A H mid
    let R := match P.1 with
      | .inl U => adaptiveBisect A H lo mid U lower
      | .inr L => adaptiveBisect A H (mid+1) hi upper L
    {R with probes := R.probes+1, hardCalls := R.hardCalls+P.2}
  else ⟨hi,upper,lower,0,0⟩
termination_by hi-lo
decreasing_by all_goals omega

theorem adaptiveBisect_valid (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : AdaptiveUpper) (lower : AdaptiveLower) (B : lo≤hi)
    (U : upper.Valid A H hi) (L : AdaptivePrior A lo lower) :
    let c := adaptiveBisect A H lo hi upper lower
    lo≤c.rounds ∧ c.rounds≤hi ∧ c.upper.Valid A H c.rounds ∧
    AdaptivePrior A c.rounds c.lower ∧ c.hardCalls≤c.probes := by
  rw [adaptiveBisect]
  by_cases D : lo<hi
  · simp only [dif_pos D]
    let mid := lo+(hi-lo)/2
    have W : lo≤mid := by dsimp [mid]; omega
    have V : mid<hi := by dsimp [mid]; omega
    have W1 : mid-lo<hi-lo := by omega
    have W2 : hi-(mid+1)<hi-lo := by omega
    have Z := adaptiveProbe_valid A H mid
    have Cost := adaptiveProbe_cost A H mid
    cases E : (adaptiveProbe A H mid).1 with
    | inl M =>
      rw [E] at Z
      obtain ⟨A1,A2,A3,A4,A5⟩ := adaptiveBisect_valid A H lo mid M lower W Z L
      simp only [show lo+(hi-lo)/2=mid from rfl,E]
      exact ⟨A1,A2.trans V.le,A3,A4,by omega⟩
    | inr N =>
      rw [E] at Z
      have K : AdaptivePrior A (mid+1) N := Or.inr (by simpa using Z)
      obtain ⟨A1,A2,A3,A4,A5⟩ := adaptiveBisect_valid A H (mid+1) hi upper N (by omega) U K
      simp only [show lo+(hi-lo)/2=mid from rfl,E]
      exact ⟨by omega,A2,A3,A4,by omega⟩
  · have X : lo=hi := by omega
    subst lo
    simp [U,L]
termination_by hi-lo

theorem adaptiveBisect_probes_bound (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : AdaptiveUpper) (lower : AdaptiveLower) (b : ℕ) (B : hi-lo<2^b) :
    (adaptiveBisect A H lo hi upper lower).probes≤b := by
  induction b generalizing lo hi upper lower with
  | zero =>
    have E : ¬lo<hi := by simp at B; omega
    rw [adaptiveBisect,dif_neg E]
  | succ b ih =>
    rw [adaptiveBisect]
    by_cases D : lo<hi
    · simp only [dif_pos D]
      let mid := lo+(hi-lo)/2
      have U : mid-lo<2^b := by rw [Nat.pow_succ] at B; dsimp [mid]; omega
      have L : hi-(mid+1)<2^b := by rw [Nat.pow_succ] at B; dsimp [mid]; omega
      cases E : (adaptiveProbe A H mid).1 with
      | inl M =>
        simp only [show lo+(hi-lo)/2=mid from rfl,E]
        exact Nat.add_le_add_right (ih lo mid M lower U) 1
      | inr N =>
        simp only [show lo+(hi-lo)/2=mid from rfl,E]
        exact Nat.add_le_add_right (ih (mid+1) hi upper N L) 1
    · rw [dif_neg D]
      exact Nat.zero_le _

theorem adaptiveBisect_small (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : AdaptiveUpper) (lower : AdaptiveLower) (J : hi≤4) :
    (adaptiveBisect A H lo hi upper lower).hardCalls=0 := by
  rw [adaptiveBisect]
  by_cases D : lo<hi
  · simp only [dif_pos D]
    let mid := lo+(hi-lo)/2
    have V : mid<hi := by dsimp [mid]; omega
    have W1 : mid-lo<hi-lo := by omega
    have W2 : hi-(mid+1)<hi-lo := by omega
    have T := adaptiveProbe_small A H mid (by omega)
    cases E : (adaptiveProbe A H mid).1 with
    | inl M =>
      simp only [show lo+(hi-lo)/2=mid from rfl,E,T,Nat.add_zero]
      exact adaptiveBisect_small A H lo mid M lower (by omega)
    | inr N =>
      simp only [show lo+(hi-lo)/2=mid from rfl,E,T,Nat.add_zero]
      exact adaptiveBisect_small A H (mid+1) hi upper N J
  · rw [dif_neg D]
termination_by hi-lo

structure AdaptiveStart where
  lo : ℕ
  hi : ℕ
  upper : AdaptiveUpper
  lower : AdaptiveLower
  probes : ℕ

def adaptiveStart (A : RawInput) : AdaptiveStart :=
  let init := AdaptiveUpper.names ((directIndices A).map (fun i => A.names[i]))
  if 3<A.names.size then
    match A.solveThree with
    | some xs => ⟨0,3,.names xs,.tiny,1⟩
    | none => ⟨4,A.names.size,init,.pair,1⟩
  else ⟨0,A.names.size,init,.tiny,0⟩

theorem adaptiveStart_valid (A : RawInput) (H : 0<A.names.size) :
    let t := adaptiveStart A
    t.lo≤t.hi ∧ t.hi≤A.names.size ∧ t.upper.Valid A H t.hi ∧
    AdaptivePrior A t.lo t.lower ∧ t.probes≤1 := by
  unfold adaptiveStart
  by_cases Z : 3<A.names.size
  · simp only [if_pos Z]
    cases E : A.solveThree with
    | none => exact ⟨Nat.succ_le_of_lt Z,le_rfl,direct_names_checked A,
        Or.inr (A.pairBlocks_three.mpr (A.solveThree_empty_iff.mp E)),le_rfl⟩
    | some xs => exact ⟨Nat.zero_le _,Z.le,A.solveThree_checked xs E,Or.inl rfl,le_rfl⟩
  · simp only [if_neg Z]
    exact ⟨Nat.zero_le _,le_rfl,direct_names_checked A,Or.inl rfl,by decide⟩

theorem adaptiveStart_small (A : RawInput) (B : burns A 3) : (adaptiveStart A).hi≤3 := by
  unfold adaptiveStart
  by_cases Z : 3<A.names.size
  · simp only [if_pos Z]
    cases E : A.solveThree with
    | none => exact ((A.solveThree_empty_iff.mp E) B).elim
    | some xs => exact le_rfl
  · simpa [Z] using Nat.le_of_not_gt Z

#print axioms AdaptiveUpper.reify_checked
#print axioms adaptiveProbe_valid
#print axioms adaptiveBisect_valid
#print axioms adaptiveBisect_small
#print axioms adaptiveStart_valid
end BurningVerified.Named
