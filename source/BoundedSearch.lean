import TinyDecide

namespace BurningVerified.Volume
open HistoryEngine

abbrev TaggedRow (n : ℕ) := List (Fin n × Finset (Fin n))

/-- Precompute the rows in decreasing radius, including one distinct row
    for every allowed ignition time. -/
def descendingRows {n : ℕ} (edge : Fin n → Fin n → Bool) : ℕ → List (TaggedRow n)
  | 0 => []
  | k+1 => taggedBalls edge k :: descendingRows edge k

/-- Depth-first direct covering search on the raw graph. All descendants
    reuse the row tail, and only the remaining target changes. -/
def residualSearch {n : ℕ} : List (TaggedRow n) → Finset (Fin n) → Option (List (Fin n))
  | [],U => if U=∅ then some [] else none
  | row::rows,U =>
    row.findSome? fun c => (residualSearch rows (U \ c.2)).map (c.1::·)

def listedPlan {V : Type} (default : V) (xs : List V) (i : ℕ) : V :=
  (xs[i]?).getD default

def targetCovers {n : ℕ} (edge : Fin n → Fin n → Bool) (k : ℕ)
    (plan : ℕ → Fin n) (U : Finset (Fin n)) : Prop :=
  ∀ v∈U, ∃ i<k, Ball (fun a b => edge a b=true) (k-i-1) (plan i) v

theorem residualSearch_some {n : ℕ} (edge : Fin n → Fin n → Bool) (z : Fin n)
    (k : ℕ) (U : Finset (Fin n)) (xs : List (Fin n))
    (H : residualSearch (descendingRows edge k) U=some xs) :
    xs.length=k ∧ targetCovers edge k (listedPlan z xs) U := by
  induction k generalizing U xs with
  | zero =>
    by_cases E : U=∅
    · subst U
      simp [descendingRows,residualSearch] at H
      subst xs
      simp [targetCovers]
    · simp [descendingRows,residualSearch,E] at H
  | succ k I =>
    change (taggedBalls edge k).findSome? (fun c =>
      (residualSearch (descendingRows edge k) (U \ c.2)).map (c.1::·))=some xs at H
    obtain ⟨c,C,W⟩ := List.exists_of_findSome?_eq_some H
    have Q := (taggedBall_exact edge k c).mp C
    cases E : residualSearch (descendingRows edge k) (U \ c.2) with
    | none => simp [E] at W
    | some ys =>
      rw [E] at W
      obtain rfl := Option.some.inj W
      obtain ⟨J,Z⟩ := I _ ys E
      refine ⟨by simp [J],?_⟩
      intro v V
      by_cases T : v∈c.2
      · refine ⟨0,by omega,(ballSet_exact edge (fun _ _ => Iff.rfl) ..).mp ?_⟩
        change v∈ballSet edge c.1 k
        rwa [← Q]
      · obtain ⟨i,P,K⟩ := Z v (Finset.mem_sdiff.mpr ⟨V,T⟩)
        refine ⟨i+1,by omega,?_⟩
        simpa [listedPlan,show k+1-(i+1)-1=k-i-1 by omega] using K

theorem residualSearch_none {n : ℕ} (edge : Fin n → Fin n → Bool)
    (k : ℕ) (U : Finset (Fin n))
    (H : residualSearch (descendingRows edge k) U=none) :
    ∀ plan, ¬targetCovers edge k plan U := by
  induction k generalizing U with
  | zero =>
    intro plan C
    by_cases T : U=∅
    · simp [descendingRows,residualSearch,T] at H
    · obtain ⟨v,V⟩ := Finset.nonempty_iff_ne_empty.mpr T
      obtain ⟨i,I,_⟩ := C v V
      omega
  | succ k I =>
    intro plan C
    let c := (plan 0,ballSet edge (plan 0) k)
    have M : c∈taggedBalls edge k := (taggedBall_exact edge k _).mpr rfl
    have R := List.findSome?_eq_none_iff.mp H _ M
    have E : residualSearch (descendingRows edge k) (U \ c.2)=none := by simpa using R
    apply I _ E (fun i => plan (i+1))
    intro v V
    obtain ⟨W,Q⟩ := Finset.mem_sdiff.mp V
    obtain ⟨i,J,P⟩ := C v W
    cases i with
    | zero => exact (Q ((ballSet_exact edge (fun _ _ => Iff.rfl) ..).mpr P)).elim
    | succ i =>
      refine ⟨i,by omega,?_⟩
      simpa [show k+1-(i+1)-1=k-i-1 by omega] using P

#print axioms residualSearch_some
#print axioms residualSearch_none
end BurningVerified.Volume

namespace BurningVerified.Named
open Lean HistoryEngine Volume

/-- Generic exact raw fixed-budget decision. It is finite for every budget;
    the CLI policy restricts this potentially expensive routine to 0..4. -/
def RawInput.solveBounded (A : RawInput) (k : ℕ) : Option (List String) :=
  if H : 0<A.names.size then
    let edge := arcBool A.arcs
    (residualSearch (descendingRows edge k) Finset.univ).map fun xs =>
      let f := run (List.finRange A.names.size) edge k (listedPlan ⟨0,H⟩ xs)
      (schedule f).map (fun c => A.names[c])
  else some []

theorem RawInput.solveBounded_checked (A : RawInput) (k : ℕ) (ns : List String)
    (S : A.solveBounded k=some ns) : (withBudget A k).checkNames ns=true := by
  unfold RawInput.solveBounded at S
  by_cases H : 0<A.names.size
  · rw [dif_pos H] at S
    cases E : residualSearch (descendingRows (arcBool A.arcs) k) Finset.univ with
    | none => simp [E] at S
    | some xs =>
      simp only [E,Option.map_some] at S
      obtain rfl := Option.some.inj S
      let plan := listedPlan (⟨0,H⟩ : Fin A.names.size) xs
      let f := run (List.finRange A.names.size) (arcBool A.arcs) k plan
      have C := (residualSearch_some (arcBool A.arcs) ⟨0,H⟩ k Finset.univ xs E).2
      have P : coversBudget A.edge k plan := fun v => C v (Finset.mem_univ _)
      obtain ⟨T,L,B⟩ := run_ok (List.finRange A.names.size) (by simp) (arcBool A.arcs)
        (fun _ _ => Iff.rfl) k plan P
      have Len : (schedule f).length=f.t := by
        rw [schedule,List.length_map,List.length_reverse]
        exact legal_length L
      have Stamp : stamp 0 [] (schedule f)=f.past := schedule_stamp L
      refine ((withBudget A k).checkNames_exact _).mpr ⟨schedule f,?_,?_,?_,?_⟩
      · exact A.readNames_roundtrip _
      · change (schedule f).length≤k
        rw [Len]
        exact T
      · change Legal A.edge (schedule f).length (stamp 0 [] (schedule f))
        rw [Len,Stamp]
        exact L
      · change ∀ v, Burned A.edge (schedule f).length (stamp 0 [] (schedule f)) v
        rw [Len,Stamp]
        exact B
  · rw [dif_neg H] at S
    obtain rfl := Option.some.inj S
    apply checkEmpty_sound
    have N : A.names.size=0 := by omega
    simp [checkEmpty,withBudget,Array.isEmpty,N]

theorem RawInput.solveBounded_empty_iff (A : RawInput) (k : ℕ) :
    A.solveBounded k=none ↔ ¬burns A k := by
  constructor
  · intro S
    have H : 0<A.names.size := by
      by_contra H
      rw [RawInput.solveBounded,dif_neg H] at S
      contradiction
    unfold RawInput.solveBounded at S
    rw [dif_pos H] at S
    have N : residualSearch (descendingRows (arcBool A.arcs) k) Finset.univ=none := by simpa using S
    rintro ⟨t,T,h,L,C⟩
    obtain ⟨plan,P⟩ := cover_of_legal (⟨0,H⟩ : Fin A.names.size) T L C
    exact residualSearch_none (arcBool A.arcs) k Finset.univ N plan (fun v _ => P v)
  · intro B
    cases Q : A.solveBounded k with
    | none => rfl
    | some ns =>
      obtain ⟨ss,_,T,L,C⟩ := ((withBudget A k).checkNames_exact ns).mp (A.solveBounded_checked k ns Q)
      exact (B ⟨ss.length,T,_,L,C⟩).elim

#print axioms RawInput.solveBounded_checked
#print axioms RawInput.solveBounded_empty_iff
end BurningVerified.Named
