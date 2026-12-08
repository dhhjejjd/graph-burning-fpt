import BurningSemantics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

namespace BurningVerified.Volume

variable {n : ℕ}

/-- One synchronous adjacency wave. Old vertices remain covered; all
    new neighbors use the old set, not a set updated during the scan. -/
def grow (edge : (Fin n) → (Fin n) → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter (fun v => ∃ u∈S, edge u v=true)

def ballSet (edge : (Fin n) → (Fin n) → Bool) (v : (Fin n)) : ℕ → Finset (Fin n)
  | 0 => {v}
  | r+1 => grow edge (ballSet edge v r)

theorem grow_mem (edge : (Fin n) → (Fin n) → Bool) (S : Finset (Fin n)) (v : (Fin n)) :
    v∈grow edge S ↔ v∈S ∨ ∃ u∈S, edge u v=true := by
  simp only [grow,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]

theorem ballSet_exact {E : (Fin n) → (Fin n) → Prop} (edge : (Fin n) → (Fin n) → Bool)
    (H : ∀ a b,edge a b=true ↔ E a b) (v w : (Fin n)) (r : ℕ) :
    w∈ballSet edge v r ↔ Ball E r v w := by
  induction r generalizing w with
  | zero => simp [ballSet,ball_zero,eq_comm]
  | succ r ih =>
    rw [ballSet,grow_mem,ball_next,ih w]
    constructor
    · rintro (W|⟨u,U,K⟩)
      · exact Or.inl W
      · exact Or.inr ⟨u,(ih u).mp U,(H _ _).mp K⟩
    · rintro (W|⟨u,U,K⟩)
      · exact Or.inl W
      · exact Or.inr ⟨u,(ih u).mpr U,(H _ _).mpr K⟩

/-- A profile row consists of one already computed ball per possible center.
    In particular a frontier is materialized as finite sets, not a chain
    of functions that recomputes prior frontiers when queried. -/
def fronts (edge : (Fin n) → (Fin n) → Bool) (r : ℕ) : List (Finset (Fin n)) :=
  (List.finRange n).map fun v => ballSet edge v r

def rowCap (T : Finset (Fin n)) (row : List (Finset (Fin n))) : ℕ :=
  (row.map (fun s => (T∩s).card)).foldr max 0

def capacity (edge : (Fin n) → (Fin n) → Bool) (T : Finset (Fin n)) (r : ℕ) : ℕ :=
  rowCap T (fronts edge r)

def scan (edge : (Fin n) → (Fin n) → Bool) (T : Finset (Fin n)) : ℕ → List (Finset (Fin n)) → List ℕ
  | 0,_ => []
  | k+1,row => rowCap T row :: scan edge T k (row.map (grow edge))

def profile (edge : (Fin n) → (Fin n) → Bool) (T : Finset (Fin n)) (k : ℕ) : List ℕ :=
  scan edge T k (fronts edge 0)

theorem fronts_succ (edge : (Fin n) → (Fin n) → Bool) (r : ℕ) :
    (fronts edge r).map (grow edge)=fronts edge (r+1) := by
  simp [fronts,List.map_map,Function.comp_def,ballSet]

theorem scan_exact (edge : (Fin n) → (Fin n) → Bool) (T : Finset (Fin n)) (r k : ℕ) :
    scan edge T k (fronts edge r) =
      (List.range' r k).map (capacity edge T) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [scan,fronts_succ,ih,List.range'_succ,List.map_cons]; rfl

theorem profile_exact (edge : (Fin n) → (Fin n) → Bool) (T : Finset (Fin n)) (k : ℕ) :
    profile edge T k=(List.range k).map (capacity edge T) := by
  unfold profile
  rw [scan_exact,List.range_eq_range']

theorem max_mem (xs : List ℕ) (q : ℕ) (H : q∈xs) : q≤xs.foldr max 0 := by
  induction xs with
  | nil => simp at H
  | cons x xs ih =>
    rcases List.mem_cons.mp H with rfl|H
    · exact le_max_left _ _
    · exact (ih H).trans (le_max_right _ _)

theorem rowCap_le (T : Finset (Fin n)) (row : List (Finset (Fin n))) (b : ℕ)
    (H : ∀ s∈row,(T∩s).card≤b) : rowCap T row≤b := by
  induction row with
  | nil => exact Nat.zero_le _
  | cons s row ih =>
    exact max_le (H s (by simp)) (ih (fun u U => H u (by simp [U])))

theorem capacity_bound (edge : (Fin n) → (Fin n) → Bool) (T : Finset (Fin n)) (r : ℕ) (v : (Fin n)) :
    (T∩ballSet edge v r).card≤capacity edge T r := by
  apply max_mem
  apply List.mem_map.mpr
  exact ⟨ballSet edge v r,List.mem_map_of_mem (by simp),rfl⟩

theorem capacity_le_target (edge : (Fin n) → (Fin n) → Bool) (T : Finset (Fin n)) (r : ℕ) :
    capacity edge T r≤T.card := by
  apply rowCap_le
  intro s _
  exact Finset.card_le_card Finset.inter_subset_left

theorem sum_list_range (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum=∑ i∈Finset.range k,f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp

/-- A cover of the graph must also cover every chosen target subset. -/
theorem target_volume_bound {E : (Fin n) → (Fin n) → Prop} (edge : (Fin n) → (Fin n) → Bool)
    (HE : ∀ a b, edge a b=true ↔ E a b) (T : Finset (Fin n)) (k : ℕ)
    (P : ∃ t≤k, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v) :
    T.card≤(profile edge T k).sum := by
  by_cases Empty : T=∅
  · simp [Empty]
  obtain ⟨d,D⟩ := Finset.nonempty_iff_ne_empty.mpr Empty
  obtain ⟨t,H,h,L,B⟩ := P
  obtain ⟨plan,Plan⟩ := cover_of_legal d H L B
  let box (r : ℕ) := T∩ballSet edge (plan (k-r-1)) r
  have HT : T ⊆ (Finset.range k).biUnion box := by
    intro v VV
    obtain ⟨i,I,R⟩ := Plan v
    let r := k-i-1
    have J : r<k := by omega
    have X : k-r-1=i := by omega
    refine Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr J,?_⟩
    change v∈T∩ballSet edge (plan (k-r-1)) r
    rw [X]
    exact Finset.mem_inter.mpr ⟨VV,(ballSet_exact edge HE ..).mpr R⟩
  calc
    T.card ≤ ((Finset.range k).biUnion box).card := Finset.card_le_card HT
    _ ≤ ∑ i ∈ Finset.range k,(box i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range k,capacity edge T i :=
      Finset.sum_le_sum (fun i _ => capacity_bound edge T _ _)
    _ = (profile edge T k).sum := by
      rw [profile_exact,sum_list_range]

theorem target_obstruction {E : (Fin n) → (Fin n) → Prop} (edge : (Fin n) → (Fin n) → Bool)
    (HE : ∀ a b,edge a b=true ↔ E a b) (T : Finset (Fin n)) (k : ℕ)
    (Small : (profile edge T k).sum<T.card) :
    ¬∃ t≤k, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v :=
  fun W => (not_le_of_gt Small) (target_volume_bound edge HE T k W)

#print axioms ballSet_exact
#print axioms profile_exact
#print axioms target_obstruction
end BurningVerified.Volume
