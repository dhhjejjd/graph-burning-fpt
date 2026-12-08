import ComponentMarks

namespace BurningVerified.DartCorridors
variable {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E]

def spread (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter (fun v => ∃ u ∈ S, E u v)

theorem spread_mem (S : Finset (Fin n)) (v : Fin n) :
    v∈spread E S ↔ v∈S ∨ ∃ u∈S, E u v := by
  simp [spread]

def trace (a : Fin n) : ℕ → Finset (Fin n)
  | 0 => {a}
  | k+1 => spread E (trace a k)

theorem trace_contains (a : Fin n) (k : ℕ) : a ∈ trace E a k := by
  induction k with
  | zero => simp [trace]
  | succ k ih => exact (spread_mem _ _ _).mpr (Or.inl ih)

theorem trace_sound (a v : Fin n) (k : ℕ) :
    v∈trace E a k → Reaches E a v := by
  induction k generalizing v with
  | zero =>
    intro H
    have Q : v=a := by simpa [trace] using H
    rw [Q]
    exact reaches_refl E _
  | succ k ih =>
    intro H
    rcases (spread_mem E _ _).mp H with X|⟨u,U,Z⟩
    · exact ih v X
    · exact reaches_trans E (ih u U) ⟨1,.step Z (.nil v)⟩

theorem trace_monotone (a : Fin n) (k : ℕ) : trace E a k ⊆ trace E a (k+1) :=
  fun _ H => (spread_mem E _ _).mpr (Or.inl H)

/-- Before stabilization every single round has added a vertex. -/
theorem trace_stable_or_large (a : Fin n) (k : ℕ) :
    trace E a k=trace E a (k+1) ∨ k+1≤(trace E a k).card := by
  induction k with
  | zero => exact Or.inr (by simp [trace])
  | succ k ih =>
    rcases ih with I|I
    · left
      exact congrArg (spread E) I
    · by_cases H : trace E a (k+1)=trace E a (k+2)
      · exact Or.inl H
      · right
        have S : trace E a k ⊂ trace E a (k+1) := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨trace_monotone E _ _,?_⟩
          exact fun J => H (congrArg (spread E) J)
        have N := Finset.card_lt_card S
        omega

def reachExec (a : Fin n) : Finset (Fin n) := trace E a n

theorem reachExec_stable (a : Fin n) : spread E (reachExec E a)=reachExec E a := by
  rcases trace_stable_or_large E a n with L|L
  · exact L.symm
  · have K : (trace E a n).card≤n := by
      simpa using (Finset.card_le_univ (trace E a n))
    omega

theorem reachExec_complete (a : Fin n) {u v : Fin n} {k : ℕ}
    (w : Walk E u v k) : u∈reachExec E a → v∈reachExec E a := by
  induction w with
  | nil => exact id
  | @step u v w k e tail ih =>
    intro U
    apply ih
    rw [← reachExec_stable E a]
    exact (spread_mem _ _ _).mpr (Or.inr ⟨u,U,e⟩)

theorem reachExec_iff (a v : Fin n) : v∈reachExec E a ↔ Reaches E a v := by
  constructor
  · exact trace_sound E a v n
  · rintro ⟨k,w⟩
    exact reachExec_complete E a w (trace_contains E a n)

def rootExec (a : Fin n) : Fin n :=
  (reachExec E a).min' ⟨a,trace_contains E a n⟩

theorem rootExec_mem (a : Fin n) : rootExec E a ∈ reachExec E a :=
  Finset.min'_mem _ _

theorem rootExec_coherent (sym : Std.Symm E) {a b : Fin n} (R : Reaches E a b) :
    rootExec E a=rootExec E b := by
  have S : reachExec E a=reachExec E b := by
    ext v
    rw [reachExec_iff,reachExec_iff]
    exact same_reach E sym R v
  apply le_antisymm
  · exact Finset.min'_le _ _ (S ▸ rootExec_mem E b)
  · exact Finset.min'_le _ _ (S ▸ rootExec_mem E a)

def bareTest (a : Fin n) : Prop := ∀ u ∈ reachExec E a, (neighbors E u).card=2
instance (a : Fin n) : Decidable (bareTest E a) := inferInstanceAs
  (Decidable (∀ u ∈ reachExec E a, (neighbors E u).card=2))

theorem bareTest_iff (a : Fin n) : bareTest E a ↔ Bare E a := by
  simp [bareTest,Bare,reachExec_iff]

def bareRoots : Finset (Fin n) :=
  (Finset.univ.filter (bareTest E)).image (rootExec E)

def markExec : Marking E where
  marked := nonTwo E ∪ bareRoots E
  outside_degree v M := by
    by_contra H
    exact M (Finset.mem_union_left _ (by simp [nonTwo,H]))

theorem markExec_covers (a : Fin n) : ∃ b∈(markExec E).marked, Reaches E a b := by
  by_cases B : bareTest E a
  · refine ⟨rootExec E a,Finset.mem_union_right _ ?_,(reachExec_iff E _ _).mp (rootExec_mem E a)⟩
    exact Finset.mem_image.mpr ⟨a,by simp [B],rfl⟩
  · have N : ∃ u, Reaches E a u ∧ (neighbors E u).card≠2 := by
      have C : ¬Bare E a := fun H => B ((bareTest_iff E _).mpr H)
      contrapose! C
      exact C
    obtain ⟨u,W,D⟩ := N
    exact ⟨u,Finset.mem_union_left _ (by simp [nonTwo,D]),W⟩

theorem markExec_cover : (markExec E).CoversComponents := markExec_covers E

theorem markExec_exact (sym : Std.Symm E) (v : Fin n) :
    v ∈ (markExec E).marked ↔
      (neighbors E v).card≠2 ∨ (Bare E v ∧ v=rootExec E v) := by
  change v ∈ nonTwo E ∪ bareRoots E ↔ _
  simp only [Finset.mem_union,nonTwo,Finset.mem_filter,Finset.mem_univ,true_and]
  apply or_congr_right'
  intro _
  constructor
  · intro V
    obtain ⟨a,A,rfl⟩ := Finset.mem_image.mp V
    have R := (reachExec_iff E _ _).mp (rootExec_mem E a)
    have B : Bare E a := (bareTest_iff E a).mp (by simpa using A)
    exact ⟨fun u U => B u ((same_reach E sym R u).mpr U),rootExec_coherent E sym R⟩
  · rintro ⟨B,R⟩
    exact Finset.mem_image.mpr ⟨v,by simpa using (bareTest_iff E v).mpr B,R.symm⟩

theorem markExec_bare_unique (sym : Std.Symm E) (a : Fin n) (B : Bare E a) :
    ∃! v, v ∈ (markExec E).marked ∧ Reaches E a v := by
  have R := (reachExec_iff E _ _).mp (rootExec_mem E a)
  have C := rootExec_coherent E sym R
  refine ⟨rootExec E a,⟨(markExec_exact E sym _).mpr (Or.inr
    ⟨fun u U => B u ((same_reach E sym R u).mpr U),C⟩),R⟩,?_⟩
  rintro v ⟨M,W⟩
  rcases (markExec_exact E sym v).mp M with D|⟨_,K⟩
  · exact False.elim (D (B v W))
  · exact K.trans (rootExec_coherent E sym W).symm

#print axioms reachExec_iff
#print axioms markExec_cover
#print axioms markExec_bare_unique
end BurningVerified.DartCorridors
