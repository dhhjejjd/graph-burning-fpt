import FourierProjection

namespace BurningVerified.Symbolic.Refute.Fourier

/-- Physical deletion follows cancellation. It makes subsequent elimination
    preserve a syntactic, rather than semantic, column-scope invariant. -/
def strip (j : ℕ) (r : Row) : Row := ⟨outside j r.terms,r.rhs⟩

def projectColumn (j : ℕ) (rs : List Row) : List Row := (cutAt j rs).map (strip j)

def Fits (xs : List ℕ) (rs : List Row) : Prop :=
  ∀ r∈rs, ∀ t∈r.terms,t.1∈xs

def RationalFeasible (rs : List Row) : Prop := ∃ v : ℕ→ℚ, System v rs

theorem strip_eq (v : ℕ→ℚ) (j : ℕ) (r : Row) (H : coeff j r.terms=0) :
    Holds v (strip j r) ↔ Holds v r := by
  have D := lin_decompose v j r.terms
  rw [H] at D
  simp at D
  unfold Holds strip
  rw [← D]

theorem projected_exact (j : ℕ) (rs : List Row) (v : ℕ→ℚ) :
    System v (projectColumn j rs) ↔ ∃ x : ℚ, System (Function.update v j x) rs := by
  rw [← projection]
  unfold projectColumn System
  rw [List.forall_mem_map]
  exact forall_congr' fun r => imp_congr_right fun R => strip_eq v j r (cutAt_free j rs r R)

theorem projectColumn_feasible (j : ℕ) (rs : List Row) :
    RationalFeasible (projectColumn j rs) ↔ RationalFeasible rs := by
  constructor
  · rintro ⟨v,V⟩
    obtain ⟨x,X⟩ := (projected_exact j rs v).mp V
    exact ⟨_,X⟩
  · rintro ⟨v,V⟩
    refine ⟨v,(projected_exact j rs v).mpr ⟨v j,?_⟩⟩
    rwa [Function.update_eq_self]

theorem scale_support {xs : List ℕ} {ts : List (Term ℕ)} (k : ℤ)
    (A : ∀ t∈ts,t.1∈xs) : ∀ t∈scale k ts,t.1∈xs := by
  intro t T
  obtain ⟨u,U,rfl⟩ := List.mem_map.mp T
  exact A u U

theorem cutAt_fits {xs : List ℕ} {rs : List Row} (j : ℕ) (H : Fits xs rs) :
    Fits xs (cutAt j rs) := by
  intro r R t T
  rcases List.mem_append.mp R with Z|W
  · exact H r (List.mem_filter.mp Z).1 t T
  · obtain ⟨p,P,A⟩ := List.mem_flatMap.mp W
    obtain ⟨n,N,rfl⟩ := List.mem_map.mp A
    rcases List.mem_append.mp T with T|T
    · exact scale_support _ (H p (List.mem_filter.mp P).1) t T
    · exact scale_support _ (H n (List.mem_filter.mp N).1) t T

theorem projectColumn_fits {rs : List Row} {xs : List ℕ} {j : ℕ}
    (H : Fits (j::xs) rs) : Fits xs (projectColumn j rs) := by
  intro r R t T
  obtain ⟨u,U,rfl⟩ := List.mem_map.mp R
  have M := List.mem_filter.mp T
  have K : t.1≠j := of_decide_eq_true M.2
  exact (List.mem_cons.mp (cutAt_fits j H u U t M.1)).resolve_left K

def eliminate : List ℕ → List Row → List Row
  | [],rs => rs
  | j::js,rs => eliminate js (projectColumn j rs)

theorem eliminate_fits (js : List ℕ) (rs : List Row) (W : Fits js rs) :
    Fits [] (eliminate js rs) := by
  induction js generalizing rs with
  | nil => exact W
  | cons j js ih => exact ih _ (projectColumn_fits W)

theorem eliminate_feasible (js : List ℕ) (rs : List Row) :
    RationalFeasible (eliminate js rs) ↔ RationalFeasible rs := by
  induction js generalizing rs with
  | nil => rfl
  | cons j js ih => exact (ih (projectColumn j rs)).trans (projectColumn_feasible j rs)

theorem empty_fits (rs : List Row) (W : Fits [] rs) :
    RationalFeasible rs ↔ ∀ r∈rs,0≤r.rhs := by
  have noTerms (r : Row) (R : r∈rs) : r.terms=[] := by
    cases E : r.terms with
    | nil => rfl
    | cons t ts => exact (List.not_mem_nil (W r R t (by simp [E]))).elim
  constructor
  · rintro ⟨v,V⟩ r R
    have K := V r R
    simpa [Holds,lin,noTerms r R] using K
  · intro H
    refine ⟨fun _ => 0,fun r R => ?_⟩
    simpa [Holds,lin,noTerms r R] using H r R

def rationalDecide (width : ℕ) (rs : List Row) : Bool :=
  (eliminate (List.range width) rs).all fun r => decide (0≤r.rhs)

theorem rationalDecide_exact (width : ℕ) (rs : List Row)
    (W : ∀ r∈rs, ∀ t∈r.terms,t.1<width) :
    rationalDecide width rs=true ↔ RationalFeasible rs := by
  simp only [rationalDecide,List.all_eq_true,decide_eq_true_eq]
  have H : Fits (List.range width) rs :=
    fun r R t T => List.mem_range.mpr (W r R t T)
  exact (empty_fits _ (eliminate_fits _ _ H)).symm.trans (eliminate_feasible _ _)

#print axioms rationalDecide_exact
end BurningVerified.Symbolic.Refute.Fourier
