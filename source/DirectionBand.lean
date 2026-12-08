import DirectionSplit
set_option maxHeartbeats 2200000

namespace BurningVerified.Symbolic.Refute.Fourier

/-- Missing endpoints mean unbounded on that side, not infeasibility. -/
structure RationalBand where
  lower : Option ℚ
  upper : Option ℚ
  constantsOK : Bool
  deriving Repr, BEq

def RationalBand.Contains (B : RationalBand) (x : ℚ) : Prop :=
  B.constantsOK=true ∧ (∀ l, B.lower=some l → l≤x) ∧
    ∀ u, B.upper=some u → x≤u

def lowerRows (j : ℕ) (rs : List Row) : List Row :=
  rs.filter (fun r=>coeff j r.terms<0)

def lowerRatio (j : ℕ) (r : Row) : ℚ := (-(r.rhs:ℚ))/(-(coeff j r.terms:ℚ))

def scalarBand (j : ℕ) (rs : List Row) : RationalBand :=
  ⟨((lowerRows j rs).map (lowerRatio j)).max?,
   ((positiveRows j rs).map (bound1 j)).min?,
    rs.all (fun r=>decide (coeff j r.terms≠0 ∨ 0≤r.rhs))⟩

private theorem maxBound (xs : List ℚ) (x : ℚ) :
    (∀ l,xs.max?=some l → l≤x) ↔ ∀ y∈xs,y≤x := by
  constructor
  · intro H y Y
    cases E : xs.max? with
    | none => simp [List.max?_eq_none_iff.mp E] at Y
    | some l => exact ((List.max?_eq_some_iff.mp E).2 y Y).trans (H l E)
  · intro H l L
    exact H l (List.max?_mem L)

private theorem minBound (xs : List ℚ) (x : ℚ) :
    (∀ u,xs.min?=some u → x≤u) ↔ ∀ y∈xs,x≤y := by
  constructor
  · intro H y Y
    cases E : xs.min? with
    | none => simp [List.min?_eq_none_iff.mp E] at Y
    | some u => exact (H u E).trans ((List.min?_eq_some_iff.mp E).2 y Y)
  · intro H l L
    exact H l (List.min?_mem L)

theorem scalarBand_exact (j : ℕ) (rs : List Row) (F : Fits [j] rs) (v : ℕ→ℚ) :
    (scalarBand j rs).Contains (v j) ↔ System v rs := by
  have eval (r : Row) (R : r∈rs) :
      Holds v r ↔ (coeff j r.terms:ℚ)*v j≤(r.rhs:ℚ) := by
    unfold Holds
    rw [oneColumn_eval j r (fun t T=> by simpa using F r R t T)]
  have L (r : Row) (H : coeff j r.terms<0) :
      lowerRatio j r≤v j ↔ (coeff j r.terms:ℚ)*v j≤(r.rhs:ℚ) := by
    have A : (coeff j r.terms:ℚ)<0 := by exact_mod_cast H
    unfold lowerRatio
    rw [div_le_iff₀' (neg_pos.mpr A),neg_mul]
    exact neg_le_neg_iff
  have U (r : Row) (H : 0<coeff j r.terms) :
      v j≤bound1 j r ↔ (coeff j r.terms:ℚ)*v j≤(r.rhs:ℚ) := by
    have A : (0:ℚ)<(coeff j r.terms:ℚ) := by exact_mod_cast H
    exact le_div_iff₀' A
  unfold scalarBand RationalBand.Contains
  simp only [maxBound,minBound,List.all_eq_true,List.forall_mem_map]
  constructor
  · rintro ⟨C,N,P⟩ r R
    apply (eval r R).mpr
    rcases lt_trichotomy (coeff j r.terms) 0 with Neg|Zero|Pos
    · exact (L _ Neg).mp (N r (List.mem_filter.mpr ⟨R,decide_eq_true Neg⟩))
    · simp only [Zero,Int.cast_zero,zero_mul]
      rcases of_decide_eq_true (C r R) with NE|OK
      · exact (NE Zero).elim
      · exact_mod_cast OK
    · exact (U _ Pos).mp (P r (List.mem_filter.mpr ⟨R,decide_eq_true Pos⟩))
  · intro G
    refine ⟨?_,?_,?_⟩
    · intro r R
      apply decide_eq_true
      by_cases Z : coeff j r.terms=0
      · right
        have H := (eval r R).mp (G r R)
        simp only [Z,Int.cast_zero,zero_mul] at H
        exact_mod_cast H
      · exact Or.inl Z
    · intro r R
      obtain ⟨T,Q⟩ := List.mem_filter.mp R
      exact (L r (of_decide_eq_true Q)).mpr ((eval r T).mp (G r T))
    · intro r R
      obtain ⟨T,Q⟩ := List.mem_filter.mp R
      exact (U r (of_decide_eq_true Q)).mpr ((eval r T).mp (G r T))

def directionBand (A : Numbered) (ts : List (Term ℕ)) : RationalBand :=
  scalarBand A.width (oneProjection (auxiliary A ts) A.width)

/-- Exact rational image, including attained endpoints, infeasibility and
    unbounded directions. No original model is presumed. -/
theorem directionBand_exact (A : Numbered) (ts : List (Term ℕ))
    (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width) (x : ℚ) :
    (directionBand A ts).Contains x ↔ ∃ v,System v A.rows ∧ lin v ts=x := by
  let B := auxiliary A ts
  have F := oneProjection_fits B A.width (auxiliary_scope A ts W S)
  constructor
  · intro C
    have G : System (fun _=>x) (oneProjection B A.width) :=
      (scalarBand_exact _ _ F _).mp C
    obtain ⟨u,U,E⟩ := oneProjection_restore B A.width _ G
    obtain ⟨H,D⟩ := auxiliary_decode A ts u U
    exact ⟨u,H,D.symm.trans E⟩
  · rintro ⟨v,V,rfl⟩
    obtain ⟨u,U,E⟩ := auxiliary_encode A ts v W S V
    rw [← E]
    exact (scalarBand_exact _ _ F _).mpr (same_model_eliminate _ _ _ U)

#print axioms scalarBand_exact
#print axioms directionBand_exact
end BurningVerified.Symbolic.Refute.Fourier
