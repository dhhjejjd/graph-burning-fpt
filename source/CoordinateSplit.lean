import OneSplit
set_option maxHeartbeats 2400000

namespace BurningVerified.Symbolic.Refute.Fourier

def restCols (w j : ℕ) : List ℕ :=
  (List.range w).filter (fun i=>i≠j)

def oneProjection (A : Numbered) (j : ℕ) : List Row :=
  eliminate (restCols A.width j) A.rows

theorem project_keep (js keep : List ℕ) (rs : List Row) (H : Fits (js++keep) rs) :
    Fits keep (eliminate js rs) := by
  induction js generalizing rs with
  | nil => exact H
  | cons j js ih => exact ih _ (projectColumn_fits H)

theorem oneProjection_fits (A : Numbered) (j : ℕ) (W : wellScoped A.width A.rows) :
    Fits [j] (oneProjection A j) := by
  apply project_keep
  intro r R t T
  by_cases Z : t.1=j
  · exact List.mem_append_right _ (by simp [Z])
  · exact List.mem_append_left _ (List.mem_filter.mpr
      ⟨List.mem_range.mpr (W r R t T),decide_eq_true Z⟩)

theorem same_model_eliminate (js : List ℕ) (rs : List Row) (v : ℕ→ℚ)
    (V : System v rs) : System v (eliminate js rs) := by
  induction js generalizing rs with
  | nil => exact V
  | cons j js ih =>
    refine ih _ ((projected_exact j rs v).mpr ⟨v j,?_⟩)
    simpa only [Function.update_eq_self] using V

theorem restore_kept (js : List ℕ) (rs : List Row) (j : ℕ) (J : j∉js)
    (v : ℕ→ℚ) (V : System v (eliminate js rs)) :
    ∃ u, System u rs ∧ u j=v j := by
  induction js generalizing rs with
  | nil => exact ⟨v,V,rfl⟩
  | cons i is ih =>
    simp only [List.mem_cons,not_or] at J
    obtain ⟨x,X,E⟩ := ih (projectColumn i rs) J.2 V
    obtain ⟨t,T⟩ := (projected_exact i rs x).mp X
    exact ⟨Function.update x i t,T,by rw [Function.update_of_ne J.1,E]⟩

theorem oneProjection_restore (A : Numbered) (j : ℕ) (v : ℕ→ℚ)
    (S : System v (oneProjection A j)) : ∃ u, System u A.rows ∧ u j=v j := by
  apply restore_kept _ _ _ _ _ S
  simp [restCols]

theorem oneColumn_eval (j : ℕ) (r : Row) (S : ∀ t∈r.terms,t.1=j) (v : ℕ→ℚ) :
    lin v r.terms=(coeff j r.terms:ℚ)*v j := by
  have E : outside j r.terms=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t T
    obtain ⟨T,U⟩ := List.mem_filter.mp T
    exact (of_decide_eq_true U) (S t T)
  rw [lin_decompose v j,E]
  simp [lin]

def positiveRows (j : ℕ) (rows : List Row) : List Row :=
  rows.filter (fun r=>0<coeff j r.terms)

def bound1 (j : ℕ) (r : Row) : ℚ := (r.rhs:ℚ)/(coeff j r.terms:ℚ)

def thresholds (A : Numbered) (j : ℕ) : List ℤ :=
  0::(positiveRows j (oneProjection A j)).map (fun r=>r.rhs / coeff j r.terms)

def firstSplit (A : Numbered) (ts : List (Term ℕ)) : List ℤ→Option Proof
  | [] => none
  | b::bs => (proposeSplit A ts b).orElse (fun _=>firstSplit A ts bs)

theorem firstSplit_spec (A : Numbered) (ts : List (Term ℕ)) (bs : List ℤ) :
    (∃ p,firstSplit A ts bs=some p) ↔ ∃ b∈bs, ∃ p,proposeSplit A ts b=some p := by
  induction bs with
  | nil => simp [firstSplit]
  | cons b bs ih =>
    cases E : proposeSplit A ts b with
    | none =>
      simpa [firstSplit,E] using ih
    | some p =>
      constructor
      · intro _
        exact ⟨b,by simp,p,E⟩
      · intro _
        exact ⟨p,by simp [firstSplit,E]⟩

theorem firstSplit_sound (A : Numbered) (ts : List (Term ℕ)) (bs : List ℤ) (p : Proof)
    (H : firstSplit A ts bs=some p) : checkNumbered A p=true := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    cases E : proposeSplit A ts b with
    | none => exact ih (by simpa [firstSplit,E] using H)
    | some q =>
      have P : q=p := by simpa [firstSplit,E] using H
      exact P ▸ proposeSplit_sound A ts b q E

private theorem minRow (f : Row→ℚ) (r : Row) (rs : List Row) :
    ∃ u∈r::rs,∀ v∈r::rs,f u≤f v := by
  induction rs generalizing r with
  | nil => exact ⟨r,by simp,by simp⟩
  | cons s ss ih =>
    obtain ⟨u,U,H⟩ := ih s
    rcases le_total (f u) (f r) with L|L
    · exact ⟨u,List.mem_cons_of_mem _ U,fun t T=>by
        rcases List.mem_cons.mp T with rfl|T
        · exact L
        · exact H t T⟩
    · exact ⟨r,by simp,fun t T=>by
        rcases List.mem_cons.mp T with rfl|T
        · rfl
        · exact L.trans (H t T)⟩

private theorem row_floor (j : ℕ) (r : Row) (P : 0<coeff j r.terms) :
    (((r.rhs/coeff j r.terms:ℤ):ℚ)≤bound1 j r) ∧
      bound1 j r<(((r.rhs/coeff j r.terms:ℤ):ℚ)+1) := by
  let a := coeff j r.terms
  let z := r.rhs/a
  change 0<a at P
  have E : r.rhs%a+a*z=r.rhs := Int.emod_add_mul_ediv r.rhs a
  have L : 0≤r.rhs%a := Int.emod_nonneg r.rhs P.ne'
  have U : r.rhs%a<a := Int.emod_lt_of_pos r.rhs P
  have P' : (0:ℚ)<a := by exact_mod_cast P
  have T : a*z≤r.rhs := by omega
  have V : r.rhs<(z+1)*a := by
    rw [add_mul,one_mul,mul_comm z]
    omega
  constructor
  · change (z:ℚ)≤(r.rhs:ℚ)/(a:ℚ)
    apply (le_div_iff₀ P').mpr
    rw [mul_comm]
    exact_mod_cast T
  · change (r.rhs:ℚ)/(a:ℚ)<(z:ℚ)+1
    apply (div_lt_iff₀ P').mpr
    exact_mod_cast V

theorem coordinate_threshold_complete (A : Numbered) (j : ℕ) (W : wellScoped A.width A.rows)
    (b : ℤ) (B : ∀ v,System v A.rows → (b:ℚ)<v j ∧ v j<(b:ℚ)+1) :
    ∃ d∈thresholds A j, ∀ v,System v A.rows → (d:ℚ)<v j ∧ v j<(d:ℚ)+1 := by
  by_cases Fe : RationalFeasible A.rows
  · obtain ⟨x,X⟩ := Fe
    let rs := oneProjection A j
    have F := oneProjection_fits A j W
    have H : System x rs := same_model_eliminate _ _ _ X
    have terms (r : Row) (R : r∈rs) (v : ℕ→ℚ) :
        lin v r.terms=(coeff j r.terms:ℚ)*v j := by
      apply oneColumn_eval
      intro t T
      simpa using F r R t T
    have move (y : ℚ) (Y : x j≤y)
        (U : ∀ r∈positiveRows j rs, y≤bound1 j r) : System (Function.update x j y) rs := by
      intro r R
      unfold Holds
      rw [terms r R,Function.update_self]
      by_cases P : 0<coeff j r.terms
      · have P' : (0:ℚ)<coeff j r.terms := by exact_mod_cast P
        have O := U r (List.mem_filter.mpr ⟨R,decide_eq_true P⟩)
        change y≤(r.rhs:ℚ)/(coeff j r.terms:ℚ) at O
        exact (le_div_iff₀' P').mp O
      · have K : (coeff j r.terms:ℚ)≤0 := by exact_mod_cast (le_of_not_gt P)
        have V := H r R
        unfold Holds at V
        rw [terms r R] at V
        exact (mul_le_mul_of_nonpos_left Y K).trans V
    cases E : positiveRows j rs with
    | nil =>
      exfalso
      let y := max (x j) ((b:ℚ)+1)
      have G := move y (le_max_left _ _) (by simp [E])
      obtain ⟨u,V,H⟩ := oneProjection_restore A j (Function.update x j y) G
      rw [Function.update_self] at H
      have C := (B u V).2
      rw [H] at C
      exact (not_lt_of_ge (le_max_right _ _)) C
    | cons r rs' =>
      obtain ⟨p,P,U⟩ := minRow (bound1 j) r rs'
      have P' : p∈positiveRows j rs := E.symm ▸ P
      obtain ⟨R,L⟩ := List.mem_filter.mp P'
      have Z : 0<coeff j p.terms := of_decide_eq_true L
      have Z' : (0:ℚ)<coeff j p.terms := by exact_mod_cast Z
      have V := H p R
      unfold Holds at V
      rw [terms p R] at V
      have G := move (bound1 j p) ((le_div_iff₀' Z').mpr V) (by rwa [E])
      obtain ⟨u,V,K⟩ := oneProjection_restore A j (Function.update x j (bound1 j p)) G
      rw [Function.update_self] at K
      have D := B u V
      rw [K] at D
      let z := p.rhs/coeff j p.terms
      obtain ⟨Q,T⟩ := row_floor j p Z
      have S : z<b+1 := by exact_mod_cast Q.trans_lt D.2
      have S' : b<z+1 := by exact_mod_cast D.1.trans T
      have EB : z=b := by omega
      refine ⟨z,List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨p,P',rfl⟩),?_⟩
      rwa [EB]
  · exact ⟨0,by simp [thresholds],fun v V=>(Fe ⟨v,V⟩).elim⟩

def proposeCoordinate (A : Numbered) (j : ℕ) : Option Proof :=
  if j<A.width then firstSplit A [(j,1)] (thresholds A j) else none

theorem proposeCoordinate_sound (A : Numbered) (j : ℕ) (p : Proof)
    (V : proposeCoordinate A j=some p) : checkNumbered A p=true := by
  unfold proposeCoordinate at V
  split at V
  · exact firstSplit_sound _ _ _ _ V
  · contradiction

theorem proposeCoordinate_exact (A : Numbered) (j : ℕ) (W : wellScoped A.width A.rows)
    (J : j<A.width) :
    (∃ p,proposeCoordinate A j=some p) ↔
    ∃ b : ℤ, ∀ v,System v A.rows → (b:ℚ)<v j ∧ v j<(b:ℚ)+1 := by
  have S : ∀ t∈([(j,1)] : List (Term ℕ)),t.1<A.width := by
    intro t T; cases List.mem_singleton.mp T; exact J
  have E (v : ℕ→ℚ) : lin v [(j,1)]=v j := by simp [lin]
  simp only [proposeCoordinate,if_pos J,firstSplit_spec]
  constructor
  · rintro ⟨b,B,T⟩
    exact ⟨b,by simpa only [E] using (proposeSplit_exact A _ b W S).mp T⟩
  · rintro ⟨b,B⟩
    obtain ⟨d,D,K⟩ := coordinate_threshold_complete A j W b B
    exact ⟨d,D,(proposeSplit_exact A _ d W S).mpr (by simpa only [E] using K)⟩

#print axioms proposeCoordinate_sound
#print axioms proposeCoordinate_exact
end BurningVerified.Symbolic.Refute.Fourier
