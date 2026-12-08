import FourierClose
set_option maxHeartbeats 1300000
namespace BurningVerified.Symbolic.Refute.Fourier.OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def eval (v : ℕ→K) (ts : List (Term ℕ)) : K :=
  (ts.map fun t => (t.2:K)*v t.1).sum

def Feasible (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (rs : List Row) : Prop :=
  ∃ v : ℕ→K, ∀ r∈rs, eval v r.terms≤(r.rhs:K)

theorem eval_rat (v : ℕ→ℚ) (ts : List (Term ℕ)) :
    eval (fun i => (v i:K)) ts=(lin v ts:K) := by
  induction ts with
  | nil => simp [eval,lin]
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    change (a:K)*(v i:K)+eval (fun i => (v i:K)) ts=
      (((a:ℚ)*v i+lin v ts:ℚ):K)
    rw [ih,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_append (v : ℕ→K) (ts us : List (Term ℕ)) :
    eval v (ts++us)=eval v ts+eval v us := by simp [eval]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_scale (v : ℕ→K) (a : ℤ) (ts : List (Term ℕ)) :
    eval v (scale a ts)=(a:K)*eval v ts := by
  induction ts with
  | nil => simp [eval,scale]
  | cons t ts ih =>
    obtain ⟨i,c⟩ := t
    change ((a*c:ℤ):K)*v i+eval v (scale a ts)=(a:K)*((c:K)*v i+eval v ts)
    rw [ih,Int.cast_mul]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_addCoeff (v : ℕ→K) (a : Term ℕ) (ts : List (Term ℕ)) :
    eval v (addCoeff a ts)=(a.2:K)*v a.1+eval v ts := by
  induction ts with
  | nil => simp [addCoeff,eval]
  | cons t ts ih =>
    by_cases E : a.1=t.1
    · simp only [addCoeff,if_pos E,eval,List.map_cons,List.sum_cons,Int.cast_add]
      rw [E]
      ring
    · simp only [addCoeff,if_neg E]
      change (t.2:K)*v t.1+eval v (addCoeff a ts)=(a.2:K)*v a.1+
        ((t.2:K)*v t.1+eval v ts)
      rw [ih]
      ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_normalize (v : ℕ→K) (ts : List (Term ℕ)) :
    eval v (normalize ts)=eval v ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [normalize,eval_addCoeff,ih]
    rfl

theorem combine_sound (rs : List Row) (us : List Use) (r : Row)
    (A : combine rs us=some r) (v : ℕ→K) (W : ∀ t∈rs, eval v t.terms≤(t.rhs:K)) :
    eval v r.terms≤(r.rhs:K) := by
  induction us generalizing r with
  | nil =>
    cases A
    simp [eval]
  | cons t ts ih =>
    obtain ⟨j,k⟩ := t
    cases E : rs[j]? with
    | none => simp [combine,E] at A
    | some P =>
      cases D : combine rs ts with
      | none => simp [combine,E,D] at A
      | some Q =>
        have C : plusScaled k P Q=r := by simpa [combine,E,D] using A
        subst r
        have V := ih Q D
        have U := W P (List.mem_of_getElem? E)
        change eval v (scale k P.terms++Q.terms)≤(((k:ℤ)*P.rhs+Q.rhs:ℤ):K)
        rw [eval_append,eval_scale,Int.cast_add,Int.cast_mul,Int.cast_natCast]
        exact add_le_add (mul_le_mul_of_nonneg_left U (Nat.cast_nonneg k)) V

theorem closes_sound (r : Row) (C : closes r=true) (v : ℕ→K) (V : eval v r.terms≤(r.rhs:K)) :
    False := by
  simp only [closes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at C
  have z (ts : List (Term ℕ)) (H : ∀ t∈ts,t.2=0) : eval v ts=0 := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change (t.2:K)*v t.1+eval v ts=0
      rw [H t (by simp),ih (fun r R => H r (List.mem_cons_of_mem _ R))]
      simp
  have E := z _ C.2
  rw [eval_normalize] at E
  rw [E] at V
  exact (not_le_of_gt (show (r.rhs:K)<0 from by exact_mod_cast C.1)) V

theorem field_iff_rational (A : Numbered) (W : wellScoped A.width A.rows) :
    Feasible K A.rows ↔ RationalFeasible A.rows := by
  constructor
  · rintro ⟨v,V⟩
    by_contra N
    obtain ⟨us,R⟩ := rational_false_close A W N
    simp only [checkNumbered,Bool.and_eq_true,checkTree] at R
    have H := R.2
    cases E : combine A.rows us with
    | none => simp [E] at H
    | some r => exact closes_sound r (by simpa [E] using H) v (combine_sound _ _ _ E v V)
  · rintro ⟨v,V⟩
    refine ⟨fun j => (v j:K),?_⟩
    intro r R
    rw [eval_rat]
    exact_mod_cast V r R

#print axioms field_iff_rational
end BurningVerified.Symbolic.Refute.Fourier.OrderedField
