import FourierComplete
import RefuteBox
set_option maxHeartbeats 1800000

namespace BurningVerified.Symbolic.Refute.Fourier

theorem combine_concat (rs : List Row) (us vs : List Use) (a b : Row)
    (A : combine rs us=some a) (B : combine rs vs=some b) :
    ∃ c, combine rs (us++vs)=some c ∧ c.rhs=a.rhs+b.rhs ∧
      ∀ v : ℕ→ℤ, dot v c.terms=dot v a.terms+dot v b.terms := by
  induction us generalizing a with
  | nil =>
    cases A
    exact ⟨b,B,by simp,fun v => by simp [dot]⟩
  | cons i us ih =>
    obtain ⟨i,k⟩ := i
    cases R : rs[i]? with
    | none => simp [combine,R] at A
    | some p =>
      cases U : combine rs us with
      | none => simp [combine,R,U] at A
      | some q =>
        have L : plusScaled k p q=a := by simpa [combine,R,U] using A
        obtain ⟨t,T,D,G⟩ := ih q U
        subst a
        refine ⟨plusScaled k p t,by simp [combine,R,T],?_,?_⟩
        · simp [plusScaled,D,add_assoc]
        · intro v
          simp [plusScaled,dot_append,G v,add_assoc]

def multUses (k : ℕ) (us : List Use) : List Use :=
  us.map fun (i,c) => (i,k*c)

theorem combine_mult (rs : List Row) (us : List Use) (k : ℕ) (a : Row)
    (A : combine rs us=some a) :
    ∃ b,combine rs (multUses k us)=some b ∧ b.rhs=(k:ℤ)*a.rhs ∧
      ∀ v : ℕ→ℤ, dot v b.terms=(k:ℤ)*dot v a.terms := by
  induction us generalizing a with
  | nil =>
    cases A
    exact ⟨⟨[],0⟩,rfl,by simp,fun v => by simp [dot]⟩
  | cons i us ih =>
    obtain ⟨i,n⟩ := i
    cases R : rs[i]? with
    | none => simp [combine,R] at A
    | some p =>
      cases U : combine rs us with
      | none => simp [combine,R,U] at A
      | some q =>
        have L : plusScaled n p q=a := by simpa [combine,R,U] using A
        obtain ⟨t,T,D,G⟩ := ih q U
        subst a
        refine ⟨plusScaled (k*n) p t,?_,?_,?_⟩
        · change combine rs ((i,k*n)::multUses k us)=_
          simp [combine,R,T]
        · simp [plusScaled,D]
          ring
        · intro v
          simp [plusScaled,dot_append,dot_scale,G v]
          ring

def Combination (base : List Row) (r : Row) : Prop :=
  ∃ us c,combine base us=some c ∧ c.rhs=r.rhs ∧ ∀ v,dot v c.terms=dot v r.terms

theorem combination_input (rs : List Row) (r : Row) (R : r∈rs) : Combination rs r := by
  obtain ⟨i,E⟩ := List.mem_iff_getElem?.mp R
  refine ⟨[(i,1)],plusScaled 1 r ⟨[],0⟩,by simp [combine,E],by simp [plusScaled],?_⟩
  intro v
  change dot v (scale 1 r.terms++[])=dot v r.terms
  rw [List.append_nil,dot_scale]
  simp

theorem combination_signed (base : List Row) (j : ℕ) (P N : Row)
    (p : Combination base P) (n : Combination base N)
    (a : 0<coeff j P.terms) (b : coeff j N.terms<0) :
    Combination base (combineSigned j P N) := by
  obtain ⟨us,A,U,R,L⟩ := p
  obtain ⟨vs,B,V,S,M⟩ := n
  let x := (-coeff j N.terms).toNat
  let y := (coeff j P.terms).toNat
  have X : (x:ℤ)= -coeff j N.terms := Int.toNat_of_nonneg (by omega)
  have Y : (y:ℤ)= coeff j P.terms := Int.toNat_of_nonneg (by omega)
  obtain ⟨u,U',D,H⟩ := combine_mult base us x A U
  obtain ⟨v,V',E,J⟩ := combine_mult base vs y B V
  obtain ⟨c,C,F,K⟩ := combine_concat base _ _ u v U' V'
  exact ⟨_,c,C,by rw [F,D,E,R,S,X,Y]; rfl,fun w => by
    rw [K w,H w,J w,L w,M w,X,Y]
    simp [combineSigned,dot_append,dot_scale]⟩

theorem lin_int (v : ℕ→ℤ) (ts : List (Term ℕ)) :
    lin (fun j => (v j:ℚ)) ts=(dot v ts:ℚ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    change (a:ℚ)*(v i:ℚ)+lin (fun j => (v j:ℚ)) ts = ((a*v i+dot v ts:ℤ):ℚ)
    rw [ih,Int.cast_add,Int.cast_mul]

theorem combination_strip (base : List Row) (r : Row) (j : ℕ)
    (R : Combination base r) (Z : coeff j r.terms=0) : Combination base (strip j r) := by
  obtain ⟨us,c,C,E,J⟩ := R
  refine ⟨us,c,C,E,fun v => ?_⟩
  rw [J v]
  have L := lin_decompose (fun i => (v i:ℚ)) j r.terms
  rw [Z] at L
  simp only [Int.cast_zero,zero_mul,zero_add,lin_int] at L
  exact_mod_cast L

theorem project_combinations (base rs : List Row) (j : ℕ)
    (R : ∀ r∈rs, Combination base r) :
    ∀ r∈projectColumn j rs, Combination base r := by
  intro r T
  obtain ⟨s,S,rfl⟩ := List.mem_map.mp T
  apply combination_strip base s j _ (cutAt_free _ _ _ S)
  rcases List.mem_append.mp S with K|K
  · exact R s (List.mem_filter.mp K).1
  · obtain ⟨p,P,D⟩ := List.mem_flatMap.mp K
    obtain ⟨n,N,rfl⟩ := List.mem_map.mp D
    exact combination_signed base j p n (R p (List.mem_filter.mp P).1)
      (R n (List.mem_filter.mp N).1) (of_decide_eq_true (List.mem_filter.mp P).2)
      (of_decide_eq_true (List.mem_filter.mp N).2)

theorem eliminate_combinations (base rs : List Row) (js : List ℕ)
    (R : ∀ r∈rs, Combination base r) :
    ∀ r∈eliminate js rs, Combination base r := by
  induction js generalizing rs with
  | nil => exact R
  | cons j js ih => exact ih _ (project_combinations base rs j R)

theorem addCoeff_keys (a : Term ℕ) (ts : List (Term ℕ)) (i : ℕ) :
    i∈(addCoeff a ts).map Prod.fst ↔ i=a.1 ∨ i∈ts.map Prod.fst := by
  induction ts with
  | nil => simp [addCoeff]
  | cons t ts ih =>
    by_cases E : a.1=t.1
    · simp [addCoeff,E]
    · simp only [addCoeff,if_neg E,List.map_cons,List.mem_cons,ih]
      tauto

theorem nodup_addCoeff (a : Term ℕ) (ts : List (Term ℕ))
    (W : (ts.map Prod.fst).Nodup) : ((addCoeff a ts).map Prod.fst).Nodup := by
  induction ts with
  | nil => simp [addCoeff]
  | cons t ts ih =>
    simp only [List.map_cons,List.nodup_cons] at W
    by_cases E : a.1=t.1
    · simpa only [addCoeff,if_pos E,List.map_cons,List.nodup_cons]
    · simp only [addCoeff,if_neg E,List.map_cons,List.nodup_cons]
      exact ⟨fun V => ((addCoeff_keys a ts _).mp V).elim (fun J => E J.symm) W.1,ih W.2⟩

theorem nodup_normalize (ts : List (Term ℕ)) : ((normalize ts).map Prod.fst).Nodup := by
  induction ts with
  | nil => simp [normalize]
  | cons t ts ih => exact nodup_addCoeff t _ ih

theorem dot_delta_zero (ts : List (Term ℕ)) (j : ℕ) (H : j∉ts.map Prod.fst) :
    dot (fun i => if i=j then 1 else 0) ts=0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    simp only [List.map_cons,List.mem_cons,not_or] at H
    have E : i≠j := Ne.symm H.1
    change a*(if i=j then 1 else 0)+dot (fun i => if i=j then 1 else 0) ts=0
    rw [ih H.2,if_neg E,mul_zero,add_zero]

theorem dot_delta_eq (ts : List (Term ℕ)) (t : Term ℕ)
    (W : (ts.map Prod.fst).Nodup) (R : t∈ts) :
    dot (fun j => if j=t.1 then 1 else 0) ts=t.2 := by
  induction ts with
  | nil => contradiction
  | cons a as ih =>
    simp only [List.map_cons,List.nodup_cons] at W
    rcases List.mem_cons.mp R with rfl|R
    · change t.2*(if t.1=t.1 then 1 else 0)+dot (fun j => if j=t.1 then 1 else 0) as=t.2
      rw [dot_delta_zero _ _ W.1]
      simp
    · have E : a.1≠t.1 := fun K => W.1 (K ▸ List.mem_map.mpr ⟨t,R,rfl⟩)
      change a.2*(if a.1=t.1 then 1 else 0)+dot (fun j => if j=t.1 then 1 else 0) as=t.2
      rw [ih W.2 R,if_neg E,mul_zero,zero_add]

theorem closes_of_constant (r : Row) (C : ∀ v,dot v r.terms=0) (N : r.rhs<0) :
    closes r=true := by
  simp only [closes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨N,fun t T => ?_⟩
  have V := dot_delta_eq _ t (nodup_normalize r.terms) T
  rw [dot_normalize,C] at V
  exact V.symm

theorem rational_false_close (A : Numbered) (W : wellScoped A.width A.rows)
    (N : ¬RationalFeasible A.rows) : ∃ us,checkNumbered A (.close us)=true := by
  let final := eliminate (List.range A.width) A.rows
  have Z : Fits [] final := eliminate_fits _ _ (fun r R t T => List.mem_range.mpr (W r R t T))
  have Neg : ∃ r∈final,r.rhs<0 := by
    by_contra! H
    exact N ((eliminate_feasible _ _).mp ((empty_fits _ Z).mpr H))
  obtain ⟨r,R,N⟩ := Neg
  obtain ⟨us,c,C,E,D⟩ := eliminate_combinations A.rows A.rows _
    (fun t T => combination_input A.rows t T) r R
  have T : r.terms=[] := by
    cases H : r.terms with
    | nil => rfl
    | cons t ts => exact (List.not_mem_nil (Z r R t (by simp [H]))).elim
  refine ⟨us,?_⟩
  have CL : closes c=true := closes_of_constant c (fun v => by rw [D v,T]; rfl) (E.symm ▸ N)
  simp only [checkNumbered,Bool.and_eq_true,checkTree,C,CL,and_true]
  exact List.all_eq_true.mpr (fun r R => List.all_eq_true.mpr
    (fun t T => decide_eq_true (W r R t T)))

theorem combine_sound_rational (rs : List Row) (us : List Use) (r : Row)
    (A : combine rs us=some r) (v : ℕ→ℚ) (H : System v rs) : Holds v r := by
  induction us generalizing r with
  | nil =>
    cases A
    exact le_rfl
  | cons i us ih =>
    obtain ⟨j,k⟩ := i
    cases E : rs[j]? with
    | none => simp [combine,E] at A
    | some p =>
      cases U : combine rs us with
      | none => simp [combine,E,U] at A
      | some q =>
        have L : plusScaled k p q=r := by simpa [combine,E,U] using A
        subst r
        have P := H p (List.mem_of_getElem? E)
        have Q := ih q U
        change lin v (scale k p.terms++q.terms) ≤ (((k:ℤ)*p.rhs+q.rhs:ℤ):ℚ)
        rw [lin_append,lin_scale,Int.cast_add,Int.cast_mul,Int.cast_natCast]
        exact add_le_add (mul_le_mul_of_nonneg_left P (Nat.cast_nonneg k)) Q

theorem lin_addCoeff (v : ℕ→ℚ) (a : Term ℕ) (ts : List (Term ℕ)) :
    lin v (addCoeff a ts)=(a.2:ℚ)*v a.1+lin v ts := by
  induction ts with
  | nil => simp [addCoeff,lin]
  | cons t ts ih =>
    by_cases E : a.1=t.1
    · simp only [addCoeff,if_pos E,lin,List.map_cons,List.sum_cons,Int.cast_add]
      rw [E]
      ring
    · simp only [addCoeff,if_neg E]
      change (t.2:ℚ)*v t.1+lin v (addCoeff a ts)=(a.2:ℚ)*v a.1+
        ((t.2:ℚ)*v t.1+lin v ts)
      rw [ih]
      ring

theorem lin_normalize (v : ℕ→ℚ) (ts : List (Term ℕ)) :
    lin v (normalize ts)=lin v ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [normalize,lin_addCoeff,ih]
    rfl

theorem closes_false_rational (r : Row) (C : closes r=true)
    (v : ℕ→ℚ) (A : Holds v r) : False := by
  simp only [closes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at C
  have Z (ts : List (Term ℕ)) (H : ∀ t∈ts,t.2=0) : lin v ts=0 := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change (t.2:ℚ)*v t.1+lin v ts=0
      rw [H t (by simp),ih (fun u U => H u (List.mem_cons_of_mem _ U))]
      simp
  have E := Z _ C.2
  rw [lin_normalize] at E
  unfold Holds at A
  rw [E] at A
  exact (not_le_of_gt (show (r.rhs:ℚ)<0 from by exact_mod_cast C.1)) A

theorem rational_no_iff_close (A : Numbered) (W : wellScoped A.width A.rows) :
    (¬RationalFeasible A.rows) ↔ ∃ us,checkNumbered A (.close us)=true := by
  refine ⟨rational_false_close A W,?_⟩
  rintro ⟨us,P⟩ ⟨v,V⟩
  simp only [checkNumbered,Bool.and_eq_true,checkTree] at P
  have H := P.2
  cases E : combine A.rows us with
  | none => simp [E] at H
  | some r =>
      exact closes_false_rational r (by simpa [E] using H) v
        (combine_sound_rational _ _ _ E v V)

#print axioms rational_no_iff_close
#print axioms rational_false_close
end BurningVerified.Symbolic.Refute.Fourier
