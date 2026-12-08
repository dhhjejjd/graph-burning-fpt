import RefuteCore
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 1500000
namespace BurningVerified.Symbolic.Refute.Fourier

abbrev Row := Refute.Row

def coeff (j : ℕ) (ts : List (Term ℕ)) : ℤ :=
  (ts.map (fun t => if t.1=j then t.2 else 0)).sum

def outside (j : ℕ) (ts : List (Term ℕ)) : List (Term ℕ) :=
  ts.filter (fun t => t.1≠j)

def lin (v : ℕ→ℚ) (ts : List (Term ℕ)) : ℚ :=
  (ts.map (fun t => (t.2:ℚ)*v t.1)).sum

def Holds (v : ℕ→ℚ) (r : Row) : Prop := lin v r.terms ≤ r.rhs

def System (v : ℕ→ℚ) (rs : List Row) : Prop := ∀ r∈rs, Holds v r

theorem lin_append (v : ℕ→ℚ) (ts us : List (Term ℕ)) :
    lin v (ts++us)=lin v ts + lin v us := by simp [lin]

theorem lin_scale (v : ℕ→ℚ) (k : ℤ) (ts : List (Term ℕ)) :
    lin v (scale k ts)=(k:ℚ)*lin v ts := by
  induction ts with
  | nil => simp [lin,scale]
  | cons t ts ih =>
    obtain ⟨n,a⟩ := t
    change ((k*a:ℤ):ℚ)*v n+lin v (scale k ts)=(k:ℚ)*((a:ℚ)*v n+lin v ts)
    rw [ih,Int.cast_mul]
    ring

theorem coeff_append (j : ℕ) (ts us : List (Term ℕ)) :
    coeff j (ts++us)=coeff j ts+coeff j us := by simp [coeff]

theorem coeff_scale (j : ℕ) (k : ℤ) (ts : List (Term ℕ)) :
    coeff j (scale k ts)=k*coeff j ts := by
  induction ts with
  | nil => simp [scale,coeff]
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    change (if i=j then k*a else 0)+coeff j (scale k ts) =
      k*((if i=j then a else 0)+coeff j ts)
    rw [ih]
    split <;> ring

theorem lin_decompose (v : ℕ→ℚ) (j : ℕ) (ts : List (Term ℕ)) :
    lin v ts=(coeff j ts:ℚ)*v j+lin v (outside j ts) := by
  induction ts with
  | nil => simp [lin,coeff,outside]
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    by_cases E : i=j
    · subst i
      simp only [lin,coeff,outside,List.map_cons,List.sum_cons,if_true,
        List.filter_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false] at *
      rw [ih,Int.cast_add]
      ring
    · simp only [lin,coeff,outside,List.map_cons,List.sum_cons,E,if_false,zero_add,
        List.filter_cons,ne_eq,not_false_eq_true,decide_true,if_true] at *
      rw [ih]
      ring

theorem lin_omit_update (v : ℕ→ℚ) (j : ℕ) (x : ℚ) (ts : List (Term ℕ)) :
    lin (Function.update v j x) (outside j ts)=lin v (outside j ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    by_cases E : i=j
    · simpa [outside,E] using ih
    · simpa [outside,E,lin,Function.update_of_ne] using congrArg ((a:ℚ)*v i + ·) ih

def combineSigned (j : ℕ) (P N : Row) : Row :=
  let a := coeff j P.terms
  let b := -(coeff j N.terms)
  ⟨scale b P.terms ++ scale a N.terms,b*P.rhs+a*N.rhs⟩

def cutAt (j : ℕ) (rs : List Row) : List Row :=
  (rs.filter fun r => coeff j r.terms=0) ++
  ((rs.filter fun r => coeff j r.terms>0).flatMap fun P =>
    (rs.filter fun r => coeff j r.terms<0).map (combineSigned j P))

theorem cancel_coeff (j : ℕ) (P N : Row) : coeff j (combineSigned j P N).terms=0 := by
  simp only [combineSigned,coeff_append,coeff_scale]
  ring

theorem cutAt_free (j : ℕ) (rs : List Row) (r : Row) (H : r∈cutAt j rs) :
    coeff j r.terms=0 := by
  rcases List.mem_append.mp H with P|N
  · exact of_decide_eq_true (List.mem_filter.mp P).2
  · obtain ⟨p,_,A⟩ := List.mem_flatMap.mp N
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp A
    exact cancel_coeff j p n

theorem signed_rewrite (v : ℕ→ℚ) (j : ℕ) (P N : Row) :
    lin v (combineSigned j P N).terms =
      (-(coeff j N.terms : ℚ))*lin v P.terms+(coeff j P.terms:ℚ)*lin v N.terms := by
  simp [combineSigned,lin_append,lin_scale]

theorem signed_forward (v : ℕ→ℚ) (j : ℕ) (P N : Row)
    (a : 0<coeff j P.terms) (b : coeff j N.terms<0)
    (A : Holds v P) (B : Holds v N) : Holds v (combineSigned j P N) := by
  unfold Holds at *
  rw [signed_rewrite]
  simp only [combineSigned,Int.cast_add,Int.cast_mul,Int.cast_neg]
  have Za : (0:ℚ)≤coeff j P.terms := by exact_mod_cast a.le
  have Zb : (0:ℚ)≤-(coeff j N.terms:ℚ) := by
    apply neg_nonneg.mpr
    exact_mod_cast b.le
  exact add_le_add (mul_le_mul_of_nonneg_left A Zb) (mul_le_mul_of_nonneg_left B Za)

theorem cutAt_forward (v : ℕ→ℚ) (j : ℕ) (rs : List Row)
    (M : System v rs) : System v (cutAt j rs) := by
  intro r H
  rcases List.mem_append.mp H with A|B
  · exact M r (List.mem_filter.mp A).1
  · obtain ⟨p,P,A⟩ := List.mem_flatMap.mp B
    obtain ⟨n,N,rfl⟩ := List.mem_map.mp A
    obtain ⟨P,ap⟩ := List.mem_filter.mp P
    obtain ⟨N,an⟩ := List.mem_filter.mp N
    exact signed_forward v j p n (of_decide_eq_true ap) (of_decide_eq_true an) (M _ P) (M _ N)

def bound (v : ℕ→ℚ) (j : ℕ) (r : Row) : ℚ :=
  ((r.rhs:ℚ)-lin v (outside j r.terms))/(coeff j r.terms:ℚ)

theorem update_eval (v : ℕ→ℚ) (j : ℕ) (x : ℚ) (r : Row) :
    lin (Function.update v j x) r.terms=(coeff j r.terms:ℚ)*x+lin v (outside j r.terms) := by
  rw [lin_decompose (Function.update v j x) j,lin_omit_update,Function.update_self]

theorem update_pos (v : ℕ→ℚ) (j : ℕ) (x : ℚ) (r : Row) (P : 0<coeff j r.terms) :
    Holds (Function.update v j x) r ↔ x≤bound v j r := by
  have H : (0:ℚ)<coeff j r.terms := by exact_mod_cast P
  rw [Holds,update_eval,bound,le_div_iff₀ H,mul_comm x]
  exact le_sub_iff_add_le.symm

theorem update_neg (v : ℕ→ℚ) (j : ℕ) (x : ℚ) (r : Row) (N : coeff j r.terms<0) :
    Holds (Function.update v j x) r ↔ bound v j r≤x := by
  have H : (coeff j r.terms:ℚ)<0 := by exact_mod_cast N
  let a : ℚ := coeff j r.terms
  let B : ℚ := (r.rhs:ℚ)-lin v (outside j r.terms)
  have D : B/a≤x ↔ a*x≤B := by
    calc
      B/a≤x ↔ -x≤-(B/a) := neg_le_neg_iff.symm
      _ ↔ -x≤B/(-a) := by rw [div_neg]
      _ ↔ -x * -a≤B := le_div_iff₀ (by exact neg_pos.mpr H)
      _ ↔ a*x≤B := by rw [neg_mul_neg,mul_comm x]
  rw [Holds,update_eval]
  change a*x+lin v (outside j r.terms)≤r.rhs ↔ B/a≤x
  exact le_sub_iff_add_le.symm.trans D.symm

theorem update_zero (v : ℕ→ℚ) (j : ℕ) (x : ℚ) (r : Row) (Z : coeff j r.terms=0) :
    Holds (Function.update v j x) r ↔ Holds v r := by
  unfold Holds
  have D := lin_decompose v j r.terms
  rw [Z] at D
  simp at D
  rw [update_eval,Z,D]
  simp

theorem neg_le_pos (v : ℕ→ℚ) (j : ℕ) (P N : Row)
    (a : 0<coeff j P.terms) (b : coeff j N.terms<0)
    (W : Holds v (combineSigned j P N)) : bound v j N≤bound v j P := by
  have z : Holds (Function.update v j (bound v j P)) (combineSigned j P N) :=
    (update_zero v j _ _ (cancel_coeff j P N)).mpr W
  have Pexact : lin (Function.update v j (bound v j P)) P.terms = P.rhs := by
    rw [update_eval,bound,mul_comm,div_mul_cancel₀]
    · ring
    · exact ne_of_gt (by exact_mod_cast a)
  unfold Holds at z
  rw [signed_rewrite,Pexact] at z
  simp only [combineSigned,Int.cast_mul,Int.cast_add,Int.cast_neg] at z
  have R : (coeff j P.terms:ℚ)*lin (Function.update v j (bound v j P)) N.terms ≤
      (coeff j P.terms:ℚ)*(N.rhs:ℚ) := by linarith
  have Apos : (0:ℚ)<coeff j P.terms := by exact_mod_cast a
  exact (update_neg v j _ N b).mp ((mul_le_mul_iff_right₀ Apos).mp R)

private theorem max_member (ls : List ℚ) (l : ℚ) :
    ∃ x∈l::ls, ∀ a∈l::ls,a≤x := by
  induction ls generalizing l with
  | nil => exact ⟨l,by simp,by simp⟩
  | cons k ks ih =>
    obtain ⟨x,X,U⟩ := ih k
    rcases le_total l x with H|H
    · exact ⟨x,List.mem_cons_of_mem _ X,fun a A => by
        rcases List.mem_cons.mp A with rfl|A
        · exact H
        · exact U a A⟩
    · exact ⟨l,by simp,fun a A => by
        rcases List.mem_cons.mp A with rfl|A
        · rfl
        · exact (U a A).trans H⟩

private theorem min_member (ls : List ℚ) (l : ℚ) :
    ∃ x∈l::ls, ∀ a∈l::ls,x≤a := by
  induction ls generalizing l with
  | nil => exact ⟨l,by simp,by simp⟩
  | cons k ks ih =>
    obtain ⟨x,X,U⟩ := ih k
    rcases le_total x l with H|H
    · exact ⟨x,List.mem_cons_of_mem _ X,fun a A => by
        rcases List.mem_cons.mp A with rfl|A
        · exact H
        · exact U a A⟩
    · exact ⟨l,by simp,fun a A => by
        rcases List.mem_cons.mp A with rfl|A
        · rfl
        · exact H.trans (U a A)⟩

private theorem exists_interval (ls us : List ℚ)
    (H : ∀ l∈ls, ∀ u∈us,l≤u) :
    ∃ x : ℚ, (∀ l∈ls,l≤x) ∧ (∀ u∈us,x≤u) := by
  cases ls with
  | nil =>
    cases us with
    | nil => exact ⟨0,by simp⟩
    | cons u us =>
      obtain ⟨x,_,U⟩ := min_member us u
      exact ⟨x,by simp,U⟩
  | cons l ls =>
    obtain ⟨x,X,U⟩ := max_member ls l
    exact ⟨x,U,H x X⟩

theorem projection (v : ℕ→ℚ) (j : ℕ) (rs : List Row) :
    System v (cutAt j rs) ↔ ∃ x : ℚ,System (Function.update v j x) rs := by
  constructor
  · intro H
    let ls := rs.filter (fun r => coeff j r.terms<0)
    let us := rs.filter (fun r => coeff j r.terms>0)
    have pair (n : Row) (N : n∈ls) (p : Row) (P : p∈us) : bound v j n≤bound v j p := by
      refine neg_le_pos v j p n
        (of_decide_eq_true (List.mem_filter.mp P).2)
        (of_decide_eq_true (List.mem_filter.mp N).2) ?_
      exact H _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨p,P,List.mem_map.mpr ⟨n,N,rfl⟩⟩))
    obtain ⟨x,X,Y⟩ := exists_interval (ls.map (bound v j)) (us.map (bound v j)) (by
      rintro a A b B
      obtain ⟨n,N,rfl⟩ := List.mem_map.mp A
      obtain ⟨p,P,rfl⟩ := List.mem_map.mp B
      exact pair n N p P)
    refine ⟨x,?_⟩
    intro r R
    rcases lt_trichotomy (coeff j r.terms) 0 with N|Z|P
    · exact (update_neg v j x r N).mpr
        (X _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨R,decide_eq_true N⟩,rfl⟩))
    · exact (update_zero v j x r Z).mpr
        (H _ (List.mem_append_left _ (List.mem_filter.mpr ⟨R,decide_eq_true Z⟩)))
    · exact (update_pos v j x r P).mpr
        (Y _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨R,decide_eq_true P⟩,rfl⟩))
  · rintro ⟨x,X⟩ r R
    exact (update_zero _ _ _ _ (cutAt_free j rs r R)).mp (cutAt_forward _ j rs X r R)

#print axioms projection
end BurningVerified.Symbolic.Refute.Fourier
