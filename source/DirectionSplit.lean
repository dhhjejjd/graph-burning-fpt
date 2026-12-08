import CoordinateSplit
set_option maxHeartbeats 1800000
namespace BurningVerified.Symbolic.Refute.Fourier

def auxiliaryTerms (w : ℕ) (ts : List (Term ℕ)) : List (Term ℕ) :=
  (w,1)::scale (-1) ts

def auxiliary (A : Numbered) (ts : List (Term ℕ)) : Numbered :=
  ⟨A.width+1,⟨auxiliaryTerms A.width ts,0⟩::
    ⟨scale (-1) (auxiliaryTerms A.width ts),0⟩::A.rows⟩

theorem auxiliary_scope (A : Numbered) (ts : List (Term ℕ))
    (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width) :
    wellScoped (auxiliary A ts).width (auxiliary A ts).rows := by
  have G : ∀ t∈auxiliaryTerms A.width ts,t.1<A.width+1 := by
    intro t T
    rcases List.mem_cons.mp T with rfl|T
    · exact Nat.lt_succ_self _
    · obtain ⟨u,U,rfl⟩ := List.mem_map.mp T
      exact (S u U).trans (Nat.lt_succ_self _)
  intro r R
  rcases List.mem_cons.mp R with rfl|R
  · exact G
  · rcases List.mem_cons.mp R with rfl|R
    · intro t T
      obtain ⟨u,U,rfl⟩ := List.mem_map.mp T
      exact G u U
    · exact fun t T => (W r R t T).trans (Nat.lt_succ_self _)

theorem auxiliary_lin (w : ℕ) (ts : List (Term ℕ)) (v : ℕ→ℚ) :
    lin v (auxiliaryTerms w ts)=v w-lin v ts := by
  change (1:ℚ)*v w+lin v (scale (-1) ts)=_
  rw [lin_scale]
  simp [sub_eq_add_neg]

theorem auxiliary_decode (A : Numbered) (ts : List (Term ℕ)) (v : ℕ→ℚ)
    (H : System v (auxiliary A ts).rows) :
    System v A.rows ∧ v A.width=lin v ts := by
  let aux := auxiliaryTerms A.width ts
  have U := H (⟨aux,0⟩ : Row) (by simp [auxiliary,aux])
  have V := H (⟨scale (-1) aux,0⟩ : Row) (by simp [auxiliary,aux])
  change lin v aux≤0 at U
  change lin v (scale (-1) aux)≤0 at V
  rw [lin_scale] at V
  change -(1:ℚ)*lin v aux≤0 at V
  have E : lin v aux=0 := by linarith
  refine ⟨fun r R=>H r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ R)),?_⟩
  rw [show aux=auxiliaryTerms A.width ts from rfl,auxiliary_lin] at E
  exact sub_eq_zero.mp E

theorem lin_update_fresh (w : ℕ) (ts : List (Term ℕ)) (v : ℕ→ℚ) (x : ℚ)
    (S : ∀ t∈ts,t.1<w) : lin (Function.update v w x) ts=lin v ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (t.2:ℚ)*(Function.update v w x (t.1))+lin (Function.update v w x) ts=
      (t.2:ℚ)*v t.1+lin v ts
    rw [Function.update_of_ne (Nat.ne_of_lt (S t (by simp))),
      ih (fun u U=>S u (List.mem_cons_of_mem _ U))]

theorem auxiliary_encode (A : Numbered) (ts : List (Term ℕ)) (v : ℕ→ℚ)
    (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width)
    (V : System v A.rows) :
    ∃ u, System u (auxiliary A ts).rows ∧ u A.width=lin v ts := by
  let u := Function.update v A.width (lin v ts)
  have Q : u A.width=lin v ts := Function.update_self _ _ _
  have H : lin u (auxiliaryTerms A.width ts)=0 := by
    rw [auxiliary_lin,Q,lin_update_fresh _ _ _ _ S,sub_self]
  refine ⟨u,?_,Q⟩
  intro r R
  rcases List.mem_cons.mp R with rfl|R
  · change lin u (auxiliaryTerms A.width ts)≤0
    rw [H]
  · rcases List.mem_cons.mp R with rfl|R
    · change lin u (scale (-1) (auxiliaryTerms A.width ts))≤0
      rw [lin_scale,H,mul_zero]
    · have Z := V r R
      unfold Holds at Z ⊢
      rw [lin_update_fresh _ _ _ _ (W r R)]
      exact Z

/-- Threshold search for an arbitrary supplied integer normal, achieved
    by projecting one extra coordinate and replaying only on the original matrix. -/
def proposeDirection (A : Numbered) (ts : List (Term ℕ)) : Option Proof :=
  firstSplit A ts (thresholds (auxiliary A ts) A.width)

theorem proposeDirection_sound (A : Numbered) (ts : List (Term ℕ)) (p : Proof)
    (R : proposeDirection A ts=some p) : checkNumbered A p=true :=
  firstSplit_sound _ _ _ _ R

theorem proposeDirection_exact (A : Numbered) (ts : List (Term ℕ))
    (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width) :
    (∃ p,proposeDirection A ts=some p) ↔
    ∃ k : ℤ, ∀ v,System v A.rows → (k:ℚ)<lin v ts ∧ lin v ts<(k:ℚ)+1 := by
  rw [proposeDirection,firstSplit_spec]
  constructor
  · rintro ⟨b,_,R⟩
    exact ⟨b,(proposeSplit_exact A ts b W S).mp R⟩
  · rintro ⟨b,V⟩
    have G (v : ℕ→ℚ) (H : System v (auxiliary A ts).rows) :
        (b:ℚ)<v A.width ∧ v A.width<(b:ℚ)+1 := by
      obtain ⟨O,E⟩ := auxiliary_decode A ts v H
      exact E ▸ V v O
    obtain ⟨d,D,H⟩ := coordinate_threshold_complete (auxiliary A ts) A.width
      (auxiliary_scope A ts W S) b G
    refine ⟨d,D,(proposeSplit_exact A ts d W S).mpr ?_⟩
    intro v V'
    obtain ⟨u,U,E⟩ := auxiliary_encode A ts v W S V'
    exact E ▸ H u U

#print axioms proposeDirection_sound
#print axioms proposeDirection_exact
end BurningVerified.Symbolic.Refute.Fourier
