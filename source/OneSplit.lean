import FourierProducer
import SliceCompiler
set_option maxHeartbeats 1600000

namespace BurningVerified.Symbolic.Refute.Fourier

def leftSystem (A : Numbered) (ts : List (Term ℕ)) (b : ℤ) : Numbered :=
  ⟨A.width,low ts b::A.rows⟩

def rightSystem (A : Numbered) (ts : List (Term ℕ)) (b : ℤ) : Numbered :=
  ⟨A.width,high ts b::A.rows⟩

theorem addScopedRow {w : ℕ} {rs : List Row} (W : wellScoped w rs) (r : Row)
    (S : ∀ t∈r.terms,t.1<w) : wellScoped w (r::rs) := by
  intro u U
  rcases List.mem_cons.mp U with rfl|U
  · exact S
  · exact W u U

theorem scoped_left (A : Numbered) (ts : List (Term ℕ)) (b : ℤ)
    (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width) :
    wellScoped (leftSystem A ts b).width (leftSystem A ts b).rows :=
  addScopedRow W _ S

theorem scoped_right (A : Numbered) (ts : List (Term ℕ)) (b : ℤ)
    (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width) :
    wellScoped (rightSystem A ts b).width (rightSystem A ts b).rows := by
  apply addScopedRow W
  intro t T
  obtain ⟨u,U,rfl⟩ := List.mem_map.mp T
  exact S u U

/-- A given split is a complete rational-children tactic, not
    a search over candidate normals. The children contain single close leaves. -/
def proposeSplit (A : Numbered) (ts : List (Term ℕ)) (b : ℤ) : Option Proof := do
  if Transport.scopeCheck A.width A.rows && ts.all (fun t=>decide (t.1<A.width)) then
    let p ← completeProducer (leftSystem A ts b)
    let q ← completeProducer (rightSystem A ts b)
    pure (.split ts b p q)
  else none

theorem proposeSplit_sound (A : Numbered) (ts : List (Term ℕ)) (b : ℤ) (p : Proof)
    (H : proposeSplit A ts b=some p) : checkNumbered A p=true := by
  unfold proposeSplit at H
  split at H
  · rename_i G
    simp only [Bool.and_eq_true] at G
    have W := (Transport.scoped_exact _ _).mp G.1
    have U (t : Term ℕ) (T : t∈ts) : t.1<A.width :=
      of_decide_eq_true (List.all_eq_true.mp G.2 t T)
    cases E : completeProducer (leftSystem A ts b) with
    | none => simp [E] at H
    | some p' =>
      cases R : completeProducer (rightSystem A ts b) with
      | none => simp [E,R] at H
      | some q' =>
        simp only [E,R] at H
        change some (.split ts b p' q')=some p at H
        cases H
        have L := completeProducer_sound _ (scoped_left A ts b W U) _ E
        have K := completeProducer_sound _ (scoped_right A ts b W U) _ R
        simp only [checkNumbered,Bool.and_eq_true] at L K ⊢
        simp only [checkTree,Bool.and_eq_true]
        exact ⟨G.1,⟨⟨G.2,L.2⟩,K.2⟩⟩
  · contradiction

theorem proposeSplit_exists (A : Numbered) (ts : List (Term ℕ)) (b : ℤ)
    (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width)
    (L : ¬RationalFeasible (leftSystem A ts b).rows)
    (R : ¬RationalFeasible (rightSystem A ts b).rows) :
    ∃ p,proposeSplit A ts b=some p := by
  obtain ⟨p,P⟩ := (completeProducer_exact _ (scoped_left A ts b W S)).mpr L
  obtain ⟨q,Q⟩ := (completeProducer_exact _ (scoped_right A ts b W S)).mpr R
  have T : ts.all (fun t=>decide (t.1<A.width))=true :=
    List.all_eq_true.mpr (fun t U=> decide_eq_true (S t U))
  exact ⟨.split ts b p q,by simp [proposeSplit,(Transport.scoped_exact _ _).mpr W,T,P,Q]⟩

theorem left_right_no_iff (A : Numbered) (ts : List (Term ℕ)) (b : ℤ) :
    ((¬RationalFeasible (leftSystem A ts b).rows) ∧
      ¬RationalFeasible (rightSystem A ts b).rows) ↔
    ∀ v, System v A.rows → (b:ℚ)<lin v ts ∧ lin v ts<(b:ℚ)+1 := by
  have left (v : ℕ→ℚ) : Holds v (low ts b) ↔ lin v ts≤(b:ℚ) := Iff.rfl
  have right (v : ℕ→ℚ) : Holds v (high ts b) ↔ (b:ℚ)+1≤lin v ts := by
    unfold Holds high
    simp only [lin_scale,Int.cast_neg,Int.cast_one,Int.cast_add,neg_one_mul]
    exact neg_le_neg_iff
  have extend (v : ℕ→ℚ) (r : Row) (H : System v A.rows) (P : Holds v r) :
      System v (r::A.rows) := by
    intro a T
    rcases List.mem_cons.mp T with rfl|T
    · exact P
    · exact H a T
  have restrict (v : ℕ→ℚ) (r : Row) (H : System v (r::A.rows)) : System v A.rows :=
    fun a T=> H a (List.mem_cons_of_mem _ T)
  constructor
  · rintro ⟨L,R⟩ v H
    exact ⟨lt_of_not_ge (fun U=>L ⟨v,extend v _ H ((left v).mpr U)⟩),
      lt_of_not_ge (fun U=>R ⟨v,extend v _ H ((right v).mpr U)⟩)⟩
  · intro H
    constructor
    · rintro ⟨v,V⟩
      exact (not_le_of_gt (H v (restrict v _ V)).1) ((left v).mp (V _ (by simp [leftSystem])))
    · rintro ⟨v,V⟩
      exact (not_le_of_gt (H v (restrict v _ V)).2) ((right v).mp (V _ (by simp [rightSystem])))

theorem proposeSplit_exact (A : Numbered) (ts : List (Term ℕ)) (b : ℤ)
    (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width) :
    (∃ p,proposeSplit A ts b=some p) ↔
      ∀ v, System v A.rows → (b:ℚ)<lin v ts ∧ lin v ts<(b:ℚ)+1 := by
  rw [← left_right_no_iff]
  constructor
  · rintro ⟨p,H⟩
    unfold proposeSplit at H
    split at H
    · cases E : completeProducer (leftSystem A ts b) with
      | none => simp [E] at H
      | some q =>
        cases Q : completeProducer (rightSystem A ts b) with
        | none => simp [E,Q] at H
        | some t =>
          exact ⟨(completeProducer_exact _ (scoped_left A ts b W S)).mp ⟨q,E⟩,
            (completeProducer_exact _ (scoped_right A ts b W S)).mp ⟨t,Q⟩⟩
    · contradiction
  · rintro ⟨L,R⟩
    exact proposeSplit_exists A ts b W S L R

/-- A claimed fractional constant of the rational relaxation is enough:
    the producer supplies both independent rational certificates. -/
theorem fixed_fractional_split (A : Numbered) (ts : List (Term ℕ)) (num den : ℤ)
    (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width)
    (D : 0<den) (N : num%den≠0)
    (K : ∀ v, System v A.rows → (den:ℚ)*lin v ts=(num:ℚ)) :
    ∃ p,proposeSplit A ts (num/den)=some p := by
  apply (proposeSplit_exact A ts (num/den) W S).mpr
  intro v V
  have R := Int.emod_add_mul_ediv num den
  have L := Int.emod_nonneg num D.ne'
  have U := Int.emod_lt_of_pos num D
  have X : den*(num/den)<num := by omega
  have Y : num<den*((num/den)+1) := by rw [mul_add,mul_one]; omega
  have D' : (0:ℚ)<den := by exact_mod_cast D
  have LX : (den:ℚ)*((num/den:ℤ):ℚ)<(num:ℚ) := by exact_mod_cast X
  have HY : (num:ℚ)<(den:ℚ)*(((num/den:ℤ):ℚ)+1) := by exact_mod_cast Y
  rw [← K v V] at LX HY
  exact ⟨(mul_lt_mul_iff_right₀ D').mp LX,(mul_lt_mul_iff_right₀ D').mp HY⟩

#print axioms fixed_fractional_split
#print axioms proposeSplit_sound
#print axioms proposeSplit_exact
end BurningVerified.Symbolic.Refute.Fourier
