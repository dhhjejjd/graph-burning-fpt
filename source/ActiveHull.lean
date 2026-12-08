import ActiveExists
set_option maxHeartbeats 5300000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

theorem firstActiveHit_data {d : ℕ} {base : List Row} (W : wellScoped d base)
    (B : BoundedRelaxation ⟨d,base⟩) (x v : QVec d) (F : System (extendRat x) base)
    (V : v≠0) (Z : ∀ i∈activeIndices base x,rationalRow (base.get i) v=0) :
    ∃ t : ℚ,0<t ∧ System (extendRat (x+t•v)) base ∧
      (activeIndices base x) ⊂ (activeIndices base (x+t•v)) := by
  have Q (i : Fin base.length) : rationalRow (base.get i) x≤(base.get i).rhs := by
    rw [rationalRow_eq_lin _ (W _ (List.get_mem _ i))]
    exact F _ (List.get_mem _ i)
  obtain ⟨t,T,Y,K,j,L,R,_⟩ := firstActiveHit (fun i=>rationalRow (base.get i))
    (fun i=>(base.get i).rhs) x v Q
    (fun i I=>Z i (by simpa only [activeIndices,Finset.mem_filter,Finset.mem_univ,true_and] using I))
    (bounded_has_forward W B x v F V)
  refine ⟨t,T,?_,?_⟩
  · intro r I
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp I
    change lin (extendRat (x+t•v)) (base.get i).terms ≤ _
    rw [← rationalRow_eq_lin _ (W _ (List.get_mem _ i))]
    exact Y i
  · have S : activeIndices base x ⊆ activeIndices base (x+t•v) := by
      intro i I
      simp only [activeIndices,Finset.mem_filter,Finset.mem_univ,true_and] at I ⊢
      exact K i I
    apply (Finset.ssubset_iff_of_subset S).mpr
    refine ⟨j,?_,?_⟩
    · simpa only [activeIndices,Finset.mem_filter,Finset.mem_univ,true_and] using R
    · simpa only [activeIndices,Finset.mem_filter,Finset.mem_univ,true_and] using L.ne

theorem numSlack_decrease {d : ℕ} (base : List Row) {x y : QVec d}
    (S : activeIndices base x ⊂ activeIndices base y) :
    base.length-(activeIndices base y).card < base.length-(activeIndices base x).card := by
  have L := Finset.card_lt_card S
  have U : (activeIndices base y).card≤base.length := by
    simpa using Finset.card_le_univ (activeIndices base y)
  omega

theorem opposedPoints_convex {d : ℕ} (x v : QVec d) {t u : ℚ} (T : 0<t) (U : 0<u) :
    let a := u/(t+u)
    let b := t/(t+u)
    0≤a ∧ 0≤b ∧ a+b=1 ∧ a•(x+t•v)+b•(x+u•(-v))=x := by
  dsimp
  have N : 0<t+u := add_pos T U
  refine ⟨div_nonneg U.le N.le,div_nonneg T.le N.le,?_,?_⟩
  · field_simp
    ring
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    field_simp
    ring

/-- Bounded rational feasible points obey every convex predicate that
    contains the feasible active points. No full-dimensionality assumption. -/
theorem bounded_active_induction {d : ℕ} {base : List Row} (W : wellScoped d base)
    (B : BoundedRelaxation ⟨d,base⟩) (inside : QVec d→Prop)
    (C : ∀ x y (a b : ℚ),0≤a → 0≤b → a+b=1 → inside x → inside y → inside (a•x+b•y))
    (H : ∀ x,System (extendRat x) base → ActivePoint base x → inside x) :
    ∀ x,System (extendRat x) base → inside x := by
  classical
  let slack (x : QVec d) := base.length-(activeIndices base x).card
  suffices P : ∀ m x, slack x=m → System (extendRat x) base → inside x by
    intro x F
    exact P _ x rfl F
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x F S
    by_cases K : ∀ v : QVec d,(∀ i∈activeIndices base x,rationalRow (base.get i) v=0)→v=0
    · exact H x S (active_selection_of_kernel base x W K)
    · push Not at K
      obtain ⟨v,V,N⟩ := K
      obtain ⟨t,T,P,J⟩ := firstActiveHit_data W B x v S N V
      have N' : -v≠0 := neg_ne_zero.mpr N
      have V' i (I : i∈activeIndices base x) : rationalRow (base.get i) (-v)=0 := by
        rw [map_neg,V i I,neg_zero]
      obtain ⟨u,U,Q,L⟩ := firstActiveHit_data W B x (-v) S N' V'
      have A := numSlack_decrease base J
      have D := numSlack_decrease base L
      change slack _ < slack x at A D
      rw [F] at A D
      obtain ⟨a,b,E,G⟩ := opposedPoints_convex x v T U
      have F₁ := ih _ A _ rfl P
      have F₂ := ih _ D _ rfl Q
      rw [← G]
      exact C _ _ _ _ a b E F₁ F₂

#print axioms bounded_active_induction
end BurningVerified.Symbolic.Refute.Transport
