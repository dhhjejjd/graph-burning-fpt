import LiftedPayload
import AffineMagnitude
set_option maxHeartbeats 5000000
namespace BurningVerified.Symbolic.Refute.Transport

/-- Bounds numeric payload excluding row IDs and proof shape. A split
    threshold travels unchanged through direct lifts. -/
def PurePayload (terms coeff uses mult level : ℕ) : Proof→Prop
  | .close us => us.length≤uses ∧ ∀ u∈us,u.2≤mult
  | .split ts k p q => ts.length≤terms ∧ (∀ t∈ts,t.2.natAbs≤coeff) ∧
      k.natAbs≤level ∧ PurePayload terms coeff uses mult level p ∧ PurePayload terms coeff uses mult level q
  | _ => False

theorem chart_length_bound {n : ℕ} (a : Fin (n+1)→ℤ) (j : ℕ) :
    (chart a j).length≤n+1 := by
  unfold chart
  split <;> simp [denseTerms]

theorem directPure_payload {n : ℕ} (a : Fin (n+1)→ℤ) (A : ℕ) (N : ∀ i,fitsHeight A (a i))
    (i j : ℕ) (hs : List ℤ) (B : ℕ) (H : ∀ z∈hs,z.natAbs≤B)
    (p q : Proof) (E : directPure a i j hs p=some q)
    (terms coeff uses mult level : ℕ) (P : PurePayload terms coeff uses mult level p) :
    PurePayload (terms*(n+1)) (coeff*2^(n*(A+1))) (uses+1) (max mult (uses*(B*mult))) level q := by
  induction p generalizing i j hs q with
  | close us =>
    unfold directPure at E
    obtain ⟨h,T,F⟩ := Option.bind_eq_some_iff.mp E
    cases F
    have ⟨L,C⟩ := P
    refine ⟨?_,?_⟩
    · have S := extraUse_small i j h
      simp only [List.length_append]
      omega
    · intro u U
      exact (liftedClose_multiplier_bound hs us h i j B mult T H C u U).trans
        (max_le_max le_rfl (Nat.mul_le_mul_right _ L))
  | point bad pins => exact P.elim
  | cut rows div p ih => exact P.elim
  | split ts k l r ihl ihr =>
    unfold directPure at E
    obtain ⟨p,Q,E⟩ := Option.bind_eq_some_iff.mp E
    obtain ⟨q,R,E⟩ := Option.bind_eq_some_iff.mp E
    cases E
    obtain ⟨L,C,K,PL,PR⟩ := P
    have B' : ∀ z∈0::hs,z.natAbs≤B := by
      intro z Z
      rcases List.mem_cons.mp Z with rfl|Z
      · simp
      · exact H z Z
    refine ⟨(liftTerm_length (chart a) ts (n+1) (fun t _=>chart_length_bound a t.1)).trans
      (Nat.mul_le_mul_right _ L),?_,K,ihl _ _ _ B' _ Q PL,ihr _ _ _ B' _ R PR⟩
    exact liftTerm_magnitude _ _ _ _ C (fun t _ u U=>chart_term_height a A N t.1 u U)

theorem directSliceLift_payload {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row)
    (A H : ℕ) (N : ∀ i,fitsHeight A (a i)) (K : fitsHeight H k) (AH : A≤H)
    (B : matrixHeight ⟨n+1,base⟩ H) (p q : Proof) (E : directSliceLift a k base p=some q)
    (terms coeff uses mult level : ℕ) (P : PurePayload terms coeff uses mult level p) :
    PurePayload (terms*(n+1)) (coeff*2^(n*(A+1))) (uses+1)
      (max mult (uses*(2^((n+1)+H+n*(A+1))*mult))) level q := by
  have C : ∀ r∈activeRows a k base,rowHeight (n+1) H r := by
    intro r R
    rcases List.mem_cons.mp R with rfl|R
    · exact low_height _ _ _ (fun i=>fitsHeight_mono AH (N i)) K
    rcases List.mem_cons.mp R with rfl|R
    · exact before_height _ _ _ (fun i=>fitsHeight_mono AH (N i)) K
    · exact B r R
  have D : ∀ z∈headRows a (activeRows a k base),z.natAbs≤2^((n+1)+H+n*(A+1)) := by
    intro z Z
    obtain ⟨r,R,rfl⟩ := List.mem_map.mp Z
    exact (pulled_height a (coeffOf (n+1) r.terms) A H N (C r R).2).1
  unfold directSliceLift at E
  dsimp only at E
  split at E
  · exact directPure_payload a A N 0 1 _ _ D p q E terms coeff uses mult level P
  · contradiction

#print axioms directPure_payload
#print axioms directSliceLift_payload
end BurningVerified.Symbolic.Refute.Transport
