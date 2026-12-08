import AffineRows
set_option maxHeartbeats 1500000

namespace BurningVerified.Symbolic.Refute.Transport

def Equivalent (a b : Row) : Prop :=
  a.rhs=b.rhs ∧ ∀ v,dot v a.terms=dot v b.terms

theorem round_exact (k : ℕ) (a b : Row) (E : roundRow k a=some b) :
    0<k ∧ b.rhs=a.rhs/(k:ℤ) ∧ ∀ v,dot v b.terms*(k:ℤ)=dot v a.terms := by
  unfold roundRow at E
  dsimp only at E
  split at E
  · rename_i T
    simp only [Bool.and_eq_true] at T
    injection E with W
    subst b
    refine ⟨of_decide_eq_true T.1,rfl,fun v => ?_⟩
    exact (dot_divTerms _ _ v (fun t S => of_decide_eq_true
      (List.all_eq_true.mp T.2 t S))).trans (dot_normalize v _)
  · contradiction

theorem round_from_multiple (k : ℕ) (a b : Row) (K : 0<k)
    (B : b.rhs=a.rhs/(k:ℤ)) (L : ∀ v,dot v b.terms*(k:ℤ)=dot v a.terms) :
    ∃ q,roundRow k a=some q ∧ Equivalent q b := by
  have D : ∀ t∈normalize a.terms,t.2%(k:ℤ)=0 := by
    intro t T
    let v : ℕ→ℤ := fun i=>if i=t.1 then 1 else 0
    have H : dot v (normalize a.terms)=t.2 :=
      Fourier.dot_delta_eq _ t (Fourier.nodup_normalize _) T
    rw [dot_normalize,← L] at H
    exact Int.emod_eq_zero_of_dvd ⟨dot v b.terms,by rw [← H,mul_comm]⟩
  let q : Row := ⟨divTerms k (normalize a.terms),a.rhs/k⟩
  have T : roundRow k a=some q := by
    have F : (normalize a.terms).all (fun t => decide (t.2%(k:ℤ)=0))=true :=
      List.all_eq_true.mpr (fun t U => decide_eq_true (D t U))
    simp [roundRow,K,F,q]
  refine ⟨q,T,B.symm,fun v => ?_⟩
  have Z : ((k:ℕ):ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt K)
  apply mul_right_cancel₀ Z
  exact ((round_exact k a q T).2.2 v).trans (L v).symm

theorem lift_round (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ) (k : ℕ) (a b : Row)
    (P : roundRow k a=some b) :
    ∃ r,roundRow k (lift C o a)=some r ∧ Equivalent r (lift C o b) := by
  obtain ⟨K,D,F⟩ := round_exact k a b P
  have Z : ((k:ℕ):ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt K)
  have S (v : ℕ→ℤ) :
      dot v (liftTerms C b.terms)*(k:ℤ)=dot v (liftTerms C a.terms) := by
    simpa only [liftTerms_dot] using F (fun i=>dot v (C i))
  apply round_from_multiple _ _ _ K
  · change b.rhs+dot o (liftTerms C b.terms) =
      (a.rhs+dot o (liftTerms C a.terms))/(k:ℤ)
    rw [← S o,Int.add_mul_ediv_right _ _ Z,D]
  · exact S

theorem Equivalent.round_congr (k : ℕ) (a b q : Row) (C : Equivalent a b)
    (E : roundRow k a=some q) : ∃ z,roundRow k b=some z ∧ Equivalent z q := by
  obtain ⟨K,D,F⟩ := round_exact k a q E
  exact round_from_multiple k b q K (C.1 ▸ D) (fun v => (F v).trans (C.2 v))

#print axioms lift_round
#print axioms Equivalent.round_congr
end BurningVerified.Symbolic.Refute.Transport
