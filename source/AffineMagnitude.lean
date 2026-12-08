import AffineRows
set_option maxHeartbeats 1200000
namespace BurningVerified.Symbolic.Refute.Transport

theorem liftTerm_length (C : ℕ→List (Term ℕ)) (ts : List (Term ℕ)) (n : ℕ)
    (K : ∀ t∈ts,(C t.1).length≤n) : (liftTerms C ts).length≤ts.length*n := by
  induction ts with
  | nil => simp [liftTerms]
  | cons t ts ih =>
    have V := ih (fun u U=>K u (List.mem_cons_of_mem _ U))
    have T := K t (by simp)
    change (scale t.2 (C t.1) ++ liftTerms C ts).length≤(ts.length+1)*n
    rw [List.length_append,Nat.add_mul,one_mul]
    have E : (scale t.2 (C t.1)).length=(C t.1).length := by simp [scale]
    rw [E]
    omega

theorem liftTerm_magnitude (C : ℕ→List (Term ℕ)) (ts : List (Term ℕ)) (B K : ℕ)
    (S : ∀ t∈ts,t.2.natAbs≤B)
    (V : ∀ t∈ts,∀ u∈C t.1,u.2.natAbs≤K) :
    ∀ r∈liftTerms C ts,r.2.natAbs≤B*K := by
  intro r R
  obtain ⟨t,T,P⟩ := List.mem_flatMap.mp R
  obtain ⟨u,U,rfl⟩ := List.mem_map.mp P
  change (t.2*u.2).natAbs≤B*K
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (S t T) (V t T u U)

theorem dot_magnitude (v : ℕ→ℤ) (ts : List (Term ℕ)) (B O : ℕ)
    (S : ∀ t∈ts,t.2.natAbs≤B) (H : ∀ t∈ts,(v t.1).natAbs≤O) :
    (dot v ts).natAbs≤ts.length*(B*O) := by
  induction ts with
  | nil => simp [dot]
  | cons t ts ih =>
    have T := Int.natAbs_add_le (t.2*v t.1) (dot v ts)
    have V := Nat.mul_le_mul (S t (by simp)) (H t (by simp))
    have U := ih (fun a A=>S a (List.mem_cons_of_mem _ A)) (fun a A=>H a (List.mem_cons_of_mem _ A))
    change (t.2*v t.1+dot v ts).natAbs≤(ts.length+1)*(B*O)
    rw [Nat.add_mul,one_mul]
    rw [Int.natAbs_mul] at T
    omega

/-- A concrete one-stage bound. Bounds on the sizes of the derived
    unimodular coordinate maps themselves are a separate problem. -/
theorem lifted_rhs_magnitude (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ) (r : Row) (n B K O : ℕ)
    (N : ∀ t∈r.terms,(C t.1).length≤n)
    (S : ∀ t∈r.terms,t.2.natAbs≤B)
    (V : ∀ t∈r.terms,∀ u∈C t.1,u.2.natAbs≤K)
    (H : ∀ j,(o j).natAbs≤O) :
    (lift C o r).rhs.natAbs≤r.rhs.natAbs+r.terms.length*n*(B*K*O) := by
  change (r.rhs+dot o (liftTerms C r.terms)).natAbs≤_
  apply (Int.natAbs_add_le _ _).trans
  apply Nat.add_le_add_left
  exact (dot_magnitude o _ (B*K) O (liftTerm_magnitude C r.terms B K S V)
    (fun t _=>H t.1)).trans (Nat.mul_le_mul_right _ (liftTerm_length C r.terms n N))

#print axioms lifted_rhs_magnitude
end BurningVerified.Symbolic.Refute.Transport
