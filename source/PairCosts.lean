import CachedPair

namespace BurningVerified.Volume

/-- Number of cached set positions; overlapping or even equal balls still
    occupy one separate position per center. -/
theorem pairRows_shape {n : ℕ} (edge : Fin n → Fin n → Bool) (k : ℕ)
    (row : List (Finset (Fin n))) :
    let Q := pairRows edge k row
    Q.small.length=k ∧ (Q.small.map List.length).sum=k*row.length ∧
      Q.lower.length=row.length ∧ Q.upper.length=row.length := by
  induction k generalizing row with
  | zero => simp [pairRows]
  | succ k I =>
    have V := I (row.map (grow edge))
    dsimp only at V
    simp only [List.length_map] at V
    simp [pairRows,V.1,V.2.1,V.2.2.1,V.2.2.2,Nat.succ_mul,Nat.add_comm]

/-- Upper bound on candidate pairs for the short-circuiting traversal, and
    exact number of cached ball slots. These are not bit-time bounds. -/
theorem pairRows_cells {n : ℕ} (edge : Fin n → Fin n → Bool) (k : ℕ) :
    let Q := pairRows edge k (fronts edge 0)
    (Q.small.map List.length).sum+Q.lower.length+Q.upper.length=(k+2)*n ∧
    Q.upper.length*Q.lower.length=n*n := by
  have R : (fronts edge 0).length=n := by simp [fronts]
  have ⟨_,X,Y,Z⟩ := pairRows_shape edge k (fronts edge 0)
  simp only [R] at X Y Z
  dsimp only
  rw [X,Y,Z]
  constructor
  · rw [Nat.add_mul]
    omega
  · rfl

#print axioms pairRows_shape
#print axioms pairRows_cells
end BurningVerified.Volume
