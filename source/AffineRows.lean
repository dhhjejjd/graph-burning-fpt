import PointClose
set_option maxHeartbeats 1200000

namespace BurningVerified.Symbolic.Refute.Transport

/-- The child coordinates are c_j·(x-x₀); c_j is the j-th list in the
    integral coordinate map. Origin shifts only the right side. -/
def liftTerms (C : ℕ→List (Term ℕ)) (ts : List (Term ℕ)) : List (Term ℕ) :=
  ts.flatMap fun t => scale t.2 (C t.1)

def lift (C : ℕ→List (Term ℕ)) (origin : ℕ→ℤ) (r : Row) : Row :=
  let ts := liftTerms C r.terms
  ⟨ts,r.rhs + dot origin ts⟩

theorem liftTerms_dot (C : ℕ→List (Term ℕ)) (ts : List (Term ℕ)) (v : ℕ→ℤ) :
    dot v (liftTerms C ts)=dot (fun i=>dot v (C i)) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change dot v (scale t.2 (C t.1) ++ liftTerms C ts)=
      t.2*dot v (C t.1)+dot (fun i=>dot v (C i)) ts
    rw [dot_append,dot_scale,ih]

theorem liftTerms_append (C : ℕ→List (Term ℕ)) (ts us : List (Term ℕ)) :
    liftTerms C (ts++us)=liftTerms C ts++liftTerms C us := by simp [liftTerms]

theorem scale_scale (a b : ℤ) (ts : List (Term ℕ)) : scale a (scale b ts)=scale (a*b) ts := by
  simp [scale,List.map_map,mul_assoc]

theorem liftTerms_scale (C : ℕ→List (Term ℕ)) (a : ℤ) (ts : List (Term ℕ)) :
    liftTerms C (scale a ts)=scale a (liftTerms C ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i,b⟩ := t
    change scale (a*b) (C i)++liftTerms C (scale a ts)=
      scale a (scale b (C i)++liftTerms C ts)
    have A (xs ys : List (Term ℕ)) : scale a (xs++ys)=scale a xs++scale a ys := by simp [scale]
    rw [ih,A,scale_scale]

theorem lift_plusScaled (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ) (a : ℕ) (p q : Row) :
    lift C o (plusScaled a p q)=plusScaled a (lift C o p) (lift C o q) := by
  simp only [lift,plusScaled,liftTerms_append,liftTerms_scale,dot_append,dot_scale]
  congr 1
  ring

theorem lift_low (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ) (ts : List (Term ℕ)) (b : ℤ) :
    lift C o (low ts b)=low (liftTerms C ts) (b+dot o (liftTerms C ts)) := rfl

theorem lift_high (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ) (ts : List (Term ℕ)) (b : ℤ) :
    lift C o (high ts b)=high (liftTerms C ts) (b+dot o (liftTerms C ts)) := by
  simp only [lift,high,liftTerms_scale,dot_scale]
  congr 1
  ring

theorem dot_diff (v w : ℕ→ℤ) (ts : List (Term ℕ)) :
    dot (fun i=>v i-w i) ts=dot v ts-dot w ts := by
  induction ts with
  | nil => simp [dot]
  | cons t ts ih =>
    change t.2*(v t.1-w t.1)+dot (fun i=>v i-w i) ts=
      t.2*v t.1+dot v ts-(t.2*w t.1+dot w ts)
    rw [ih]; ring

theorem lift_holds (C : ℕ→List (Term ℕ)) (o v : ℕ→ℤ) (r : Row) :
    (lift C o r).holds v ↔ r.holds (fun i=>dot v (C i)-dot o (C i)) := by
  unfold SparseRow.holds lift
  simp only [dot_diff,← liftTerms_dot]
  omega

#print axioms lift_plusScaled
#print axioms lift_high
#print axioms lift_holds
end BurningVerified.Symbolic.Refute.Transport
