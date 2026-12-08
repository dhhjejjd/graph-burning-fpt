import DimRefute
import WindowShape
set_option maxHeartbeats 2000000
namespace BurningVerified.Symbolic.Refute.Transport

theorem proof_leaves_pos (p : Proof) : 1≤(proofShape p).leaves := by
  induction p <;> simp_all [proofShape,Shape.leaves]
  omega

theorem leafSum_length (ps : List Proof) : ps.length≤leafSum ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have A := proof_leaves_pos p
    simp only [List.length_cons,leafSum,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem mapM_length {α β : Type*} (f : α→Option β) (xs : List α) (ys : List β)
    (H : xs.mapM f=some ys) : ys.length=xs.length := by
  induction xs generalizing ys with
  | nil => cases H; rfl
  | cons x xs ih =>
    cases X : f x with
    | none => simp [List.mapM_cons,X] at H
    | some y =>
      cases Y : xs.mapM f with
      | none => simp [List.mapM_cons,X,Y] at H
      | some ys' =>
        have E : y::ys'=ys := by simpa [List.mapM_cons,X,Y] using H
        subst ys
        simp [ih _ Y]

theorem windowWith_leaves {n : ℕ} (solve : Numbered→Option Proof)
    (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ) (size : ℕ) (p : Proof)
    (H : windowWith solve a base lo size=some p) : size+2≤(proofShape p).leaves := by
  unfold windowWith at H
  cases L : Fourier.completeProducer ⟨n+1,low (denseTerms a) (lo-1)::base⟩ with
  | none => simp [L] at H
  | some l =>
    cases R : Fourier.completeProducer ⟨n+1,windowEnd a base lo size⟩ with
    | none => simp [L,R] at H
    | some r =>
      cases C : (windowChildren a base lo size).mapM solve with
      | none => simp [L,R,C] at H
      | some ps =>
        have Q := (compileWindow_counts a base lo ps l r p (by simpa [L,R,C] using H)).2
        have E := mapM_length _ _ _ C
        rw [children_length] at E
        have T := leafSum_length ps
        have U := proof_leaves_pos l
        have V := proof_leaves_pos r
        omega

#print axioms windowWith_leaves
end BurningVerified.Symbolic.Refute.Transport
