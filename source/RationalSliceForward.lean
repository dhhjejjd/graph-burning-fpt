import TightHull
set_option maxHeartbeats 2300000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

def wholeChart {n : ℕ} (a : Fin (n+1)→ℤ) (i : ℕ) : List (Term ℕ) :=
  if i=n then denseTerms a else chart a i

theorem wholeChart_scope {n : ℕ} (a : Fin (n+1)→ℤ) (i : ℕ) (I : i<n+1) :
    ∀ t∈wholeChart a i,t.1<n+1 := by
  by_cases E : i=n
  · simpa [wholeChart,E] using dense_scope a
  · simpa [wholeChart,E] using chart_scope a i (by omega)

theorem wholeChart_dot {n : ℕ} (a : Fin (n+1)→ℤ) (P : divisor a=1) (v : ℕ→ℤ) :
    dot v (wholeChart a n)=(normalForm a (fun i=>v i.val)).1 ∧
      (fun j : Fin n=>dot v (wholeChart a j.val))=(normalForm a (fun i=>v i.val)).2 := by
  constructor
  · rw [wholeChart,if_pos rfl,dense_dot,normalForm_spec,P,Nat.cast_one,one_mul]
  · funext i
    simpa [wholeChart,i.isLt.ne] using chart_dot a v i

theorem rational_inverse_push {n : ℕ} (a : Fin (n+1)→ℤ) (P : divisor a=1) (v : ℕ→ℚ)
    (k : ℤ) (K : lin v (denseTerms a)=(k:ℚ)) (i : Fin (n+1)) :
    inverseLift a k (fun j=>lin v (chart a j)) i.val=v i.val := by
  have E : lin v (liftTerms (wholeChart a) (inverseChart a i.val))=lin v [(i.val,1)] := by
    apply integer_dot_extends _ _
      (liftTerms_scope _ _ (inverse_scope a i.val) (wholeChart_scope a))
    · intro t T
      cases List.mem_singleton.mp T
      exact i.isLt
    · intro z
      rw [liftTerms_dot,inverse_dot]
      obtain ⟨L,U⟩ := wholeChart_dot a P z
      rw [L,U,Prod.eta,AddEquiv.symm_apply_apply]
      simp [dot]
  rw [lin_liftTerms] at E
  have H : ∀ j<n+1,Function.update (fun j=>lin v (chart a j)) n (k:ℚ) j=
      lin v (wholeChart a j) := by
    intro j _
    by_cases D : j=n
    · subst j
      simp [wholeChart,K]
    · simp [wholeChart,D]
  have T : lin (Function.update (fun j=>lin v (chart a j)) n (k:ℚ)) (inverseChart a i.val)=
      lin (fun j=>lin v (wholeChart a j)) (inverseChart a i.val) := by
    unfold lin
    congr 1
    apply List.map_congr_left
    intro t Z
    exact congrArg (fun q : ℚ=>(t.2:ℚ)*q) (H _ (inverse_scope a i.val t Z))
  change lin (Function.update (fun j=>lin v (chart a j)) n (k:ℚ)) (inverseChart a i.val)=_
  rw [T,E]
  simp [lin]

theorem child_rational_push {n : ℕ} (a : Fin (n+1)→ℤ) (P : divisor a=1)
    (k : ℤ) (base : List Row) (W : wellScoped (n+1) base) (v : ℕ→ℚ)
    (V : System v base) (K : lin v (denseTerms a)=(k:ℚ)) :
    System (fun j=>lin v (chart a j)) (childSystem a k base).rows := by
  let y : ℕ→ℚ := fun j=>lin v (chart a j)
  intro r R
  obtain ⟨t,T,rfl⟩ := List.mem_map.mp R
  have X := inverse_row_q a k t (W t T) y
  have E : lin (inverseLift a k y) t.terms=lin v t.terms := by
    unfold lin
    congr 1
    apply List.map_congr_left
    intro u U
    rw [rational_inverse_push a P v k K (⟨u.1,W t T u U⟩ : Fin (n+1))]
  rw [E] at X
  have H := V t T
  unfold Holds at H ⊢
  change lin y (childRow a k t).terms≤((t.rhs-headCoeff a (coeffOf (n+1) t.terms)*k:ℤ):ℚ)
  push_cast
  linarith

theorem active_child_feasible {n : ℕ} (a : Fin (n+1)→ℤ) (P : divisor a=1)
    (k : ℤ) (base : List Row) (W : wellScoped (n+1) base) (v : ℕ→ℚ)
    (V : System v base) (K : lin v (denseTerms a)=(k:ℚ)) :
    RationalFeasible (childSystem a k (activeRows a k base)).rows := by
  have G : wellScoped (n+1) (activeRows a k base) :=
    addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  have B : System v (activeRows a k base) := by
    intro r R
    rcases List.mem_cons.mp R with rfl|R
    · change lin v (denseTerms a)≤(k:ℚ)
      rw [K]
    · rcases List.mem_cons.mp R with rfl|R
      · rw [before_rat,K]
      · exact V r R
  exact ⟨_,child_rational_push a P k _ G v B K⟩

#print axioms child_rational_push
end BurningVerified.Symbolic.Refute.Transport
