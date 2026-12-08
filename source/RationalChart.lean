import WindowSemantics
open scoped BigOperators
set_option maxHeartbeats 2600000

namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice
open Fourier

theorem lin_liftTerms (C : ℕ→List (Term ℕ)) (ts : List (Term ℕ)) (v : ℕ→ℚ) :
    lin v (liftTerms C ts)=lin (fun i=>lin v (C i)) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change lin v (scale t.2 (C t.1)++liftTerms C ts)=
      (t.2:ℚ)*lin v (C t.1)+lin (fun i=>lin v (C i)) ts
    rw [lin_append,lin_scale,ih]

theorem liftTerms_scope {n m : ℕ} (C : ℕ→List (Term ℕ)) (ts : List (Term ℕ))
    (W : ∀ t∈ts,t.1<n) (S : ∀ i<n,∀ t∈C i,t.1<m) :
    ∀ t∈liftTerms C ts,t.1<m := by
  intro t T
  obtain ⟨u,U,Y⟩ := List.mem_flatMap.mp T
  obtain ⟨z,Z,rfl⟩ := List.mem_map.mp Y
  exact S u.1 (W u U) z Z

def qform {n : ℕ} (a : Fin n→ℤ) (v : Fin n→ℚ) : ℚ := ∑ i,(a i:ℚ)*v i

theorem sparse_lin {n : ℕ} (ts : List (Term ℕ)) (S : ∀ t∈ts,t.1<n) (v : ℕ→ℚ) :
    lin v ts=qform (coeffOf n ts) (fun i=>v i.val) := by
  induction ts with
  | nil => simp [lin,qform,coeffOf,coeff]
  | cons t ts ih =>
    let i : Fin n := ⟨t.1,S t (by simp)⟩
    have U : ∀ t'∈ts,t'.1<n := fun u V=>S u (List.mem_cons_of_mem t V)
    change (t.2:ℚ)*v t.1+lin v ts=
      qform (fun j=>(if i.val=j.val then t.2 else 0)+coeffOf n ts j) (fun j=>v j.val)
    rw [ih U]
    simp only [qform,Int.cast_add,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro j J N
      have H : ¬i.val=j.val := fun E=>N (Fin.ext E.symm)
      simp [H]
    · simp

theorem integer_dot_extends {n : ℕ} (ts us : List (Term ℕ))
    (T : ∀ t∈ts,t.1<n) (U : ∀ t∈us,t.1<n)
    (H : ∀ v : ℕ→ℤ,dot v ts=dot v us) (v : ℕ→ℚ) :
    lin v ts=lin v us := by
  have E : coeffOf n ts=coeffOf n us := by
    funext i
    let x : ℕ→ℤ := fun j=>if j=i.val then 1 else 0
    have X : (fun j : Fin n=>x j.val)=Pi.single i 1 := by
      funext j
      by_cases D : j=i
      · subst j; simp [x]
      · have F : j.val≠i.val := fun J=>D (Fin.ext J)
        simp [x,D,F]
    have K := H x
    rw [sparse_dot ts T,sparse_dot us U,X,form_basis,form_basis] at K
    exact K
  rw [sparse_lin ts T,sparse_lin us U,E]

def primalUnit {n : ℕ} (i : Fin n) : Fin n→ℤ := Pi.single i 1

def inverseChart {n : ℕ} (a : Fin (n+1)→ℤ) (i : ℕ) : List (Term ℕ) :=
  if I : i<n+1 then
    let b := primalUnit (⟨i,I⟩ : Fin (n+1))
    (n,headCoeff a b)::denseTerms (pullCoeffs a b)
  else []

theorem inverse_scope {n : ℕ} (a : Fin (n+1)→ℤ) (i : ℕ) :
    ∀ t∈inverseChart a i,t.1<n+1 := by
  unfold inverseChart
  split
  · intro t T
    rcases List.mem_cons.mp T with rfl|G
    · exact Nat.lt_succ_self _
    · exact (dense_scope _ t G).trans (Nat.lt_succ_self _)
  · simp

theorem inverse_dot {n : ℕ} (a : Fin (n+1)→ℤ) (v : ℕ→ℤ) (i : Fin (n+1)) :
    dot v (inverseChart a i.val)=((normalForm a).symm (v n,fun j=>v j.val)) i := by
  unfold inverseChart
  rw [dif_pos i.isLt]
  change headCoeff a (primalUnit i)*v n+dot v (denseTerms (pullCoeffs a (primalUnit i)))=_
  rw [dense_dot,← compose_form]
  have E (x y : Fin (n+1)→ℤ) : form x y=form y x := by simp only [form,mul_comm]
  rw [E,show primalUnit i=Pi.single i 1 from rfl,form_basis]

def inverseLift {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (y : ℕ→ℚ) : ℕ→ℚ :=
  fun i=>lin (Function.update y n (k:ℚ)) (inverseChart a i)

theorem inverse_row_q {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (r : Row)
    (S : ∀ t∈r.terms,t.1<n+1) (y : ℕ→ℚ) :
    lin (inverseLift a k y) r.terms=
      (headCoeff a (coeffOf (n+1) r.terms):ℚ)*(k:ℚ)+lin y (childRow a k r).terms := by
  let aux : ℕ→ℚ := Function.update y n (k:ℚ)
  let b := coeffOf (n+1) r.terms
  let us := (n,headCoeff a b)::denseTerms (pullCoeffs a b)
  have US : ∀ t∈us,t.1<n+1 := by
    intro t T
    rcases List.mem_cons.mp T with rfl|G
    · exact Nat.lt_succ_self _
    · exact (dense_scope _ t G).trans (Nat.lt_succ_self _)
  have E : lin aux (liftTerms (inverseChart a) r.terms)=lin aux us := by
    apply integer_dot_extends _ _ (liftTerms_scope _ _ S (fun i _=>inverse_scope a i)) US
    intro z
    rw [liftTerms_dot,sparse_dot r.terms S]
    have G : (fun j : Fin (n+1)=>dot z (inverseChart a j.val))=
        (normalForm a).symm (z n,fun j=>z j.val) := funext (inverse_dot a z)
    rw [G,compose_form]
    change _=headCoeff a b*z n+dot z (denseTerms (pullCoeffs a b))
    rw [dense_dot]
  rw [lin_liftTerms] at E
  change lin (inverseLift a k y) r.terms=(headCoeff a b:ℚ)*(k:ℚ)+
    lin y (denseTerms (pullCoeffs a b))
  change lin (inverseLift a k y) r.terms=_ at E
  rw [E]
  change (headCoeff a b:ℚ)*aux n+lin aux (denseTerms (pullCoeffs a b))=_
  dsimp [aux]
  rw [Function.update_self,lin_update_fresh _ _ _ _ (dense_scope _)]

theorem inverse_chart_q {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (y : ℕ→ℚ) (j : Fin n) :
    lin (inverseLift a k y) (chart a j.val)=y j.val := by
  let v : ℕ→ℚ := Function.update y n (k:ℚ)
  have E : lin v (liftTerms (inverseChart a) (chart a j.val))=lin v [(j.val,1)] := by
    apply integer_dot_extends _ _ (liftTerms_scope _ _ (chart_scope a j.val j.isLt)
      (fun i _=>inverse_scope a i))
    · intro t T
      cases List.mem_singleton.mp T
      exact j.isLt.trans (Nat.lt_succ_self _)
    · intro z
      rw [liftTerms_dot,chart_dot]
      have G : (fun i : Fin (n+1)=>dot z (inverseChart a i.val))=
          (normalForm a).symm (z n,fun i=>z i.val) := funext (inverse_dot a z)
      rw [G,AddEquiv.apply_symm_apply]
      simp [dot]
  rw [lin_liftTerms] at E
  change lin (inverseLift a k y) (chart a j.val)=_ at E
  rw [E]
  simp [lin,v,Function.update_of_ne j.isLt.ne]

theorem child_rational_recovers {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ)
    (base : List Row) (W : wellScoped (n+1) base) (y : ℕ→ℚ)
    (Y : System y (childSystem a k base).rows) :
    System (inverseLift a k y) base := by
  intro r R
  have T := Y (childRow a k r) (List.mem_map.mpr ⟨r,R,rfl⟩)
  unfold Holds at T ⊢
  rw [inverse_row_q a k r (W r R) y]
  have F : ((childRow a k r).rhs:ℚ)=(r.rhs:ℚ)-
      (headCoeff a (coeffOf (n+1) r.terms):ℚ)*(k:ℚ) := by
    change ((r.rhs-headCoeff a (coeffOf (n+1) r.terms)*k:ℤ):ℚ)=_
    push_cast
    rfl
  rw [F] at T
  linarith

#print axioms integer_dot_extends
#print axioms inverse_chart_q
#print axioms child_rational_recovers
end BurningVerified.Symbolic.Refute.Transport
