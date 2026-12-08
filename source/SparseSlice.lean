import TreeTransport
import IntegerPrimitive

open scoped BigOperators
set_option maxHeartbeats 1600000

namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice

def denseTerms {n : ℕ} (a : Fin n→ℤ) : List (Term ℕ) :=
  List.ofFn fun i : Fin n => (i.val,a i)

def denseRow {n : ℕ} (a : Fin n→ℤ) (b : ℤ) : Row := ⟨denseTerms a,b⟩

theorem dense_dot {n : ℕ} (a : Fin n→ℤ) (v : ℕ→ℤ) :
    dot v (denseTerms a)=form a (fun i=>v i.val) := by
  simp [dot,denseTerms,form,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem dense_scope {n : ℕ} (a : Fin n→ℤ) (t : Term ℕ) (T : t∈denseTerms a) :
    t.1<n := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp T
  exact i.isLt

def coeffOf (n : ℕ) (ts : List (Term ℕ)) (i : Fin n) : ℤ :=
  Fourier.coeff i.val ts

theorem form_add {n : ℕ} (a b x : Fin n→ℤ) :
    form (fun i=>a i+b i) x=form a x+form b x := by
  simp only [form,add_mul,Finset.sum_add_distrib]

theorem form_single {n : ℕ} (i : Fin n) (a : ℤ) (x : Fin n→ℤ) :
    form (fun j=>if i.val=j.val then a else 0) x=a*x i := by
  unfold form
  rw [Finset.sum_eq_single i]
  · simp
  · intro j J N
    have H : ¬i.val=j.val := fun E=> N (Fin.ext E.symm)
    simp [H]
  · simp

theorem sparse_dot {n : ℕ} (ts : List (Term ℕ)) (S : ∀ t∈ts,t.1<n) (v : ℕ→ℤ) :
    dot v ts=form (coeffOf n ts) (fun i=>v i.val) := by
  induction ts with
  | nil => simp [dot,form,coeffOf,Fourier.coeff]
  | cons t ts ih =>
    let i : Fin n := ⟨t.1,S t (by simp)⟩
    have U : ∀ t'∈ts,t'.1<n := fun t' V => S t' (List.mem_cons_of_mem t V)
    change t.2*v t.1+dot v ts=
      form (fun j=> (if i.val=j.val then t.2 else 0)+coeffOf n ts j) (fun j=>v j.val)
    rw [form_add,form_single,ih U]

/-- Coefficient list for the tail coordinate, from a primitive chart. -/
def chart {n : ℕ} (a : Fin (n+1)→ℤ) (j : ℕ) : List (Term ℕ) :=
  if J : j<n then denseTerms (liftCoeffs a (Pi.single ⟨j,J⟩ 1)) else []

theorem chart_scope {n : ℕ} (a : Fin (n+1)→ℤ) (j : ℕ) (J : j<n) :
    ∀ t∈chart a j,t.1<n+1 := by
  simp only [chart,dif_pos J]
  exact dense_scope _

theorem chart_dot {n : ℕ} (a : Fin (n+1)→ℤ) (v : ℕ→ℤ) (j : Fin n) :
    dot v (chart a j.val)=(normalForm a (fun i=>v i.val)).2 j := by
  rw [chart,dif_pos j.isLt,dense_dot,liftCoeffs_exact]
  have Symm (a b : Fin n→ℤ) : form a b=form b a := by simp only [form,mul_comm]
  rw [Symm,form_basis]

def childRow {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (r : Row) : Row :=
  let b := coeffOf (n+1) r.terms
  denseRow (pullCoeffs a b) (r.rhs-headCoeff a b*k)

theorem child_scope {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (r : Row) :
    ∀ t∈(childRow a k r).terms,t.1<n := dense_scope _

theorem child_eval {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (r : Row) (v : ℕ→ℤ) :
    dot v (liftTerms (chart a) (childRow a k r).terms)=
      form (pullCoeffs a (coeffOf (n+1) r.terms)) (normalForm a (fun i=>v i.val)).2 := by
  rw [liftTerms_dot]
  change dot (fun i => dot v (chart a i)) (denseTerms _)=_
  rw [dense_dot]
  exact congrArg (form _) (funext (chart_dot a v))

theorem primitive_decomposition {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (r : Row)
    (A : divisor a=1) (S : ∀ t∈r.terms,t.1<n+1) (v : ℕ→ℤ) :
    dot v r.terms=headCoeff a (coeffOf (n+1) r.terms)*dot v (denseTerms a)+
      dot v (liftTerms (chart a) (childRow a k r).terms) := by
  rw [sparse_dot r.terms S,dense_dot,child_eval]
  let x : Fin (n+1)→ℤ := fun i=>v i.val
  have E := compose_form a (coeffOf (n+1) r.terms) (normalForm a x).1 (normalForm a x).2
  have O := normalForm_spec a x
  rw [A,Nat.cast_one,one_mul] at O
  rw [Prod.eta,AddEquiv.symm_apply_apply,← O] at E
  exact E

#print axioms primitive_decomposition
end BurningVerified.Symbolic.Refute.Transport
