import SliceCompiler
set_option maxHeartbeats 1600000

namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice

def projectModel {n : ℕ} (a : Fin (n+1)→ℤ) (xs : List ℤ) : List ℤ :=
  List.ofFn (normalForm a (fun i=>modelVal xs i.val)).2

def recoverModel {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (ys : List ℤ) : List ℤ :=
  List.ofFn ((normalForm a).symm (k,fun i : Fin n=>modelVal ys i.val))

theorem model_ofFn {n : ℕ} (z : Fin n→ℤ) (i : Fin n) :
    modelVal (List.ofFn z) i.val=z i := by simp [modelVal,i.isLt]

theorem form_at_slice {n : ℕ} (a b x : Fin (n+1)→ℤ) (k : ℤ)
    (H : (normalForm a x).1=k) :
    form b x=headCoeff a b*k+form (pullCoeffs a b) (normalForm a x).2 := by
  have E := compose_form a b (normalForm a x).1 (normalForm a x).2
  rwa [Prod.eta,AddEquiv.symm_apply_apply,H] at E

theorem model_equation {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ)
    (base : List Row) (M : EquationAt a k i j base)
    (xs : List ℤ) (X : ∀ r∈base,r.holds (modelVal xs)) :
    form a (fun t=>modelVal xs t.val)=k := by
  obtain ⟨p,q,P,Q,U,V⟩ := M
  have H := X p (List.mem_of_getElem? P)
  have K := X q (List.mem_of_getElem? Q)
  change dot (modelVal xs) p.terms≤p.rhs at H
  change dot (modelVal xs) q.terms≤q.rhs at K
  rw [U.1,U.2] at H
  rw [V.1,V.2] at K
  change dot (modelVal xs) (denseTerms a)≤k at H
  change dot (modelVal xs) (scale (-1) (denseTerms a))≤ -k at K
  rw [dot_scale] at K
  rw [← dense_dot]
  omega

theorem projectModel_checked {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ)
    (base : List Row) (A : divisor a=1) (S : wellScoped (n+1) base)
    (M : EquationAt a k i j base) (xs : List ℤ)
    (X : check ⟨n+1,base⟩ xs=true) :
    check (childSystem a k base) (projectModel a xs)=true := by
  obtain ⟨_,V⟩ := (check_iff _ _).mp X
  let x : Fin (n+1)→ℤ := fun t=>modelVal xs t.val
  have E := (model_equation a k i j base M xs V).symm.trans (normalForm_spec a x)
  rw [A,Nat.cast_one,one_mul] at E
  apply (check_iff _ _).mpr
  refine ⟨List.length_ofFn,?_⟩
  intro q Q
  obtain ⟨r,R,rfl⟩ := List.mem_map.mp Q
  have H := V r R
  change dot (modelVal xs) r.terms≤r.rhs at H
  let b := coeffOf (n+1) r.terms
  rw [sparse_dot r.terms (S r R)] at H
  change form b x≤r.rhs at H
  rw [form_at_slice a b x k E.symm] at H
  change dot (modelVal (projectModel a xs)) (denseTerms (pullCoeffs a b))≤r.rhs-headCoeff a b*k
  rw [dense_dot]
  have C : (fun t : Fin n=>modelVal (projectModel a xs) t.val)=(normalForm a x).2 :=
    funext (model_ofFn _)
  rw [C]
  omega

theorem recoverModel_checked {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row)
    (S : wellScoped (n+1) base) (ys : List ℤ)
    (Y : check (childSystem a k base) ys=true) :
    check ⟨n+1,base⟩ (recoverModel a k ys)=true := by
  obtain ⟨_,V⟩ := (check_iff _ _).mp Y
  let y : Fin n→ℤ := fun t=>modelVal ys t.val
  let x := (normalForm a).symm (k,y)
  apply (check_iff _ _).mpr
  refine ⟨List.length_ofFn,?_⟩
  intro r R
  let b := coeffOf (n+1) r.terms
  have H := V (childRow a k r) (List.mem_map.mpr ⟨r,R,rfl⟩)
  change dot (modelVal ys) (denseTerms (pullCoeffs a b))≤r.rhs-headCoeff a b*k at H
  rw [dense_dot] at H
  change form (pullCoeffs a b) y≤r.rhs-headCoeff a b*k at H
  change dot (modelVal (recoverModel a k ys)) r.terms≤r.rhs
  rw [sparse_dot r.terms (S r R)]
  change form b (fun t=>modelVal (recoverModel a k ys) t.val)≤r.rhs
  have C : (fun t : Fin (n+1)=>modelVal (recoverModel a k ys) t.val)=x :=
    funext (model_ofFn _)
  rw [C]
  change form b ((normalForm a).symm (k,y))≤r.rhs
  rw [compose_form]
  omega

theorem recoverModel_on_slice {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (A : divisor a=1)
    (ys : List ℤ) :
    form a (fun t=>modelVal (recoverModel a k ys) t.val)=k := by
  have C : (fun t : Fin (n+1)=>modelVal (recoverModel a k ys) t.val)=
      (normalForm a).symm (k,fun t : Fin n=>modelVal ys t.val) := funext (model_ofFn _)
  rw [C,normalForm_spec,A,Nat.cast_one,one_mul,AddEquiv.apply_symm_apply]

theorem guardedModel_iff {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ) (base : List Row)
    (H : guard a k i j base=true) :
    (∃ xs,check ⟨n+1,base⟩ xs=true) ↔ ∃ ys,check (childSystem a k base) ys=true := by
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq,scoped_exact] at H
  constructor
  · rintro ⟨xs,X⟩
    exact ⟨projectModel a xs,projectModel_checked a k i j base H.1.1 H.1.2
      (equationCheck_sound a k i j base H.1.2 H.2) xs X⟩
  · rintro ⟨ys,Y⟩
    exact ⟨recoverModel a k ys,recoverModel_checked a k base H.1.2 ys Y⟩

#print axioms projectModel_checked
#print axioms recoverModel_checked
#print axioms guardedModel_iff
end BurningVerified.Symbolic.Refute.Transport
