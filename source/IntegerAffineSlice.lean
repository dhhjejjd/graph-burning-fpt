import FourierComplete
import Mathlib.Data.Int.GCD
open scoped BigOperators
set_option maxHeartbeats 1600000

namespace BurningVerified.Symbolic.Refute.Lattice

def pairUnit (a b s t : ℤ) (H : a*s+b*t=1) : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun x := (a*x.1+b*x.2,-t*x.1+s*x.2)
  invFun y := (s*y.1-b*y.2,t*y.1+a*y.2)
  left_inv x := by
    apply Prod.ext
    · change s*(a*x.1+b*x.2)-b*(-t*x.1+s*x.2)=x.1
      calc _ = (a*s+b*t)*x.1 := by ring
           _ = _ := by rw [H,one_mul]
    · change t*(a*x.1+b*x.2)+a*(-t*x.1+s*x.2)=x.2
      calc _ = (a*s+b*t)*x.2 := by ring
           _ = _ := by rw [H,one_mul]
  right_inv y := by
    apply Prod.ext
    · change a*(s*y.1-b*y.2)+b*(t*y.1+a*y.2)=y.1
      calc _ = (a*s+b*t)*y.1 := by ring
           _ = _ := by rw [H,one_mul]
    · change -t*(s*y.1-b*y.2)+s*(t*y.1+a*y.2)=y.2
      calc _ = (a*s+b*t)*y.2 := by ring
           _ = _ := by rw [H,one_mul]
  map_add' x y := by
    apply Prod.ext <;> simp <;> ring

theorem bezoutDiv (a b : ℤ) (H : a.gcd b≠0) :
    (a/(a.gcd b:ℤ))*a.gcdA b + (b/(a.gcd b:ℤ))*a.gcdB b = 1 := by
  let g : ℤ := a.gcd b
  have Z : g≠0 := by
    change (a.gcd b:ℤ)≠0
    exact_mod_cast H
  have A := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  have B := Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
  change a/g*g=a at A
  change b/g*g=b at B
  change (a/g)*a.gcdA b + (b/g)*a.gcdB b=1
  apply mul_right_cancel₀ Z
  calc
    _ = (a/g*g)*a.gcdA b + (b/g*g)*a.gcdB b := by ring
    _ = g := by rw [A,B]; exact (Int.gcd_eq_gcd_ab a b).symm
    _ = _ := by ring

/-- Integer Euclidean reduction of two coordinates, including both-zero. -/
def pairNormal (a b : ℤ) : (ℤ×ℤ) ≃+ (ℤ×ℤ) :=
  if H : a.gcd b=0 then AddEquiv.refl _
  else pairUnit (a/(a.gcd b:ℤ)) (b/(a.gcd b:ℤ)) (a.gcdA b) (a.gcdB b) (bezoutDiv a b H)

theorem pairNormal_spec (a b : ℤ) (x : ℤ×ℤ) :
    a*x.1+b*x.2=(a.gcd b:ℤ)*(pairNormal a b x).1 := by
  unfold pairNormal
  split
  · rename_i E
    obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp E
    simp
  · change a*x.1+b*x.2=(a.gcd b:ℤ)*((a/(a.gcd b:ℤ))*x.1+(b/(a.gcd b:ℤ))*x.2)
    rw [mul_add,← mul_assoc,← mul_assoc,
      mul_comm (a.gcd b:ℤ) (a/(a.gcd b:ℤ)),mul_comm (a.gcd b:ℤ) (b/(a.gcd b:ℤ)),
      Int.ediv_mul_cancel (Int.gcd_dvd_left a b),Int.ediv_mul_cancel (Int.gcd_dvd_right a b)]

def splitAdd (n : ℕ) : (Fin (n+1)→ℤ) ≃+ (ℤ × (Fin n→ℤ)) where
  toFun x := (x 0,Fin.tail x)
  invFun y := Fin.cons y.1 y.2
  left_inv := Fin.cons_self_tail
  right_inv y := by
    apply Prod.ext
    · change Fin.cons (α:=fun _ : Fin (n+1) => ℤ) y.1 y.2 0 = y.1
      simp
    · funext i
      change Fin.cons (α:=fun _ : Fin (n+1) => ℤ) y.1 y.2 i.succ = y.2 i
      simp
  map_add' x y := rfl

def orient (a : ℤ) : ℤ ≃+ ℤ :=
  if 0≤a then AddEquiv.refl _ else
  { toFun := fun x => -x, invFun := fun x => -x,
    left_inv := neg_neg, right_inv := neg_neg, map_add' := neg_add }

theorem orient_spec (a x : ℤ) : a*x=(a.natAbs:ℤ)*(orient a x) := by
  unfold orient
  split
  · rename_i H
    rw [Int.natAbs_of_nonneg H]
    rfl
  · rename_i H
    rw [Int.natCast_natAbs,abs_of_neg (by omega)]
    change a*x=(-a)*(-x)
    ring

def divisor : {n : ℕ} → (Fin n→ℤ) → ℕ
  | 0,_ => 0
  | _+1,a => (a 0).gcd (divisor (Fin.tail a):ℤ)

def form {n : ℕ} (a x : Fin n→ℤ) : ℤ := ∑ i,a i*x i

/-- All coordinates remain integral in both directions; the first coordinate
    alone carries the given linear form, up to its positive content. -/
def normalForm : {n : ℕ} → (Fin (n+1)→ℤ) → (Fin (n+1)→ℤ) ≃+ (ℤ×(Fin n→ℤ))
  | 0,a => (splitAdd 0).trans ((orient (a 0)).prodCongr (AddEquiv.refl _))
  | n+1,a =>
    (splitAdd (n+1)).trans
      (((AddEquiv.refl ℤ).prodCongr (normalForm (Fin.tail a))).trans
      ((AddEquiv.prodAssoc).symm.trans
      (((pairNormal (a 0) (divisor (Fin.tail a):ℤ)).prodCongr (AddEquiv.refl _)).trans
      ((AddEquiv.prodAssoc).trans ((AddEquiv.refl ℤ).prodCongr (splitAdd n).symm)))))

theorem normalForm_spec {n : ℕ} (a x : Fin (n+1)→ℤ) :
    form a x=(divisor a:ℤ)*(normalForm a x).1 := by
  induction n with
  | zero =>
    rw [form,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change a 0*x 0=((a 0).gcd 0:ℤ)*(orient (a 0) (x 0))
    rw [Int.gcd_zero_right]
    exact orient_spec _ _
  | succ n ih =>
    rw [form,Fin.sum_univ_succ]
    change a 0*x 0+form (Fin.tail a) (Fin.tail x) =
      ((a 0).gcd (divisor (Fin.tail a):ℤ):ℤ)*
        (pairNormal (a 0) (divisor (Fin.tail a):ℤ)
          (x 0,(normalForm (Fin.tail a) (Fin.tail x)).1)).1
    rw [ih]
    exact pairNormal_spec (a 0) (divisor (Fin.tail a):ℤ)
      (x 0,(normalForm (Fin.tail a) (Fin.tail x)).1)

/-- A primitive equality has integral coordinates on its entire affine slice. -/
def sliceEquiv {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ)
    (Q : divisor a=1) : {x : Fin (n+1)→ℤ // form a x=k} ≃ (Fin n→ℤ) where
  toFun x := (normalForm a x.val).2
  invFun y := ⟨(normalForm a).symm (k,y),by
    rw [normalForm_spec,AddEquiv.apply_symm_apply,Q,Nat.cast_one,one_mul]⟩
  left_inv x := by
    apply Subtype.ext
    have X := x.property
    rw [normalForm_spec,Q,Nat.cast_one,one_mul] at X
    change (normalForm a).symm (k,(normalForm a x.val).2)=x.val
    have Y : (k,(normalForm a x.val).2)=normalForm a x.val := Prod.ext X.symm rfl
    rw [Y,AddEquiv.symm_apply_apply]
  right_inv y := by
    change (normalForm a ((normalForm a).symm (k,y))).2=y
    rw [AddEquiv.apply_symm_apply]

theorem addHom_basis {n : ℕ} (F : (Fin n→ℤ) →+ ℤ) (x : Fin n→ℤ) :
    form (fun i => F (Pi.single i 1)) x=F x := by
  classical
  have basis : (∑ i : Fin n,x i • (Pi.single i (1:ℤ)))=x := by
    funext j
    have Eval (J : Finset (Fin n)) (g : Fin n→Fin n→ℤ) :
        (∑ i∈J,g i) j=∑ i∈J,g i j := by
      classical
      induction J using Finset.induction_on with
      | empty => rfl
      | insert a L A ih => simp [Finset.sum_insert A,ih,Pi.add_apply]
    rw [Eval]
    simp [Pi.single_apply,mul_ite]
  have V := congrArg F basis
  rw [map_sum] at V
  simpa [form,AddMonoidHom.map_zsmul,Int.zsmul_eq_mul,mul_comm] using V

def formHom {n : ℕ} (b : Fin n→ℤ) : (Fin n→ℤ) →+ ℤ where
  toFun := form b
  map_zero' := by simp [form]
  map_add' := by
    intro x y
    simp [form,mul_add,Finset.sum_add_distrib]

def liftCoeffs {n : ℕ} (a : Fin (n+1)→ℤ) (b : Fin n→ℤ) (j : Fin (n+1)) : ℤ :=
  form b (normalForm a (Pi.single j 1)).2

theorem liftCoeffs_exact {n : ℕ} (a : Fin (n+1)→ℤ) (b : Fin n→ℤ) (x : Fin (n+1)→ℤ) :
    form (liftCoeffs a b) x = form b (normalForm a x).2 := by
  let F : (Fin (n+1)→ℤ) →+ ℤ :=
    { toFun := fun x => form b (normalForm a x).2,
      map_zero' := by simp [form],
      map_add' := by
        intro x y
        rw [map_add]
        simp [form,mul_add,Finset.sum_add_distrib] }
  exact addHom_basis F x

theorem lift_slice_form {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (Q : divisor a=1)
    (b : Fin n→ℤ) (x : {x : Fin (n+1)→ℤ // form a x=k}) :
    form (liftCoeffs a b) x.val = form b (sliceEquiv a k Q x) :=
  liftCoeffs_exact a b x.val

def headCoeff {n : ℕ} (a b : Fin (n+1)→ℤ) : ℤ :=
  form b ((normalForm a).symm (1,0))

def pullCoeffs {n : ℕ} (a b : Fin (n+1)→ℤ) (j : Fin n) : ℤ :=
  form b ((normalForm a).symm (0,Pi.single j 1))

/-- Explicit integer offset and pulled-back row along the coordinate slice. -/
theorem compose_form {n : ℕ} (a b : Fin (n+1)→ℤ) (u : ℤ) (v : Fin n→ℤ) :
    form b ((normalForm a).symm (u,v)) = headCoeff a b*u+form (pullCoeffs a b) v := by
  let F : ℤ × (Fin n→ℤ) →+ ℤ :=
    (formHom b).comp (normalForm a).symm.toAddMonoidHom
  let G : (Fin n→ℤ) →+ ℤ :=
    { toFun := fun y => F (0,y),
      map_zero' := F.map_zero,
      map_add' := by
        intro x y
        have H := F.map_add (0,x) (0,y)
        simpa only [Prod.mk_add_mk,zero_add] using H }
  have E : form (pullCoeffs a b) v=F (0,v) := addHom_basis G v
  have D : (u,v) = u • ((1,0) : ℤ × (Fin n→ℤ)) + (0,v) := by
    apply Prod.ext <;> simp
  have U := congrArg F D
  rw [map_add,AddMonoidHom.map_zsmul] at U
  change form b ((normalForm a).symm (u,v)) =
    u • headCoeff a b + F (0,v) at U
  rw [← E,Int.zsmul_eq_mul,mul_comm u] at U
  exact U

theorem divisor_dvd_form {n : ℕ} (a x : Fin (n+1)→ℤ) :
    (divisor a:ℤ) ∣ form a x :=
  ⟨(normalForm a x).1,normalForm_spec a x⟩

theorem slice_value {n : ℕ} (a b : Fin (n+1)→ℤ) (k : ℤ) (Q : divisor a=1)
    (y : Fin n→ℤ) :
    form b ((sliceEquiv a k Q).symm y).val = headCoeff a b*k+form (pullCoeffs a b) y :=
  compose_form a b k y

theorem impossible_slice {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ)
    (H : ¬(divisor a:ℤ)∣k) : ¬∃ x,form a x=k := by
  rintro ⟨x,E⟩
  exact H (E ▸ divisor_dvd_form a x)

/-- If a lifted linear combination has no remaining variable on the slice,
    its residual normal component is canceled by one signed equality. -/
theorem cancel_slice_row {n : ℕ} (a b : Fin (n+1)→ℤ) (k rhs : ℤ)
    (Q : divisor a=1) (C : pullCoeffs a b=0) (N : rhs<headCoeff a b*k) :
    ∀ x : Fin (n+1)→ℤ, form a x=k → ¬form b x≤rhs := by
  intro x A B
  let y := (normalForm a x).2
  have E := normalForm_spec a x
  rw [A,Q,Nat.cast_one,one_mul] at E
  have P : (k,y)=normalForm a x := Prod.ext E rfl
  have V := compose_form a b k y
  rw [P,AddEquiv.symm_apply_apply,C] at V
  have Z : form (0 : Fin n→ℤ) y=0 := by simp [form]
  rw [Z,add_zero] at V
  exact (not_le_of_gt N) (V ▸ B)

#print axioms normalForm_spec
#print axioms sliceEquiv
#print axioms lift_slice_form
#print axioms cancel_slice_row
end BurningVerified.Symbolic.Refute.Lattice
