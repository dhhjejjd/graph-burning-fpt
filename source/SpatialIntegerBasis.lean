import SpatialVertexWidth
set_option maxHeartbeats 2600000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

abbrev Z3 := ℤ × ℤ × ℤ

def vector3 (a : Z3) : Fin 3→ℤ := ![a.1,a.2.1,a.2.2]
def triple3 (a : Fin 3→ℤ) : Z3 := (a 0,a 1,a 2)
def rat3 (a : Z3) : Q3 := (a.1,a.2.1,a.2.2)

theorem cast_vector3 (a : Z3) : castQ (vector3 a)=rat3 a := by cases a; rfl
theorem triple3_inverse (a : Fin 3→ℤ) : vector3 (triple3 a)=a := by
  funext i
  fin_cases i <;> rfl

theorem rat3_zero_reflect (a : Z3) (A : rat3 a=(0,0,0)) : a=(0,0,0) := by
  have A1 : (a.1:ℚ)=0 := congrArg (fun q : Q3=>q.1) A
  have A2 : (a.2.1:ℚ)=0 := congrArg (fun q : Q3=>q.2.1) A
  have A3 : (a.2.2:ℚ)=0 := congrArg (fun q : Q3=>q.2.2) A
  exact Prod.ext (by exact_mod_cast A1) (Prod.ext (by exact_mod_cast A2) (by exact_mod_cast A3))

def zdet3 (a b c : Z3) : ℤ :=
  c.1*(a.2.1*b.2.2-a.2.2*b.2.1)+c.2.1*(a.2.2*b.1-a.1*b.2.2)+c.2.2*(a.1*b.2.1-a.2.1*b.1)

def zsum3 (a b c x : Z3) : Z3 :=
  (x.1*a.1+x.2.1*b.1+x.2.2*c.1,
   x.1*a.2.1+x.2.1*b.2.1+x.2.2*c.2.1,
   x.1*a.2.2+x.2.1*b.2.2+x.2.2*c.2.2)

def qsum3 (a b c x : Q3) : Q3 :=
  (x.1*a.1+x.2.1*b.1+x.2.2*c.1,
   x.1*a.2.1+x.2.1*b.2.1+x.2.2*c.2.1,
   x.1*a.2.2+x.2.1*b.2.2+x.2.2*c.2.2)

theorem rat_zsum3 (a b c x : Z3) :
    rat3 (zsum3 a b c x)=qsum3 (rat3 a) (rat3 b) (rat3 c) (rat3 x) := by
  apply extQ <;> simp [rat3,zsum3,qsum3]

theorem trilinear_transpose (T : Tet) (a b c x : Q3) :
    transposeT T (qsum3 a b c x)=qsum3 (transposeT T a) (transposeT T b) (transposeT T c) x := by
  apply extQ <;> unfold transposeT qsum3 dotQ <;> ring

structure Basis3 where
  u : Z3
  v : Z3
  w : Z3

def Basis3.linear (U : Basis3) (z : Z3) : Z3 := zsum3 U.u U.v U.w z
def Basis3.det (U : Basis3) : ℤ := zdet3 U.u U.v U.w
def Basis3.Unimodular (U : Basis3) : Prop := U.det=1 ∨ U.det= -1

def Basis3.coord (U : Basis3) (x : Z3) : Z3 :=
  (U.det*zdet3 x U.v U.w,U.det*zdet3 U.u x U.w,U.det*zdet3 U.u U.v x)

theorem basis3_surjective (U : Basis3) (H : U.Unimodular) (x : Z3) :
    U.linear (U.coord x)=x := by
  have V : U.det*U.det=1 := by
    rcases H with H|H <;> rw [H] <;> decide
  apply Prod.ext
  · calc
      _ = U.det*U.det*x.1 := by unfold Basis3.linear Basis3.coord Basis3.det zdet3 zsum3; ring
      _ = x.1 := by rw [V,one_mul]
  · apply Prod.ext
    · calc
        _ = U.det*U.det*x.2.1 := by unfold Basis3.linear Basis3.coord Basis3.det zdet3 zsum3; ring
        _ = x.2.1 := by rw [V,one_mul]
    · calc
        _ = U.det*U.det*x.2.2 := by unfold Basis3.linear Basis3.coord Basis3.det zdet3 zsum3; ring
        _ = x.2.2 := by rw [V,one_mul]

theorem basis3_injective (U : Basis3) (H : U.Unimodular) (x : Z3) :
    U.coord (U.linear x)=x := by
  have V : U.det*U.det=1 := by
    rcases H with H|H <;> rw [H] <;> decide
  apply Prod.ext
  · calc
      _ = U.det*U.det*x.1 := by unfold Basis3.linear Basis3.coord Basis3.det zdet3 zsum3; ring
      _ = x.1 := by rw [V,one_mul]
  · apply Prod.ext
    · calc
        _ = U.det*U.det*x.2.1 := by unfold Basis3.linear Basis3.coord Basis3.det zdet3 zsum3; ring
        _ = x.2.1 := by rw [V,one_mul]
    · calc
        _ = U.det*U.det*x.2.2 := by unfold Basis3.linear Basis3.coord Basis3.det zdet3 zsum3; ring
        _ = x.2.2 := by rw [V,one_mul]

theorem basis3_nonzero_iff (U : Basis3) (W : U.Unimodular) (x : Z3) :
    U.linear x≠(0,0,0) ↔ x≠(0,0,0) := by
  constructor
  · intro H E
    exact H (by simp [E,Basis3.linear,zsum3])
  · intro H E
    have I := basis3_injective U W x
    rw [E] at I
    apply H
    have P : U.coord (0,0,0)= (0,0,0) := by simp [Basis3.coord,zdet3]
    exact I.symm.trans P

#print axioms basis3_injective
#print axioms basis3_surjective
end BurningVerified.Symbolic.Refute.Spatial
