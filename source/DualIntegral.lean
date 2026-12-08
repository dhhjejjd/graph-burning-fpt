import SpatialDual
set_option maxHeartbeats 3800000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def denom (d : Q3) : ℕ := d.1.den*d.2.1.den*d.2.2.den

def clear (d : Q3) : Fin 3→ℤ := ![Planar.scaleQ (denom d) d.1,
  Planar.scaleQ (denom d) d.2.1,Planar.scaleQ (denom d) d.2.2]

theorem denom_pos (d : Q3) : 0<denom d := by
  unfold denom
  positivity

theorem clear_coords (d : Q3) :
    (clear d 0 : ℚ)= (denom d:ℚ)*d.1 ∧
    (clear d 1 : ℚ)= (denom d:ℚ)*d.2.1 ∧
    (clear d 2 : ℚ)= (denom d:ℚ)*d.2.2 := by
  change (Planar.scaleQ (denom d) d.1:ℚ)=_ ∧
    (Planar.scaleQ (denom d) d.2.1:ℚ)=_ ∧
    (Planar.scaleQ (denom d) d.2.2:ℚ)=_
  refine ⟨Planar.scaleQ_exact _ _ ⟨d.2.1.den*d.2.2.den,by unfold denom; ring⟩,
    Planar.scaleQ_exact _ _ ⟨d.1.den*d.2.2.den,by unfold denom; ring⟩,
    Planar.scaleQ_exact _ _ ⟨d.1.den*d.2.1.den,by unfold denom; ring⟩⟩

theorem clear_dot (d a : Q3) : dotQ (castQ (clear d)) a=(denom d:ℚ)*dotQ d a := by
  obtain ⟨A,B,C⟩ := clear_coords d
  unfold dotQ castQ
  rw [A,B,C]
  ring

theorem castQ_nz (a : Fin 3→ℤ) : castQ a ≠ (0,0,0) ↔ ∃ i,a i ≠ 0 := by
  constructor
  · intro H
    by_contra N
    push Not at N
    exact H (by simp [castQ,N])
  · rintro ⟨i,I⟩ H
    apply I
    have A : (a 0:ℚ)=0 := congrArg (fun x : Q3 => x.1) H
    have B : (a 1:ℚ)=0 := congrArg (fun x : Q3 => x.2.1) H
    have C : (a 2:ℚ)=0 := congrArg (fun x : Q3 => x.2.2) H
    fin_cases i
    · change a 0=0; exact_mod_cast A
    · change a 1=0; exact_mod_cast B
    · change a 2=0; exact_mod_cast C

theorem clear_nz (d : Q3) (N : d ≠ (0,0,0)) : ∃ i,clear d i ≠ 0 := by
  apply (castQ_nz _).mp
  intro H
  have D : (0:ℚ)<denom d := by exact_mod_cast denom_pos d
  obtain ⟨A,B,C⟩ := clear_coords d
  have a := congrArg (fun x : Q3 => x.1) H
  have b := congrArg (fun x : Q3 => x.2.1) H
  have c := congrArg (fun x : Q3 => x.2.2) H
  change (clear d 0:ℚ)=0 at a
  change (clear d 1:ℚ)=0 at b
  change (clear d 2:ℚ)=0 at c
  rw [A] at a
  rw [B] at b
  rw [C] at c
  exact N (extQ ((mul_eq_zero.mp a).resolve_left D.ne')
    ((mul_eq_zero.mp b).resolve_left D.ne') ((mul_eq_zero.mp c).resolve_left D.ne'))

def tuple (xs : List ℤ) : Fin 3→ℤ := fun i => modelVal xs i.val

def tupleList (a : Fin 3→ℤ) : List ℤ := [a 0,a 1,a 2]
theorem tuple_roundtrip (a : Fin 3→ℤ) : tuple (tupleList a)=a := by
  funext i
  fin_cases i <;> rfl

theorem cleared_dot_int (d : Q3) (a : Fin 3→ℤ) :
    (form (clear d) a : ℚ) = (denom d:ℚ)*dotQ d (castQ a) := by
  rw [← clear_dot]
  unfold form dotQ castQ
  simp [Fin.sum_univ_succ,add_assoc]

def dualRows (k : ℕ) (d : Q3) : List Row :=
  let rhs : ℤ := (k:ℤ)*(denom d:ℤ)-1
  [denseRow (clear d) rhs,denseRow (fun i => -clear d i) rhs]

def dualBase (ds : List Q3) (k : ℕ) : Numbered :=
  ⟨3,ds.flatMap (dualRows k)⟩

theorem dual_scoped (ds : List Q3) (k : ℕ) : wellScoped 3 (dualBase ds k).rows := by
  intro r R t T
  obtain ⟨d,_,M⟩ := List.mem_flatMap.mp R
  simp only [dualRows,List.mem_cons,List.not_mem_nil,or_false] at M
  rcases M with rfl|rfl
  · exact dense_scope (clear d) _ T
  · exact dense_scope (fun i => -clear d i) _ T

theorem neg_form (a x : Fin 3→ℤ) : form (fun i=> -a i) x = -form a x := by
  simp [form,neg_mul,Finset.sum_neg_distrib]

theorem signed_exact (k : ℕ) (d : Q3) (f : ℤ) (v : ℚ)
    (E : (f:ℚ)=(denom d:ℚ)*v) :
    f ≤ (k:ℤ)*(denom d:ℤ)-1 ↔ v < (k:ℚ) := by
  have D : (0:ℚ)<denom d := by exact_mod_cast denom_pos d
  have H : f < (k:ℤ)*(denom d:ℤ) ↔ v < (k:ℚ) := by
    have I : f < (k:ℤ)*(denom d:ℤ) ↔ (f:ℚ)<(k:ℚ)*(denom d:ℚ) := by exact_mod_cast (Iff.rfl : (f < (k:ℤ)*(denom d:ℤ)) ↔ _)
    rw [I,E,mul_comm (k:ℚ),mul_lt_mul_iff_right₀ D]
  rw [← H]
  omega

theorem holds_dualRows (k : ℕ) (d : Q3) (xs : List ℤ) :
    (∀ r∈dualRows k d,r.holds (modelVal xs)) ↔ |dotQ d (castQ (tuple xs))|<(k:ℚ) := by
  simp only [dualRows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    denseRow,SparseRow.holds,dense_dot]
  change form (clear d) (tuple xs)≤_ ∧ form (fun i=> -clear d i) (tuple xs)≤_ ↔ _
  rw [neg_form,signed_exact k d _ _ (cleared_dot_int d (tuple xs)),abs_lt]
  have E : ((-form (clear d) (tuple xs):ℤ):ℚ)=(denom d:ℚ)*(-dotQ d (castQ (tuple xs))) := by
    rw [Int.cast_neg,cleared_dot_int,mul_neg]
  rw [signed_exact k d _ _ E]
  constructor
  · rintro ⟨A,B⟩
    exact ⟨by linarith only [B],A⟩
  · rintro ⟨A,B⟩
    exact ⟨B,by linarith only [A]⟩

theorem dual_check_exact (ds : List Q3) (k : ℕ) (xs : List ℤ) :
    Symbolic.check (dualBase ds k) xs=true ↔
      xs.length=3 ∧ Narrow ds (k:ℚ) (castQ (tuple xs)) := by
  rw [Symbolic.check_iff]
  change xs.length=3 ∧ (∀ r∈ds.flatMap (dualRows k),r.holds (modelVal xs)) ↔ _
  refine and_congr_right (fun _=>?_ )
  constructor
  · intro H d D
    exact (holds_dualRows k d xs).mp (fun r R=>H r (List.mem_flatMap.mpr ⟨d,D,R⟩))
  · intro H r R
    obtain ⟨d,D,R'⟩ := List.mem_flatMap.mp R
    exact (holds_dualRows k d xs).mpr (H d D) r R'

#print axioms dual_check_exact
end BurningVerified.Symbolic.Refute.Spatial
