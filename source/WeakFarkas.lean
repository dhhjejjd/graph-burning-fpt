import ActiveMove
import SmallFarkas
open scoped BigOperators
set_option maxHeartbeats 5700000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def homogeneousNormal (d : ℕ) (r : Row) : Fin (d+1)→ℤ :=
  Fin.cons r.rhs (coeffOf d r.terms)

def dualTest (d : ℕ) (rs : List Row) (target : Row) : List Row :=
  ⟨denseTerms (homogeneousNormal d target),-1⟩ ::
  ⟨denseTerms (Fin.cons (-1 : ℤ) (0 : Fin d→ℤ)),0⟩ ::
  rs.map (fun r=>⟨denseTerms (-homogeneousNormal d r),0⟩)

theorem denseTerm_scope {d : ℕ} (a : Fin d→ℤ) : ∀ t∈denseTerms a,t.1<d := by
  intro t T
  simp only [denseTerms,List.mem_ofFn] at T
  obtain ⟨j,rfl⟩ := T
  exact j.isLt

theorem dualTest_scoped (d : ℕ) (rs : List Row) (r : Row) :
    wellScoped (d+1) (dualTest d rs r) := by
  intro s S
  simp only [dualTest,List.mem_cons,List.mem_map] at S
  rcases S with rfl|rfl|⟨x,_,rfl⟩ <;> exact denseTerm_scope _

theorem dense_lin_eval {d : ℕ} (v : ℕ→ℚ) (a : Fin d→ℤ) :
    lin v (denseTerms a)=∑ i,(a i:ℚ)*v i.val := by
  rw [sparse_lin _ (denseTerm_scope a)]
  simp [qform,coeff_dense]

theorem homogeneous_eval {d : ℕ} (r : Row) (v : ℕ→ℚ) :
    lin v (denseTerms (homogeneousNormal d r))=
      (r.rhs:ℚ)*v 0+rationalRow r (fun j : Fin d=>v j.succ.val) := by
  rw [dense_lin_eval,Fin.sum_univ_succ]
  rfl

theorem neg_homogeneous_eval {d : ℕ} (r : Row) (v : ℕ→ℚ) :
    lin v (denseTerms (-homogeneousNormal d r))=
      -((r.rhs:ℚ)*v 0+rationalRow r (fun j : Fin d=>v j.succ.val)) := by
  rw [← homogeneous_eval]
  simp [dense_lin_eval,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

theorem dual_axial_eval {d : ℕ} (v : ℕ→ℚ) :
    lin v (denseTerms (Fin.cons (-1 : ℤ) (0 : Fin d→ℤ)))=-(v 0) := by
  rw [dense_lin_eval,Fin.sum_univ_succ]
  simp

theorem dualTest_infeasible {d : ℕ} (base : List Row) (target : Row)
    (W : wellScoped d base) (F : ∃ x : QVec d,System (extendRat x) base)
    (K : ∀ x : QVec d,System (extendRat x) base → rationalRow target x≤target.rhs) :
    ¬RationalFeasible (dualTest d base target) := by
  rintro ⟨v,V⟩
  let u : QVec d := fun j : Fin d=>v j.succ.val
  let t : ℚ := v 0
  have P := V _ (List.mem_cons_self)
  change lin v (denseTerms (homogeneousNormal d target))≤(-1:ℤ) at P
  rw [homogeneous_eval] at P
  change (target.rhs:ℚ)*t+rationalRow target u≤(-1:ℤ) at P
  push_cast at P
  have Q := V ⟨denseTerms (Fin.cons (-1 : ℤ) (0 : Fin d→ℤ)),0⟩
    (List.mem_cons_of_mem _ List.mem_cons_self)
  change lin v (denseTerms (Fin.cons (-1 : ℤ) (0 : Fin d→ℤ)))≤(0:ℤ) at Q
  rw [dual_axial_eval] at Q
  have T : 0≤t := by change -(v 0)≤(0:ℚ) at Q; exact neg_nonpos.mp Q
  have E (r : Row) (R : r∈base) : 0≤(r.rhs:ℚ)*t+rationalRow r u := by
    have A := V ⟨denseTerms (-homogeneousNormal d r),0⟩
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,R,rfl⟩)))
    change lin v (denseTerms (-homogeneousNormal d r))≤(0:ℤ) at A
    rw [neg_homogeneous_eval,Int.cast_zero] at A
    exact neg_nonpos.mp A
  rcases T.eq_or_lt with Z|L
  · have UP : rationalRow target u≤-1 := by simpa only [← Z,mul_zero,zero_add] using P
    obtain ⟨x,X⟩ := F
    let k : ℚ := |(target.rhs:ℚ)-rationalRow target x|+1
    have J : 0≤k := by positivity
    let y := x+k•(-u)
    have Y : System (extendRat y) base := by
      intro r R
      change lin (extendRat y) r.terms≤_
      rw [← rationalRow_eq_lin r (W r R)]
      have A := X r R
      change lin (extendRat x) r.terms≤_ at A
      rw [← rationalRow_eq_lin r (W r R)] at A
      have C : 0≤rationalRow r u := by simpa only [← Z,mul_zero,zero_add] using E r R
      have B := mul_nonneg J C
      simp only [y,map_add,map_smul,map_neg,smul_eq_mul,mul_neg]
      linarith only [A,B]
    have N := K y Y
    simp only [y,map_add,map_smul,map_neg,smul_eq_mul,mul_neg] at N
    have A := mul_le_mul_of_nonneg_left UP J
    have C := le_abs_self ((target.rhs:ℚ)-rationalRow target x)
    dsimp [k] at N A
    linarith only [N,A,C]
  · let y : QVec d := (-t⁻¹) • u
    have G (r : Row) : t*rationalRow r y= -(rationalRow r u) := by
      simp only [y,map_smul,smul_eq_mul]
      rw [← mul_assoc,mul_neg,mul_inv_cancel₀ L.ne',neg_one_mul]
    have Y : System (extendRat y) base := by
      intro r R
      change lin (extendRat y) r.terms ≤ _
      rw [← rationalRow_eq_lin r (W r R),← mul_le_mul_iff_of_pos_left L,G]
      linarith only [E r R]
    have U := mul_le_mul_of_nonneg_left (K y Y) T
    rw [G] at U
    linarith only [P,U]

#print axioms dualTest_infeasible
end BurningVerified.Symbolic.Refute.Transport
