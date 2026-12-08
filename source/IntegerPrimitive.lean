import IntegerAffineSlice

open scoped BigOperators
namespace BurningVerified.Symbolic.Refute.Lattice

theorem form_range_iff {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) :
    (∃ x,form a x=k) ↔ (divisor a:ℤ)∣k := by
  constructor
  · rintro ⟨x,rfl⟩
    exact divisor_dvd_form a x
  · rintro ⟨t,rfl⟩
    refine ⟨(normalForm a).symm (t,0),?_⟩
    rw [normalForm_spec,AddEquiv.apply_symm_apply]

theorem form_basis {n : ℕ} (a : Fin n→ℤ) (i : Fin n) :
    form a (Pi.single i 1)=a i := by
  classical
  simp [form,Pi.single_apply,mul_ite]

theorem divisor_dvd_coeff {n : ℕ} (a : Fin (n+1)→ℤ) (i : Fin (n+1)) :
    (divisor a:ℤ)∣a i := by
  simpa [form_basis] using divisor_dvd_form a (Pi.single i 1)

theorem divisor_pos_of_nonzero {n : ℕ} (a : Fin (n+1)→ℤ) (H : ∃ i,a i≠0) :
    0<divisor a := by
  obtain ⟨i,I⟩ := H
  by_contra! K
  have Z : divisor a=0 := by omega
  have D := divisor_dvd_coeff a i
  rw [Z,Nat.cast_zero,zero_dvd_iff] at D
  exact I D

def primitiveNormal {n : ℕ} (a : Fin (n+1)→ℤ) (i : Fin (n+1)) : ℤ :=
  a i/(divisor a:ℤ)

theorem divide_form {n : ℕ} (a x : Fin (n+1)→ℤ) :
    form a x=(divisor a:ℤ)*form (primitiveNormal a) x := by
  simp only [form,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i I
  unfold primitiveNormal
  rw [← mul_assoc,mul_comm (divisor a:ℤ),Int.ediv_mul_cancel (divisor_dvd_coeff a i)]

theorem primitiveNormal_primitive {n : ℕ} (a : Fin (n+1)→ℤ) (H : ∃ i,a i≠0) :
    divisor (primitiveNormal a)=1 := by
  have Z : (divisor a:ℤ)≠0 := by exact_mod_cast (divisor_pos_of_nonzero a H).ne'
  let x := (normalForm a).symm (1,0)
  have Q : form a x=(divisor a:ℤ)*1 := by
    rw [normalForm_spec]
    dsimp [x]
    rw [AddEquiv.apply_symm_apply]
  rw [divide_form] at Q
  have E : form (primitiveNormal a) x=1 := mul_left_cancel₀ Z Q
  have W := divisor_dvd_form (primitiveNormal a) x
  rw [E] at W
  have N : divisor (primitiveNormal a) ∣ 1 := by exact_mod_cast W
  exact Nat.dvd_one.mp N

#print axioms form_range_iff
#print axioms primitiveNormal_primitive
end BurningVerified.Symbolic.Refute.Lattice
