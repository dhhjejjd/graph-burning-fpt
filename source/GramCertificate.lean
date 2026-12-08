import CramerHeight
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open scoped BigOperators
set_option maxHeartbeats 5200000
namespace BurningVerified.Symbolic.Refute.Transport

def intGram {d s : ℕ} (A : Matrix (Fin d) (Fin s) ℤ) : Matrix (Fin s) (Fin s) ℤ :=
  fun i j=>∑ k,A k i*A k j

def intGramTarget {d s : ℕ} (A : Matrix (Fin d) (Fin s) ℤ) (b : Fin d→ℤ) : Fin s→ℤ :=
  fun i=>∑ k,A k i*b k

def colEval {d s : ℕ} (A : Matrix (Fin d) (Fin s) ℤ) (x : Fin s→ℚ) : Fin d→ℚ :=
  fun i=>∑ j,(A i j:ℚ)*x j

theorem gram_eval {d s : ℕ} (A : Matrix (Fin d) (Fin s) ℤ) (x : Fin s→ℚ) (i : Fin s) :
    colEval (intGram A) x i=∑ k,(A k i:ℚ)*colEval A x k := by
  unfold colEval intGram
  push_cast
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_energy {d s : ℕ} (A : Matrix (Fin d) (Fin s) ℤ) (x : Fin s→ℚ) :
    (∑ i,x i*colEval (intGram A) x i)=∑ k,(colEval A x k)^2 := by
  simp only [gram_eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ i,((A k i:ℚ)*x i)*colEval A x k := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.sum_mul]; change (colEval A x k)*(colEval A x k)=(colEval A x k)^2;ring

theorem colEval_sub {d s : ℕ} (A : Matrix (Fin d) (Fin s) ℤ) (x y : Fin s→ℚ) :
    colEval A (x-y)=colEval A x-colEval A y := by
  funext i
  simp [colEval,mul_sub,Finset.sum_sub_distrib]

theorem gram_det_ne_zero {d s : ℕ} (A : Matrix (Fin d) (Fin s) ℤ)
    (I : LinearIndependent ℚ (fun j : Fin s => fun k : Fin d=>(A k j:ℚ))) :
    (intGram A).det≠0 := by
  have Inj : Function.Injective (qMatrix (intGram A)).mulVec := by
    intro x y H
    have E : colEval (intGram A) x=colEval (intGram A) y := H
    have Z : colEval (intGram A) (x-y)=0 := by rw [colEval_sub,E,sub_self]
    have Q := gram_energy A (x-y)
    rw [Z] at Q
    have S : (∑ k,(colEval A (x-y) k)^2)=0 := by simpa using Q.symm
    have L (k : Fin d) : colEval A (x-y) k=0 := by
      have X := Finset.single_le_sum (fun j (_ : j∈(Finset.univ:Finset (Fin d)))=>
        sq_nonneg (colEval A (x-y) j)) (Finset.mem_univ k)
      rw [S] at X
      exact sq_eq_zero_iff.mp (le_antisymm X (sq_nonneg _))
    have K : (∑ i,(x-y) i • (fun k : Fin d=>(A k i:ℚ)))=0 := by
      funext k
      simpa [colEval,Finset.sum_apply,mul_comm] using L k
    have V := Fintype.linearIndependent_iff.mp I _ K
    funext i
    exact sub_eq_zero.mp (V i)
  have U := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp Inj)
  rw [qMatrix_det] at U
  intro H
  simp [H] at U

theorem gram_input_height {d s h : ℕ} (A : Matrix (Fin d) (Fin s) ℤ) (b : Fin d→ℤ)
    (R : ∀ k j,fitsHeight h (A k j)) (S : ∀ k,fitsHeight h (b k)) :
    (∀ i j,fitsHeight (d+h+h) (intGram A i j)) ∧
      ∀ i,fitsHeight (d+h+h) (intGramTarget A b i) := by
  exact ⟨fun i j=>form_height _ _ h h (fun k=>R k i) (fun k=>R k j),
    fun i=>form_height _ _ h h (fun k=>R k i) S⟩

def gramDen {d s : ℕ} (A : Matrix (Fin d) (Fin s) ℤ) : ℕ :=
  (intGram A).det.natAbs

def gramWeights {d s : ℕ} (A : Matrix (Fin d) (Fin s) ℤ) (b : Fin d→ℤ) (j : Fin s) : ℕ :=
  ((intGram A).updateCol j (intGramTarget A b)).det.natAbs

theorem gramWeights_spec {d s h : ℕ} (A : Matrix (Fin d) (Fin s) ℤ) (b : Fin d→ℤ)
    (x : Fin s→ℚ) (I : LinearIndependent ℚ (fun j : Fin s=>fun k : Fin d=>(A k j:ℚ)))
    (S : colEval A x=(fun i=>(b i:ℚ))) (P : ∀ j,0≤x j)
    (H : ∀ i j,fitsHeight h (A i j)) (K : ∀ i,fitsHeight h (b i)) :
    0<gramDen A ∧ (∀ j,gramWeights A b j≤2^(determinantHeight s (d+h+h))) ∧
      ∀ j,(gramWeights A b j:ℚ)=(gramDen A:ℚ)*x j := by
  let G := intGram A
  let B := intGramTarget A b
  have D : G.det≠0 := gram_det_ne_zero A I
  have E (i : Fin s) : colEval G x i=(B i:ℚ) := by
    unfold G B intGramTarget
    rw [gram_eval,S]
    push_cast
    rfl
  let w := fun j=>(G.updateCol j B).det.natAbs
  refine ⟨Int.natAbs_pos.mpr D,?_,?_⟩
  · intro j
    apply intDet_height
    intro i k
    have R := gram_input_height A b H K
    by_cases L : k=j
    · subst k
      simpa only [Matrix.updateCol_self] using R.2 i
    · simpa only [Matrix.updateCol_ne L] using R.1 i k
  · intro j
    have R := cramer_ratio G B x D E j
    have Q := (eq_div_iff (by exact_mod_cast D)).mp R
    have T := congrArg (fun z : ℚ=>|z|) Q
    rw [abs_mul,abs_of_nonneg (P j),← Int.cast_abs,← Int.cast_abs,
      Int.abs_eq_natAbs,Int.abs_eq_natAbs,Int.cast_natCast,Int.cast_natCast,mul_comm] at T
    exact T.symm

theorem gram_small_integer_solution {d s h : ℕ} (A : Matrix (Fin d) (Fin s) ℤ) (b : Fin d→ℤ)
    (x : Fin s→ℚ) (I : LinearIndependent ℚ (fun j : Fin s=>fun k : Fin d=>(A k j:ℚ)))
    (S : colEval A x=(fun i=>(b i:ℚ))) (P : ∀ j,0≤x j)
    (H : ∀ i j,fitsHeight h (A i j)) (K : ∀ i,fitsHeight h (b i)) :
    ∃ (den : ℕ) (w : Fin s→ℕ), 0<den ∧ (∀ j,w j≤2^(determinantHeight s (d+h+h))) ∧
      ∀ j,(w j:ℚ)=(den:ℚ)*x j :=
  ⟨gramDen A,gramWeights A b,gramWeights_spec A b x I S P H K⟩

#print axioms gram_det_ne_zero
#print axioms gram_small_integer_solution
end BurningVerified.Symbolic.Refute.Transport
