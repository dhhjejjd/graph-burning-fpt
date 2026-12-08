import IntegralChartHeight
open scoped BigOperators
set_option maxHeartbeats 4700000
namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice

def fitsHeight (h : ℕ) (z : ℤ) : Prop := z.natAbs≤2^h

def rowHeight (n h : ℕ) (r : Row) : Prop :=
  fitsHeight h r.rhs ∧ ∀ i,fitsHeight h (coeffOf n r.terms i)

theorem coeff_dense {n : ℕ} (a : Fin n→ℤ) (i : Fin n) :
    coeffOf n (denseTerms a) i=a i := by
  simp only [coeffOf,Fourier.coeff,denseTerms,List.map_ofFn,List.sum_ofFn]
  have H (j : Fin n) : (if j.val=i.val then a j else 0)=(if j=i then a j else 0) := by
    by_cases J : j=i
    · simp [J]
    · have K : j.val≠i.val := fun E=>J (Fin.ext E)
      simp [J,K]
  change (∑ j,if j.val=i.val then a j else 0)=a i
  simp only [H,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem abs_sum_le {ι : Type*} (s : Finset ι) (f : ι→ℤ) :
    (∑ i∈s,f i).natAbs≤∑ i∈s,(f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s J ih =>
    simp only [Finset.sum_insert J]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem pow2_covers_succ (d : ℕ) : d+1≤(2:ℕ)^d := by
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.pow_succ]; omega

theorem form_height {n : ℕ} (a x : Fin n→ℤ) (A X : ℕ)
    (H : ∀ i,fitsHeight A (a i)) (G : ∀ i,fitsHeight X (x i)) :
    fitsHeight (n+A+X) (form a x) := by
  unfold fitsHeight form
  refine (abs_sum_le Finset.univ _).trans ?_
  have T : (∑ i,(a i*x i).natAbs)≤∑ _i : Fin n,(2^A)*(2^X) := by
    apply Finset.sum_le_sum
    intro i _
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (H i) (G i)
  refine T.trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
  have J : n≤(2:ℕ)^n := (Nat.le_succ n).trans (pow2_covers_succ n)
  change n*((2:ℕ)^A*2^X)≤(2:ℕ)^n*((2:ℕ)^A*2^X)
  exact Nat.mul_le_mul_right _ J

theorem normalForm_inv_height {n : ℕ} (a : Fin (n+1)→ℤ) (x : ℤ×(Fin n→ℤ))
    (A X : ℕ) (H : ∀ i,fitsHeight A (a i))
    (C : fitsHeight X x.1) (D : ∀ i,fitsHeight X (x.2 i)) :
    ∀ i,fitsHeight (n*(A+1)+X) ((normalForm a).symm x i) := by
  intro i
  have J := normalForm_inverse_bound a x (2^A) (2^X) (one_le_pow₀ (by decide)) H C D i
  unfold maxCoordFactor at J
  unfold fitsHeight
  refine J.trans_eq ?_
  rw [Nat.pow_add]
  have T : (2:ℕ)*2^A=2^(A+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  rw [T,← Nat.pow_mul,Nat.mul_comm (A+1) n]

theorem pulled_height {n : ℕ} (a b : Fin (n+1)→ℤ) (A H : ℕ)
    (K : ∀ i,fitsHeight A (a i)) (R : ∀ i,fitsHeight H (b i)) :
    fitsHeight ((n+1)+H+n*(A+1)) (headCoeff a b) ∧
      ∀ j,fitsHeight ((n+1)+H+n*(A+1)) (pullCoeffs a b j) := by
  constructor
  · apply form_height _ _ H (n*(A+1)) R
    have S := normalForm_inv_height a (1,0) A 0 K (by simp [fitsHeight])
      (by intro i; simp [fitsHeight])
    simpa only [add_zero] using S
  · intro j
    apply form_height _ _ H (n*(A+1)) R
    have S := normalForm_inv_height a (0,Pi.single j 1) A 0 K (by simp [fitsHeight])
      (by intro i; by_cases Q : i=j <;> simp [Q,fitsHeight])
    simpa only [add_zero] using S

def sliceHeight (n h a k : ℕ) := (n+1)+h+n*(a+1)+k+1

theorem childRow_height {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (r : Row)
    (A H K : ℕ) (U : ∀ i,fitsHeight A (a i)) (V : rowHeight (n+1) H r) (W : fitsHeight K k) :
    rowHeight n (sliceHeight n H A K) (childRow a k r) := by
  let b := coeffOf (n+1) r.terms
  let B := (n+1)+H+n*(A+1)
  have ⟨P,Q⟩ := pulled_height a b A H U V.2
  have Z : H≤B+K := by dsimp [B]; omega
  have C : B≤sliceHeight n H A K := by dsimp [B,sliceHeight]; omega
  constructor
  · change (r.rhs-headCoeff a b*k).natAbs≤2^(B+K+1)
    have R : r.rhs.natAbs≤2^(B+K) := V.1.trans (Nat.pow_le_pow_right (by decide) Z)
    have L := Nat.mul_le_mul P W
    have U := Int.natAbs_sub_le r.rhs (headCoeff a b*k)
    rw [Int.natAbs_mul] at U
    change (headCoeff a b).natAbs*k.natAbs≤(2:ℕ)^B*2^K at L
    rw [← Nat.pow_add] at L
    rw [Nat.pow_succ]
    omega
  · intro j
    have T := (Q j).trans (Nat.pow_le_pow_right (by decide) C)
    change fitsHeight _ (coeffOf n (denseTerms (pullCoeffs a b)) j)
    rwa [coeff_dense]

#print axioms childRow_height
end BurningVerified.Symbolic.Refute.Transport
