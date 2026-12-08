import PairChartHeight
set_option maxHeartbeats 4600000
namespace BurningVerified.Symbolic.Refute.Lattice

theorem divisor_bound {n : ℕ} (a : Fin n→ℤ) (K : ℕ) (H : ∀ i,(a i).natAbs≤K) :
    divisor a≤K := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have B := ih (Fin.tail a) (fun i=>H i.succ)
    change (a 0).gcd (divisor (Fin.tail a):ℤ)≤K
    rw [Int.gcd_def,Int.natAbs_natCast]
    by_cases Z : (a 0).natAbs=0
    · simpa [Z] using B
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero Z) (Nat.gcd_dvd_left _ _)).trans (H 0)

def maxCoordFactor (K n : ℕ) := (2*K)^n

theorem orient_abs (a z : ℤ) : (orient a z).natAbs=z.natAbs := by
  unfold orient
  split
  · rfl
  · exact Int.natAbs_neg _

theorem orient_symm_abs (a z : ℤ) : ((orient a).symm z).natAbs=z.natAbs := by
  have H := orient_abs a ((orient a).symm z)
  rwa [AddEquiv.apply_symm_apply,eq_comm] at H

theorem normalForm_forward_bound {n : ℕ} (a x : Fin (n+1)→ℤ) (K M : ℕ) (K0 : 1≤K)
    (A : ∀ i,(a i).natAbs≤K) (X : ∀ i,(x i).natAbs≤M) :
    let z := normalForm a x
    z.1.natAbs≤maxCoordFactor K n*M ∧ ∀ i,(z.2 i).natAbs≤maxCoordFactor K n*M := by
  induction n with
  | zero =>
    change (orient (a 0) (x 0)).natAbs≤maxCoordFactor K 0*M ∧ _
    refine ⟨by simpa only [maxCoordFactor,pow_zero,one_mul,orient_abs] using X 0,fun i=>Fin.elim0 i⟩
  | succ n ih =>
    let z := normalForm (Fin.tail a) (Fin.tail x)
    let p := pairNormal (a 0) (divisor (Fin.tail a):ℤ) (x 0,z.1)
    let C := maxCoordFactor K n*M
    have h : 1≤maxCoordFactor K n := one_le_pow₀ (by omega)
    have CM : M≤C := Nat.le_mul_of_pos_left _ (by omega)
    have T := ih (Fin.tail a) (Fin.tail x) (fun i=>A i.succ) (fun i=>X i.succ)
    have G : ((divisor (Fin.tail a):ℤ)).natAbs≤K := by
      rw [Int.natAbs_natCast]
      exact divisor_bound (Fin.tail a) K (fun i=>A i.succ)
    have D := (pairNormal_bounds (a 0) (divisor (Fin.tail a):ℤ) (x 0,z.1) K C K0 (A 0) G
      ((X 0).trans CM) T.1).1
    have CB : (2*K)*C=maxCoordFactor K (n+1)*M := by
      unfold C maxCoordFactor
      rw [Nat.pow_succ']; ring
    change p.1.natAbs≤_ ∧ ∀ i,(Fin.cons (α:=fun _ : Fin (n+1)=>ℤ) p.2 z.2 i).natAbs≤_
    refine ⟨CB ▸ D.1,?_⟩
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [Fin.cons_zero,← CB] using D.2
    · have Q : C≤(2*K)*C := Nat.le_mul_of_pos_left _ (by omega)
      simpa only [Fin.cons_succ,← CB] using (T.2 j).trans Q

theorem normalForm_inverse_bound {n : ℕ} (a : Fin (n+1)→ℤ) (x : ℤ×(Fin n→ℤ)) (K M : ℕ)
    (K0 : 1≤K) (A : ∀ i,(a i).natAbs≤K) (X : x.1.natAbs≤M)
    (Y : ∀ i,(x.2 i).natAbs≤M) :
    ∀ i,((normalForm a).symm x i).natAbs≤maxCoordFactor K n*M := by
  induction n generalizing M with
  | zero =>
    intro i
    refine Fin.cases ?_ (fun t=>Fin.elim0 t) i
    change ((orient (a 0)).symm x.1).natAbs≤_
    simpa only [maxCoordFactor,pow_zero,one_mul,orient_symm_abs] using X
  | succ n ih =>
    let z := (pairNormal (a 0) (divisor (Fin.tail a):ℤ)).symm (x.1,x.2 0)
    let C := (2*K)*M
    have J : M≤C := Nat.le_mul_of_pos_left _ (by omega)
    have G : ((divisor (Fin.tail a):ℤ)).natAbs≤K := by
      rw [Int.natAbs_natCast]
      exact divisor_bound (Fin.tail a) K (fun i=>A i.succ)
    have D := (pairNormal_bounds (a 0) (divisor (Fin.tail a):ℤ) (x.1,x.2 0) K M K0 (A 0) G X (Y 0)).2
    have T := ih (Fin.tail a) (z.2,Fin.tail x.2) C (fun i=>A i.succ) D.2 (fun i=>(Y i.succ).trans J)
    have C' : maxCoordFactor K n*C = maxCoordFactor K (n+1)*M := by
      unfold C maxCoordFactor
      rw [Nat.pow_succ]; ring
    have H : 1≤maxCoordFactor K n := one_le_pow₀ (by omega)
    intro i
    change (Fin.cons (α:=fun _ : Fin (n+2)=>ℤ) z.1 ((normalForm (Fin.tail a)).symm (z.2,Fin.tail x.2)) i).natAbs≤_
    refine Fin.cases ?_ (fun j=>?_) i
    · have K := Nat.le_mul_of_pos_left C (by omega : 0<maxCoordFactor K n)
      simpa only [Fin.cons_zero,← C'] using D.1.trans K
    · simpa only [Fin.cons_succ,← C'] using T j

#print axioms normalForm_forward_bound
#print axioms normalForm_inverse_bound
end BurningVerified.Symbolic.Refute.Lattice
