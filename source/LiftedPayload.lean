import ActualPlanHeight
set_option maxHeartbeats 4400000
namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice

theorem useHead_magnitude (hs : List ℤ) (us : List Use) (h : ℤ) (B M : ℕ)
    (H : useHead hs us=some h) (C : ∀ z∈hs,z.natAbs≤B) (D : ∀ u∈us,u.2≤M) :
    h.natAbs≤us.length*(B*M) := by
  induction us generalizing h with
  | nil =>
    cases H
    simp
  | cons u us ih =>
    obtain ⟨i,k⟩ := u
    change (do let x ← hs[i]?; let t ← useHead hs us; pure ((k:ℤ)*x+t))=some h at H
    obtain ⟨x,X,H⟩ := Option.bind_eq_some_iff.mp H
    obtain ⟨t,T,H⟩ := Option.bind_eq_some_iff.mp H
    cases H
    have A := Int.natAbs_add_le ((k:ℤ)*x) t
    have B' := C x (List.mem_of_getElem? X)
    have M' := D (i,k) (by simp)
    have R := (Nat.mul_le_mul M' B')
    rw [Int.natAbs_mul,Int.natAbs_natCast] at A
    simp only [List.length_cons,Nat.add_mul,one_mul]
    have Q := ih t T (fun u U=>D u (List.mem_cons_of_mem _ U))
    nlinarith only [A,Q,R]

theorem extraUse_magnitude (i j : ℕ) (h : ℤ) (u : Use) (U : u∈extraUse i j h) :
    u.2=h.natAbs := by
  unfold extraUse at U
  split at U
  · simp at U
  · split at U
    · rename_i P
      have E : u=(j,h.toNat) := List.mem_singleton.mp U
      rw [E]
      omega
    · rename_i P
      have E : u=(i,(-h).toNat) := List.mem_singleton.mp U
      rw [E]
      omega

theorem liftedClose_multiplier_bound (hs : List ℤ) (us : List Use) (h : ℤ)
    (i j B M : ℕ) (H : useHead hs us=some h)
    (C : ∀ z∈hs,z.natAbs≤B) (D : ∀ u∈us,u.2≤M) :
    ∀ u∈extraUse i j h++us,u.2≤max M (us.length*(B*M)) := by
  intro u U
  rcases List.mem_append.mp U with U|U
  · rw [extraUse_magnitude i j h u U]
    exact (useHead_magnitude hs us h B M H C D).trans (le_max_right _ _)
  · exact (D u U).trans (le_max_left _ _)

theorem chart_term_height {n : ℕ} (a : Fin (n+1)→ℤ) (A : ℕ) (H : ∀ i,fitsHeight A (a i))
    (j : ℕ) (t : Term ℕ) (T : t∈chart a j) : fitsHeight (n*(A+1)) t.2 := by
  unfold chart at T
  split at T
  · rename_i J
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp T
    let v : Fin (n+1)→ℤ := Pi.single i 1
    have H' : ∀ l,(v l).natAbs≤1 := by intro l; by_cases E : l=i <;> simp [v,E]
    have N := (normalForm_forward_bound a v (2^A) 1 (one_le_pow₀ (by decide)) H H').2 ⟨j,J⟩
    have E : liftCoeffs a (Pi.single ⟨j,J⟩ 1) i=(normalForm a v).2 ⟨j,J⟩ := by
      unfold liftCoeffs
      have LC (x y : Fin n→ℤ) : form x y=form y x := by simp only [form,mul_comm]
      rw [LC,form_basis]
    change fitsHeight _ (liftCoeffs a (Pi.single ⟨j,J⟩ 1) i)
    rw [E]
    unfold fitsHeight
    unfold maxCoordFactor at N
    rw [mul_one] at N
    apply N.trans_eq
    rw [show 2*2^A=2^(A+1) by rw [Nat.pow_succ,Nat.mul_comm],← Nat.pow_mul,Nat.mul_comm (A+1) n]
  · simp at T

#print axioms liftedClose_multiplier_bound
#print axioms chart_term_height
end BurningVerified.Symbolic.Refute.Transport
