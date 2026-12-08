import RationalSliceForward
import AdaptiveClose
set_option maxHeartbeats 2500000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

def HullIntegerFree (base : List Row) : Prop :=
  ¬∃ z : ℕ→ℤ,TightHull base (fun i=>(z i:ℚ))

theorem hull_free_no_model (A : Numbered) (H : HullIntegerFree A.rows) :
    ¬∃ xs,check A xs=true := by
  rintro ⟨xs,X⟩
  exact H ⟨modelVal xs,fun r _ T=>T _ (check_rational_model A xs X)⟩

theorem hull_free_has_tight (w : ℕ) (base : List Row) (W : wellScoped w base)
    (F : RationalFeasible base) (H : HullIntegerFree base) :
    ∃ r∈base,Tight base r ∧ ∃ i : Fin w,coeffOf w r.terms i≠0 := by
  classical
  by_contra N
  apply H
  obtain ⟨v,V⟩ := F
  refine ⟨fun _=>0,?_⟩
  intro r R T
  have Z : coeffOf w r.terms=fun _=>0 := by
    funext i
    by_contra D
    exact N ⟨r,R,T,i,D⟩
  have rhs : (r.rhs:ℚ)=0 := by
    have E := T v V
    rw [sparse_lin r.terms (W r R),Z] at E
    simpa [qform] using E.symm
  rw [sparse_lin r.terms (W r R),Z,rhs]
  simp [qform]

theorem inverse_is_integer {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (z : ℕ→ℤ) :
    inverseLift a k (fun j=>(z j:ℚ))=
      fun i=>(dot (Function.update z n k) (inverseChart a i):ℚ) := by
  have E : Function.update (fun j=>(z j:ℚ)) n (k:ℚ)=
      fun i=>(Function.update z n k i:ℚ) := by
    funext i
    by_cases D : i=n
    · subst i
      simp
    · simp [Function.update_of_ne D]
  funext i
  unfold inverseLift
  rw [E,lin_int]

theorem child_hull_free_of_parent {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ)
    (base : List Row) (W : wellScoped (n+1) base)
    (F : RationalFeasible (childSystem a k (activeRows a k base)).rows)
    (H : HullIntegerFree base) :
    HullIntegerFree (childSystem a k (activeRows a k base)).rows := by
  let C := (childSystem a k (activeRows a k base)).rows
  let R := activeRows a k base
  have S : wellScoped (n+1) R :=
    addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  rintro ⟨z,Z⟩
  apply H
  let y : ℕ→ℚ := fun i=>(z i:ℚ)
  have Y : AllAffineEqualities C y := (tightHull_exact C F y).mp Z
  refine ⟨fun i=>dot (Function.update z n k) (inverseChart a i),?_⟩
  rw [← inverse_is_integer a k z]
  intro r rmem RT
  let t := childRow a k r
  have E (v : ℕ→ℚ) (V : System v C) : lin v t.terms=(t.rhs:ℚ) := by
    have M := child_rational_recovers a k R S v V
    have B : System (inverseLift a k v) base := fun u U =>
      M u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ U))
    have Eq := RT _ B
    rw [inverse_row_q a k r (W r rmem) v] at Eq
    change lin v t.terms=((r.rhs-headCoeff a (coeffOf (n+1) r.terms)*k:ℤ):ℚ)
    push_cast
    linarith
  have J := Y t.terms (t.rhs:ℚ) E
  rw [inverse_row_q a k r (W r rmem) y]
  change lin y t.terms=((r.rhs-headCoeff a (coeffOf (n+1) r.terms)*k:ℤ):ℚ) at J
  push_cast at J
  linarith

theorem one_const_window_eq (l : ℚ) (C : windowCount (ceilR l) l.floor=1) :
    (ceilR l:ℚ)=l := by
  have E : l.floor=ceilR l := by
    unfold windowCount at C
    omega
  exact le_antisymm (E ▸ (floorR_sandwich l).1) (ceilR_sandwich l).2

theorem one_window_counts {n : ℕ} (solve : Numbered→Option Proof)
    (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ) (p : Proof)
    (H : windowWith solve a base lo 1=some p) :
    ∃ q,solve (childSystem a lo (activeRows a lo base))=some q ∧
      (proofShape p).nodes=(proofShape q).nodes+base.length+6 ∧
      (proofShape p).leaves=(proofShape q).leaves+2 := by
  unfold windowWith at H
  cases L : completeProducer ⟨n+1,low (denseTerms a) (lo-1)::base⟩ with
  | none => simp [L] at H
  | some l =>
    cases U : completeProducer ⟨n+1,windowEnd a base lo 1⟩ with
    | none => simp [L,U] at H
    | some u =>
      cases Q : solve (childSystem a lo (activeRows a lo base)) with
      | none => simp [L,U,windowChildren,List.mapM_cons,Q] at H
      | some q =>
        have E : compileWindow a base lo [q] l u=some p := by
          simpa [L,U,windowChildren,List.mapM_cons,Q] using H
        obtain ⟨S,T⟩ := compileWindow_counts a base lo [q] l u p E
        obtain ⟨j,rfl⟩ := producer_is_close _ _ L
        obtain ⟨k,rfl⟩ := producer_is_close _ _ U
        simp [nodeSum,leafSum,padTotal,proofShape,Shape.nodes,Shape.leaves] at S T
        exact ⟨q,rfl,by omega,by omega⟩

theorem child_active_row_count {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row) :
    (childSystem a k (activeRows a k base)).rows.length=base.length+2 := by
  simp [childSystem,activeRows,Nat.add_assoc]

/-- On bounded rationally feasible systems whose affine hull misses the
    integer lattice, the actual adaptive refutation is a single chain of
    equality reductions, with at most two extra leaves at each depth. -/
theorem adaptive_hull_proof_shape (w : ℕ) (base : List Row)
    (W : wellScoped w base) (F : RationalFeasible base)
    (B : BoundedRelaxation ⟨w,base⟩) (N : HullIntegerFree base)
    (p : Proof) (H : adaptiveProof ⟨w,base⟩=some p) :
    (proofShape p).nodes≤3+w*(base.length+w+5) ∧ (proofShape p).leaves≤2*w := by
  induction w generalizing base p with
  | zero =>
    obtain ⟨r,_,_,i,_⟩ := hull_free_has_tight 0 base W F N
    exact i.elim0
  | succ n ih =>
    let a := adaptive n base
    obtain ⟨r,R,T,I⟩ := hull_free_has_tight (n+1) base W F N
    obtain ⟨d,D,c,C⟩ := tight_row_candidate base r R W I T
    obtain ⟨l,u,L,U,E⟩ := adaptive_tight_or_zero base W F B
      ⟨d,List.mem_cons_of_mem _ D,c,C⟩
    have J := adaptive_window_of_proof base W F l u L U p H
    rcases E with E|⟨E,rfl⟩
    · rw [E] at J
      obtain ⟨R,S⟩ := zero_window_three_nodes _ _ _ _ _ J
      omega
    · rw [E] at J
      obtain ⟨q,Q,nodes,leaves⟩ := one_window_counts _ _ _ _ _ J
      let child := childSystem a (ceilR l) (activeRows a (ceilR l) base)
      have K : ∀ v,System v base → lin v (denseTerms a)=(ceilR l:ℚ) := by
        intro v V
        rw [one_const_window_eq l E]
        exact (normalBand_constant_iff a base W F B l).mp ⟨L,U⟩ v V
      have CF : RationalFeasible child.rows := by
        obtain ⟨v,V⟩ := F
        exact active_child_feasible a (adaptive_primitive n base) (ceilR l) base W v V (K v V)
      have NB : HullIntegerFree child.rows := child_hull_free_of_parent a (ceilR l) base W CF N
      have CV := windowChildren_bounded a base (ceilR l) 1 W B child (by
        change child∈child::_; simp)
      have Q' : adaptiveProof ⟨n,child.rows⟩=some q := Q
      obtain ⟨PN,PL⟩ := ih child.rows CV.2.1 CF CV.2.2 NB q Q'
      rw [show child.rows.length=base.length+2 from child_active_row_count _ _ _] at PN
      constructor
      · rw [nodes,Nat.succ_mul]
        have Eq : base.length+2+n+5=base.length+(n+1)+5+1 := by omega
        rw [Eq,Nat.mul_add,Nat.mul_one] at PN
        omega
      · omega

theorem adaptive_hull_proof (A : Numbered) (W : wellScoped A.width A.rows)
    (F : RationalFeasible A.rows) (B : BoundedRelaxation A) (N : HullIntegerFree A.rows) :
    ∃ p,adaptiveProof A=some p ∧ checkNumbered A p=true ∧
      (proofShape p).nodes≤3+A.width*(A.rows.length+A.width+5) ∧
      (proofShape p).leaves≤2*A.width := by
  obtain ⟨p,P⟩ := (adaptiveProof_exact A W B).mpr (hull_free_no_model A N)
  refine ⟨p,P,adaptiveProof_sound A p P,?_⟩
  cases A with
  | mk w rows => exact adaptive_hull_proof_shape w rows W F B N p P

#print axioms child_hull_free_of_parent
#print axioms adaptive_hull_proof
end BurningVerified.Symbolic.Refute.Transport
