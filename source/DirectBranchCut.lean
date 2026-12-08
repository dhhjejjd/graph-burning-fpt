import DirectPureLift
set_option maxHeartbeats 3600000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

theorem direct_combination {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ)
    (hs : List ℤ) (src dst : List Row) (M : HeadMatching a k hs src dst)
    (E : EquationAt a k i j dst) (us : List Use) (s : Row)
    (P : combine src us=some s) :
    ∃ h q,useHead hs us=some h ∧ combine dst (extraUse i j h++us)=some q ∧
      Equivalent q (lift (chart a) (fun _=>0) s) := by
  obtain ⟨r,h,R,H,T⟩ := combine_head a k hs src dst M us s P
  obtain ⟨b,B,B0,B1⟩ := extraUse_math a k i j dst E h
  obtain ⟨q,Q,C,D⟩ := combine_concat dst _ _ b r B R
  refine ⟨h,q,H,Q,?_,fun v=>?_⟩
  · change q.rhs=s.rhs+dot (fun _=>0) (liftTerms (chart a) s.terms)
    rw [dotZero,add_zero,C,B0,T.1]
    ring
  · change dot v q.terms=dot v (liftTerms (chart a) s.terms)
    rw [D v,B1 v,T.2 v]
    ring

theorem equiv_head_zero {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (src dst : Row)
    (H : Equivalent dst (lift (chart a) (fun _=>0) src)) :
    SliceRowRel a k 0 src dst := by
  refine ⟨?_,fun v=>?_⟩
  · rw [H.1]
    change src.rhs+dot (fun _=>0) (liftTerms (chart a) src.terms)=src.rhs+0*k
    rw [dotZero,zero_mul]
  · rw [H.2]
    simp [lift]

/-- Preserve cut and split nodes too. Each use of a child row combination
    is carried over with the same weights and one optional equality row. -/
def directPointFree {n : ℕ} (a : Fin (n+1)→ℤ) :
    ℕ→ℕ→List ℤ→Proof→Option Proof
  | i,j,hs,.close us => do
    let h ← useHead hs us
    pure (.close (extraUse i j h++us))
  | i,j,hs,.cut us d child => do
    let h ← useHead hs us
    let p ← directPointFree a (i+1) (j+1) (0::hs) child
    pure (.cut (extraUse i j h++us) d p)
  | i,j,hs,.split ts b l r => do
    let p ← directPointFree a (i+1) (j+1) (0::hs) l
    let q ← directPointFree a (i+1) (j+1) (0::hs) r
    pure (.split (liftTerms (chart a) ts) b p q)
  | _,_,_,.point _ _ => none

theorem directPointFree_checked {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ)
    (i j : ℕ) (hs : List ℤ) (src dst : List Row)
    (M : HeadMatching a k hs src dst) (E : EquationAt a k i j dst)
    (p : Proof) (P : p.pointFree=true) (K : checkTree n src p=true) :
    ∃ q,directPointFree a i j hs p=some q ∧ checkTree (n+1) dst q=true := by
  induction p generalizing src dst hs i j with
  | close us =>
    obtain ⟨h,H,V⟩ := direct_close_valid a k i j hs src dst M E us K
    exact ⟨.close (extraUse i j h++us),by simp [directPointFree,H],V⟩
  | point bad pins => contradiction
  | cut us d p ih =>
    cases X : combine src us with
    | none => simp [checkTree,X] at K
    | some s =>
      cases Y : roundRow d s with
      | none => simp [checkTree,X,Y] at K
      | some t =>
        have sub : checkTree n (t::src) p=true := by simpa [checkTree,X,Y] using K
        obtain ⟨h,q,H,Q,R⟩ := direct_combination a k i j hs src dst M E us s X
        obtain ⟨r,B,T⟩ := lift_round (chart a) (fun _=>0) d s t Y
        obtain ⟨z,C,V⟩ := Equivalent.round_congr _ _ _ _ ⟨R.1.symm,fun v=>(R.2 v).symm⟩ B
        have Z : Equivalent z (lift (chart a) (fun _=>0) t) :=
          ⟨V.1.trans T.1,fun v=>(V.2 v).trans (T.2 v)⟩
        obtain ⟨q',Q',K'⟩ := ih _ _ _ _ _ (head_cons M (equiv_head_zero a k t z Z))
          (equation_prepend E z) P sub
        exact ⟨.cut (extraUse i j h++us) d q',by simp [directPointFree,H,Q'],
          by simp [checkTree,Q,C,K']⟩
  | split ts b l r ihl ihr =>
    simp only [Proof.pointFree,Bool.and_eq_true] at P
    simp only [checkTree,Bool.and_eq_true] at K
    let zs := liftTerms (chart a) ts
    obtain ⟨q,Q,L⟩ := ihl _ _ _ _ _ (head_cons M (head_low a k b ts))
      (equation_prepend E (low zs b)) P.1 K.1.2
    obtain ⟨p',R,H⟩ := ihr _ _ _ _ _ (head_cons M (head_high a k b ts))
      (equation_prepend E (high zs b)) P.2 K.2
    refine ⟨.split zs b q p',by simp [directPointFree,zs,Q,R],?_⟩
    simp only [checkTree,Bool.and_eq_true]
    exact ⟨⟨lift_scope (chart a) n (n+1) (chart_scope a) ts K.1.1,L⟩,H⟩

theorem directPointFree_shape {n : ℕ} (a : Fin (n+1)→ℤ) (i j : ℕ)
    (hs : List ℤ) (p q : Proof) (H : directPointFree a i j hs p=some q) :
    q.pointFree=true ∧ proofShape q=proofShape p ∧
      proofUses p≤proofUses q ∧ proofUses q≤proofUses p+(proofShape p).nodes := by
  induction p generalizing i j hs q with
  | close us =>
    unfold directPointFree at H
    cases E : useHead hs us with
    | none => simp [E] at H
    | some h =>
      have F : Proof.close (extraUse i j h++us)=q := by simpa [E] using H
      subst q
      have Z := extraUse_small i j h
      refine ⟨rfl,rfl,?_,?_⟩ <;> simp only [proofUses,List.length_append,proofShape,Shape.nodes] <;> omega
  | point bad pins => contradiction
  | cut us d p ih =>
    unfold directPointFree at H
    cases E : useHead hs us with
    | none => simp [E] at H
    | some h =>
      cases R : directPointFree a (i+1) (j+1) (0::hs) p with
      | none => simp [E,R] at H
      | some v =>
        have F : Proof.cut (extraUse i j h++us) d v=q := by simpa [E,R] using H
        subst q
        have Z := extraUse_small i j h
        obtain ⟨A,B,C,D⟩ := ih _ _ _ _ R
        refine ⟨A,by simp [proofShape,B],?_,?_⟩ <;>
          simp only [proofUses,List.length_append,proofShape,Shape.nodes] <;> omega
  | split ts b l r ihl ihr =>
    unfold directPointFree at H
    cases L : directPointFree a (i+1) (j+1) (0::hs) l with
    | none => simp [L] at H
    | some u =>
      cases R : directPointFree a (i+1) (j+1) (0::hs) r with
      | none => simp [L,R] at H
      | some v =>
        have F : Proof.split (liftTerms (chart a) ts) b u v=q := by simpa [L,R] using H
        subst q
        obtain ⟨P,Q,A,B⟩ := ihl _ _ _ _ L
        obtain ⟨T,U,C,D⟩ := ihr _ _ _ _ R
        refine ⟨by simp [Proof.pointFree,P,T],by simp [proofShape,Q,U],?_,?_⟩ <;>
          simp only [proofUses,proofShape,Shape.nodes] <;> omega

def directCutLift {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row)
    (p : Proof) : Option Proof :=
  let rs := activeRows a k base
  if scopeCheck (n+1) base && decide (divisor a=1) &&
      p.pointFree && checkNumbered (childSystem a k rs) p then
    directPointFree a 0 1 (headRows a rs) p
  else none

theorem directCutLift_total {n : ℕ} (a : Fin (n+1)→ℤ) (A : divisor a=1) (k : ℤ)
    (base : List Row) (W : wellScoped (n+1) base) (p : Proof)
    (P : p.pointFree=true) (K : checkNumbered (childSystem a k (activeRows a k base)) p=true) :
    ∃ q,directCutLift a k base p=some q := by
  let rs := activeRows a k base
  have S : wellScoped (n+1) rs := addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  have T := K
  simp only [checkNumbered,Bool.and_eq_true] at T
  obtain ⟨q,Q,_⟩ := directPointFree_checked a k 0 1 (headRows a rs)
    (childSystem a k rs).rows rs (head_initial a k rs A S) (activeSigns a k base) p P T.2
  exact ⟨q,by simp [directCutLift,rs,(scoped_exact _ _).mpr W,A,P,K,Q]⟩

theorem directCutLift_checked {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ)
    (base : List Row) (p q : Proof) (H : directCutLift a k base p=some q) :
    checkNumbered ⟨n+1,activeRows a k base⟩ q=true ∧
      q.pointFree=true ∧ proofShape q=proofShape p ∧
      proofUses p≤proofUses q ∧ proofUses q≤proofUses p+(proofShape p).nodes := by
  unfold directCutLift at H
  dsimp only at H
  split at H
  · rename_i G
    simp only [Bool.and_eq_true,decide_eq_true_eq] at G
    obtain ⟨⟨⟨W,A⟩,P⟩,K⟩ := G
    have X := (scoped_exact _ _).mp W
    let rs := activeRows a k base
    have S : wellScoped (n+1) rs :=
      addScopedRow (addScopedRow X _ (before_scope a k)) _ (dense_scope a)
    simp only [checkNumbered,Bool.and_eq_true] at K
    obtain ⟨r,R,T⟩ := directPointFree_checked a k 0 1 (headRows a rs) (childSystem a k rs).rows rs
      (head_initial a k rs A S) (activeSigns a k base) p P K.2
    have Y : r=q := Option.some.inj (R.symm.trans H)
    subst r
    refine ⟨?_,directPointFree_shape a 0 1 (headRows a rs) p q H⟩
    change (scopeCheck (n+1) rs && checkTree (n+1) rs q)=true
    simp [(scoped_exact _ _).mpr S,T]
  · contradiction

#print axioms directCutLift_checked
#print axioms directCutLift_total
end BurningVerified.Symbolic.Refute.Transport
