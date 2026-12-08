import DirectSliceLeaf
set_option maxHeartbeats 3700000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

theorem equation_prepend {n : ℕ} {a : Fin (n+1)→ℤ} {k : ℤ} {i j : ℕ}
    {rows : List Row} (E : EquationAt a k i j rows) (r : Row) :
    EquationAt a k (i+1) (j+1) (r::rows) := by
  obtain ⟨p,q,P,Q,U,V⟩ := E
  exact ⟨p,q,P,Q,U,V⟩

/-- Reuse each Farkas multiplier list and append at most one original
    equality-row occurrence. No elimination, rounding, or cut nodes. -/
def directPure {n : ℕ} (a : Fin (n+1)→ℤ) :
    ℕ→ℕ→List ℤ→Proof→Option Proof
  | i,j,hs,.close us => do
    let h ← useHead hs us
    pure (.close (extraUse i j h++us))
  | i,j,hs,.split ts k l r => do
    let p ← directPure a (i+1) (j+1) (0::hs) l
    let q ← directPure a (i+1) (j+1) (0::hs) r
    pure (.split (liftTerms (chart a) ts) k p q)
  | _,_,_,_ => none

theorem directPure_checked {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ)
    (hs : List ℤ) (src dst : List Row) (M : HeadMatching a k hs src dst)
    (E : EquationAt a k i j dst) (p : Proof) (P : purePlanarTree p=true)
    (K : checkTree n src p=true) :
    ∃ q,directPure a i j hs p=some q ∧ checkTree (n+1) dst q=true := by
  induction p generalizing src dst hs i j with
  | close us =>
    obtain ⟨h,H,V⟩ := direct_close_valid a k i j hs src dst M E us K
    exact ⟨.close (extraUse i j h++us),by simp [directPure,H],V⟩
  | point bad pins => contradiction
  | cut us d p ih => contradiction
  | split ts b l r ihl ihr =>
    simp only [purePlanarTree,Bool.and_eq_true] at P
    simp only [checkTree,Bool.and_eq_true] at K
    let zs := liftTerms (chart a) ts
    obtain ⟨q,Q,L⟩ := ihl _ _ _ _ _ (head_cons M (head_low a k b ts))
      (equation_prepend E (low zs b)) P.1 K.1.2
    obtain ⟨p',R,H⟩ := ihr _ _ _ _ _ (head_cons M (head_high a k b ts))
      (equation_prepend E (high zs b)) P.2 K.2
    refine ⟨.split zs b q p',by simp [directPure,zs,Q,R],?_⟩
    simp only [checkTree,Bool.and_eq_true]
    exact ⟨⟨lift_scope (chart a) n (n+1) (chart_scope a) ts K.1.1,L⟩,H⟩

def proofUses : Proof→ℕ
  | .close us => us.length
  | .point _ _ => 0
  | .cut us _ p => us.length+proofUses p
  | .split _ _ l r => proofUses l+proofUses r

theorem directPure_shape {n : ℕ} (a : Fin (n+1)→ℤ) (i j : ℕ)
    (hs : List ℤ) (p q : Proof) (H : directPure a i j hs p=some q) :
    purePlanarTree q=true ∧ proofShape q=proofShape p ∧
      proofUses p≤proofUses q ∧ proofUses q≤proofUses p+(proofShape p).leaves := by
  induction p generalizing i j hs q with
  | close us =>
    unfold directPure at H
    cases E : useHead hs us with
    | none => simp [E] at H
    | some h =>
      have F : Proof.close (extraUse i j h++us)=q := by simpa [E] using H
      subst q
      have Z := extraUse_small i j h
      refine ⟨rfl,rfl,?_,?_⟩ <;> simp only [proofUses,List.length_append,proofShape,Shape.leaves] <;> omega
  | point bad pins => contradiction
  | cut us d p ih => contradiction
  | split ts b l r ihl ihr =>
    unfold directPure at H
    cases L : directPure a (i+1) (j+1) (0::hs) l with
    | none => simp [L] at H
    | some u =>
      cases R : directPure a (i+1) (j+1) (0::hs) r with
      | none => simp [L,R] at H
      | some v =>
        have F : Proof.split (liftTerms (chart a) ts) b u v=q := by simpa [L,R] using H
        subst q
        obtain ⟨P,Q,A,B⟩ := ihl _ _ _ _ L
        obtain ⟨T,U,C,D⟩ := ihr _ _ _ _ R
        refine ⟨by simp [purePlanarTree,P,T],by simp [proofShape,Q,U],?_,?_⟩ <;>
          simp only [proofUses,proofShape,Shape.leaves] <;> omega

def directSliceLift {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ)
    (base : List Row) (p : Proof) : Option Proof :=
  let rs := activeRows a k base
  if scopeCheck (n+1) base && decide (divisor a=1) &&
      purePlanarTree p && checkNumbered (childSystem a k rs) p then
    directPure a 0 1 (headRows a rs) p
  else none

theorem directSliceLift_total {n : ℕ} (a : Fin (n+1)→ℤ) (A : divisor a=1) (k : ℤ)
    (base : List Row) (W : wellScoped (n+1) base) (p : Proof)
    (P : purePlanarTree p=true) (K : checkNumbered (childSystem a k (activeRows a k base)) p=true) :
    ∃ q,directSliceLift a k base p=some q := by
  let rs := activeRows a k base
  have S : wellScoped (n+1) rs := addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  have T := K
  simp only [checkNumbered,Bool.and_eq_true] at T
  obtain ⟨q,Q,_⟩ := directPure_checked a k 0 1 (headRows a rs)
    (childSystem a k rs).rows rs (head_initial a k rs A S) (activeSigns a k base) p P T.2
  exact ⟨q,by simp [directSliceLift,rs,(scoped_exact _ _).mpr W,A,P,K,Q]⟩

theorem directSliceLift_checked {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ)
    (base : List Row) (p q : Proof) (H : directSliceLift a k base p=some q) :
    checkNumbered ⟨n+1,activeRows a k base⟩ q=true ∧
      purePlanarTree q=true ∧ proofShape q=proofShape p ∧
      proofUses p≤proofUses q ∧ proofUses q≤proofUses p+(proofShape p).leaves := by
  unfold directSliceLift at H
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
    obtain ⟨r,R,T⟩ := directPure_checked a k 0 1 (headRows a rs) (childSystem a k rs).rows rs
      (head_initial a k rs A S) (activeSigns a k base) p P K.2
    have Y : r=q := Option.some.inj (R.symm.trans H)
    subst r
    refine ⟨?_,directPure_shape a 0 1 (headRows a rs) p q H⟩
    change (scopeCheck (n+1) rs && checkTree (n+1) rs q)=true
    simp [(scoped_exact _ _).mpr S,T]
  · contradiction

#print axioms directSliceLift_checked
#print axioms directSliceLift_total
end BurningVerified.Symbolic.Refute.Transport
