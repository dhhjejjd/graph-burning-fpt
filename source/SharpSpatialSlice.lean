import SharpPlane
set_option maxHeartbeats 2700000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

def sharpLiftSlice (a : Fin 3→ℤ) (k : ℤ) (base : List Row) : Option Proof := do
  let p ← sharpPlane (childSystem a k (activeRows a k base)).rows
  directSliceLift a k base p

theorem sharpLiftSlice_checked (a : Fin 3→ℤ) (k : ℤ) (base : List Row) (p : Proof)
    (H : sharpLiftSlice a k base=some p) :
    SliceOkay ⟨3,activeRows a k base⟩ 8 15 (.inr p) := by
  obtain ⟨q,Q,R⟩ := Option.bind_eq_some_iff.mp H
  obtain ⟨_,_,L,N⟩ := sharpPlane_checked _ _ Q
  obtain ⟨V,Y,J,_,_⟩ := directSliceLift_checked a k base q p R
  exact ⟨V,Y,by simpa only [J] using L,by simpa only [J] using N⟩

theorem sharpLiftSlice_total (C : AllPlaneShort) (a : Fin 3→ℤ) (P : divisor a=1)
    (k : ℤ) (base : List Row) (W : wellScoped 3 base) (G : BoundedRelaxation ⟨3,base⟩)
    (N : ¬∃ xs,check ⟨3,base⟩ xs=true) :
    ∃ p,sharpLiftSlice a k base=some p := by
  let rs := activeRows a k base
  let A := childSystem a k rs
  have S : wellScoped 3 rs := addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  have B : BoundedRelaxation A := child_bounded a k rs S
    (BoundedRelaxation.push (A:=⟨3,base⟩) (B:=⟨3,rs⟩) rfl
      (fun r R=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ R)) G)
  have T : wellScoped 2 A.rows := childSystem_scoped a k rs
  have Z : ¬∃ ys,check ⟨2,A.rows⟩ ys=true := by
    rintro ⟨ys,Y⟩
    have E := recoverModel_checked a k rs S ys Y
    exact N ⟨_,restrict_integer (fun r R=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ R)) E⟩
  obtain ⟨p,E,F⟩ := sharpPlane_total A.rows T B Z (fun J=>C A.rows T B J Z)
  obtain ⟨q,Q⟩ := directSliceLift_total a P k base W p F.2.1 F.1
  exact ⟨q,by simp [sharpLiftSlice,show sharpPlane (childSystem a k (activeRows a k base)).rows=some p from E,Q]⟩

def sharpInside (a : Fin 3→ℤ) : List Row → ℤ → ℕ → Option Proof
  | base,lo,0 => completeProducer ⟨3,before a lo::base⟩
  | base,lo,s+1 => do
    let left ← sharpLiftSlice a lo base
    let right ← sharpInside a (before a lo::base) (lo+1) s
    pure (.split (denseTerms a) lo left right)

theorem sharpInside_checked (a : Fin 3→ℤ) (base : List Row) (lo : ℤ) (size : ℕ)
    (W : wellScoped 3 base) (p : Proof) (H : sharpInside a base lo size=some p) :
    SliceOkay ⟨3,before a lo::base⟩ (8*size+1) (16*size+1) (.inr p) := by
  induction size generalizing base lo p with
  | zero =>
    have V := completeProducer_sound _ (addScopedRow W _ (before_scope a lo)) p H
    obtain ⟨u,rfl⟩ := producer_is_close _ _ H
    refine ⟨V,rfl,?_,?_⟩ <;> simp [proofShape,Shape.nodes,Shape.leaves]
  | succ s ih =>
    have S : wellScoped 3 (before a lo::base) := addScopedRow W _ (before_scope a lo)
    unfold sharpInside at H
    obtain ⟨l,L,K⟩ := Option.bind_eq_some_iff.mp H
    obtain ⟨r,R,Y⟩ := Option.bind_eq_some_iff.mp K
    have X : Proof.split (denseTerms a) lo l r=p := Option.some.inj Y
    subst p
    obtain ⟨PL,PP,L1,L2⟩ := sharpLiftSlice_checked _ _ _ _ L
    obtain ⟨QR,QP,R1,R2⟩ := ih _ _ S _ R
    rw [before_shift] at QR
    refine ⟨checked_split a _ lo S l r PL QR,by simp [purePlanarTree,PP,QP],?_,?_⟩
    · simp only [proofShape,Shape.leaves]; omega
    · simp only [proofShape,Shape.nodes]; omega

theorem sharpInside_total (C : AllPlaneShort) (a : Fin 3→ℤ) (P : divisor a=1)
    (base : List Row) (lo : ℤ) (size : ℕ) (W : wellScoped 3 base) (G : BoundedRelaxation ⟨3,base⟩)
    (N : ¬∃ xs,check ⟨3,base⟩ xs=true)
    (H : ¬RationalFeasible (windowEnd a base lo size)) :
    ∃ p,sharpInside a base lo size=some p := by
  induction size generalizing base lo with
  | zero =>
    obtain ⟨p,Q⟩ := (completeProducer_exact ⟨3,before a lo::base⟩
      (addScopedRow W _ (before_scope a lo))).mpr H
    exact ⟨p,Q⟩
  | succ s ih =>
    have S : wellScoped 3 (before a lo::base) := addScopedRow W _ (before_scope a lo)
    have B : BoundedRelaxation (⟨3,before a lo::base⟩ : Numbered) :=
      BoundedRelaxation.push (A:=⟨3,base⟩) (B:=⟨3,before a lo::base⟩)
        rfl (fun r R=>List.mem_cons_of_mem _ R) G
    have D : ¬∃ xs,check ⟨3,before a lo::base⟩ xs=true :=
      fun ⟨xs,X⟩=>N ⟨xs,restrict_integer (fun r R=>List.mem_cons_of_mem _ R) X⟩
    obtain ⟨p,E⟩ := sharpLiftSlice_total C a P lo base W G N
    obtain ⟨q,F⟩ := ih _ _ S B D H
    exact ⟨.split (denseTerms a) lo p q,by simp [sharpInside,E,F]⟩

def sharpWindow (a : Fin 3→ℤ) (base : List Row) (lo : ℤ) (size : ℕ) : Option Proof := do
  let left ← completeProducer ⟨3,low (denseTerms a) (lo-1)::base⟩
  let right ← sharpInside a base lo size
  pure (.split (denseTerms a) (lo-1) left right)

theorem sharpWindow_checked (a : Fin 3→ℤ) (base : List Row) (lo : ℤ) (size : ℕ)
    (W : wellScoped 3 base) (p : Proof) (H : sharpWindow a base lo size=some p) :
    SliceOkay ⟨3,base⟩ (8*size+2) (16*size+3) (.inr p) := by
  obtain ⟨l,L,K⟩ := Option.bind_eq_some_iff.mp H
  obtain ⟨r,R,Y⟩ := Option.bind_eq_some_iff.mp K
  have X : Proof.split (denseTerms a) (lo-1) l r=p := Option.some.inj Y
  subst p
  have PL := completeProducer_sound _ (addScopedRow W _ (dense_scope a)) l L
  obtain ⟨QR,QP,R1,R2⟩ := sharpInside_checked _ _ _ _ W _ R
  obtain ⟨us,rfl⟩ := producer_is_close _ _ L
  refine ⟨checked_split a _ (lo-1) W _ r PL QR,by simp [purePlanarTree,QP],?_,?_⟩
  · simp only [proofShape,Shape.leaves]; omega
  · simp only [proofShape,Shape.nodes]; omega

theorem sharpWindow_total (C : AllPlaneShort) (a : Fin 3→ℤ) (P : divisor a=1)
    (base : List Row) (lo : ℤ) (size : ℕ) (W : wellScoped 3 base) (G : BoundedRelaxation ⟨3,base⟩)
    (N : ¬∃ xs,check ⟨3,base⟩ xs=true)
    (L : ¬RationalFeasible (low (denseTerms a) (lo-1)::base))
    (R : ¬RationalFeasible (windowEnd a base lo size)) :
    ∃ p,sharpWindow a base lo size=some p := by
  obtain ⟨p,E⟩ := (completeProducer_exact ⟨3,low (denseTerms a) (lo-1)::base⟩
    (addScopedRow W _ (dense_scope a))).mpr L
  obtain ⟨q,F⟩ := sharpInside_total C a P base lo size W G N R
  exact ⟨.split (denseTerms a) (lo-1) p q,by simp [sharpWindow,E,F]⟩

#print axioms sharpWindow_total
#print axioms sharpWindow_checked
end BurningVerified.Symbolic.Refute.Transport
