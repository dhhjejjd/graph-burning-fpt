import PlaneSlice
set_option maxHeartbeats 2900000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

def planeInside (a : Fin 2→ℤ) : List Row→ℤ→ℕ→Option Proof
  | base,k,0 => completeProducer ⟨2,before a k::base⟩
  | base,k,d+1 => do
    let left ← planeSliceProof a k base
    let right ← planeInside a (before a k::base) (k+1) d
    pure (.split (denseTerms a) k left right)

def planeWindow (a : Fin 2→ℤ) (base : List Row) (lo : ℤ) (size : ℕ) : Option Proof := do
  let left ← completeProducer ⟨2,low (denseTerms a) (lo-1)::base⟩
  let right ← planeInside a base lo size
  pure (.split (denseTerms a) (lo-1) left right)

theorem checked_split {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (k : ℤ)
    (W : wellScoped (n+1) base) (p q : Proof)
    (L : checkNumbered ⟨n+1,low (denseTerms a) k::base⟩ p=true)
    (R : checkNumbered ⟨n+1,high (denseTerms a) k::base⟩ q=true) :
    checkNumbered ⟨n+1,base⟩ (.split (denseTerms a) k p q)=true := by
  have S : (denseTerms a).all (fun t=>decide (t.1<n+1))=true :=
    List.all_eq_true.mpr (fun t T=>decide_eq_true (dense_scope a t T))
  simp only [checkNumbered,Bool.and_eq_true] at L R ⊢
  simp only [checkTree,Bool.and_eq_true]
  exact ⟨(scoped_exact _ _).mpr W,⟨⟨S,L.2⟩,R.2⟩⟩

theorem planeInside_checked (a : Fin 2→ℤ) (base : List Row) (lo : ℤ) (s : ℕ)
    (W : wellScoped 2 base) (p : Proof) (E : planeInside a base lo s=some p) :
    checkNumbered ⟨2,before a lo::base⟩ p=true := by
  induction s generalizing base lo p with
  | zero =>
    exact completeProducer_sound _ (addScopedRow W _ (before_scope a lo)) _ E
  | succ s ih =>
    unfold planeInside at E
    cases L : planeSliceProof a lo base with
    | none => simp [L] at E
    | some l =>
      cases R : planeInside a (before a lo::base) (lo+1) s with
      | none => simp [L,R] at E
      | some r =>
        have X : Proof.split (denseTerms a) lo l r=p := by simpa [L,R] using E
        subst p
        have U := planeSlice_sound a lo base W l L
        have S : wellScoped 2 (before a lo::base) := addScopedRow W _ (before_scope a lo)
        have T := ih _ _ S r R
        rw [before_shift] at T
        exact checked_split a _ lo S l r U T

theorem planeWindow_checked (a : Fin 2→ℤ) (base : List Row) (lo : ℤ) (s : ℕ)
    (W : wellScoped 2 base) (p : Proof) (E : planeWindow a base lo s=some p) :
    checkNumbered ⟨2,base⟩ p=true := by
  unfold planeWindow at E
  cases L : completeProducer ⟨2,low (denseTerms a) (lo-1)::base⟩ with
  | none => simp [L] at E
  | some l =>
    cases R : planeInside a base lo s with
    | none => simp [L,R] at E
    | some r =>
      have X : Proof.split (denseTerms a) (lo-1) l r=p := by simpa [L,R] using E
      subst p
      have H := planeInside_checked a base lo s W r R
      exact checked_split a base (lo-1) W l r (completeProducer_sound _ (addScopedRow W _ (dense_scope a)) l L) H

theorem restrict_integer {w : ℕ} {rs ss : List Row} (E : ∀ r∈rs,r∈ss) {xs : List ℤ}
    (H : check ⟨w,ss⟩ xs=true) : check ⟨w,rs⟩ xs=true := by
  obtain ⟨S,T⟩ := (check_iff _ _).mp H
  exact (check_iff _ _).mpr ⟨S,fun r R=>T r (E r R)⟩

theorem planeInside_total (a : Fin 2→ℤ) (P : divisor a=1) (base : List Row)
    (lo : ℤ) (s : ℕ) (W : wellScoped 2 base) (G : BoundedRelaxation ⟨2,base⟩)
    (N : ¬∃ xs,check ⟨2,base⟩ xs=true)
    (R : ¬RationalFeasible (windowEnd a base lo s)) :
    ∃ p,planeInside a base lo s=some p := by
  induction s generalizing base lo with
  | zero => exact (completeProducer_exact ⟨2,before a lo::base⟩
      (addScopedRow W _ (before_scope a lo))).mpr R
  | succ s ih =>
    obtain ⟨l,L⟩ := planeSlice_complete a P lo base W G
      (fun ⟨xs,X⟩=>N ⟨xs,restrict_integer (fun r R=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ R)) X⟩)
    have S : wellScoped 2 (before a lo::base) := addScopedRow W _ (before_scope a lo)
    have E : BoundedRelaxation (⟨2,before a lo::base⟩ : Numbered) :=
      BoundedRelaxation.push (A:=⟨2,base⟩) (B:=⟨2,before a lo::base⟩)
        rfl (fun r H=>List.mem_cons_of_mem _ H) G
    have T : ¬∃ xs,check ⟨2,before a lo::base⟩ xs=true :=
      fun ⟨xs,X⟩=>N ⟨xs,restrict_integer (fun r H=>List.mem_cons_of_mem _ H) X⟩
    obtain ⟨r,U⟩ := ih (before a lo::base) (lo+1) S E T R
    exact ⟨.split (denseTerms a) lo l r,by simp [planeInside,L,U]⟩

theorem planeWindow_total (a : Fin 2→ℤ) (P : divisor a=1) (base : List Row)
    (lo : ℤ) (s : ℕ) (W : wellScoped 2 base) (G : BoundedRelaxation ⟨2,base⟩)
    (N : ¬∃ xs,check ⟨2,base⟩ xs=true)
    (L : ¬RationalFeasible (low (denseTerms a) (lo-1)::base))
    (R : ¬RationalFeasible (windowEnd a base lo s)) :
    ∃ p,planeWindow a base lo s=some p := by
  obtain ⟨l,X⟩ := (completeProducer_exact ⟨2,low (denseTerms a) (lo-1)::base⟩
    (addScopedRow W _ (dense_scope a))).mpr L
  obtain ⟨r,Y⟩ := planeInside_total a P base lo s W G N R
  exact ⟨.split (denseTerms a) (lo-1) l r,by simp [planeWindow,X,Y]⟩

theorem planeInside_shape (a : Fin 2→ℤ) (base : List Row) (lo : ℤ) (s : ℕ)
    (p : Proof) (E : planeInside a base lo s=some p) :
    (proofShape p).leaves≤2*s+1 ∧ (proofShape p).nodes≤4*s+1 := by
  induction s generalizing base lo p with
  | zero =>
    obtain ⟨u,rfl⟩ := producer_is_close _ _ E
    exact ⟨by simp [proofShape,Shape.leaves],by simp [proofShape,Shape.nodes]⟩
  | succ s ih =>
    unfold planeInside at E
    cases L : planeSliceProof a lo base with
    | none => simp [L] at E
    | some l =>
      cases R : planeInside a (before a lo::base) (lo+1) s with
      | none => simp [L,R] at E
      | some r =>
        have X : Proof.split (denseTerms a) lo l r=p := by simpa [L,R] using E
        subst p
        obtain ⟨A,B⟩ := planeSlice_shape _ _ _ _ L
        obtain ⟨C,D⟩ := ih _ _ _ R
        simp only [proofShape,Shape.leaves,Shape.nodes]
        omega

theorem planeWindow_shape (a : Fin 2→ℤ) (base : List Row) (lo : ℤ) (s : ℕ)
    (p : Proof) (E : planeWindow a base lo s=some p) :
    (proofShape p).leaves≤2*s+2 ∧ (proofShape p).nodes≤4*s+3 := by
  unfold planeWindow at E
  cases L : completeProducer ⟨2,low (denseTerms a) (lo-1)::base⟩ with
  | none => simp [L] at E
  | some l =>
    cases R : planeInside a base lo s with
    | none => simp [L,R] at E
    | some r =>
      have X : Proof.split (denseTerms a) (lo-1) l r=p := by simpa [L,R] using E
      subst p
      obtain ⟨u,rfl⟩ := producer_is_close _ _ L
      obtain ⟨A,B⟩ := planeInside_shape _ _ _ _ _ R
      simp only [proofShape,Shape.leaves,Shape.nodes]
      omega

/-- The supplied direction is checked as an exact primitive direction;
    an oversized window is a miss, not an infeasibility result. -/
def planarWithDirection (a : Fin 2→ℤ) (base : List Row) : Option Proof :=
  if scopeCheck 2 base && decide (divisor a=1) then
    let B := normalBand base a
    if B.empty then completeProducer ⟨2,base⟩
    else match B.finiteLevels with
      | none => none
      | some (l,u) =>
        let size := windowCount l u
        if size≤14 then planeWindow a base l size else none
  else none

theorem planarWithDirection_certified (a : Fin 2→ℤ) (base : List Row)
    (p : Proof) (H : planarWithDirection a base=some p) :
    checkNumbered ⟨2,base⟩ p=true ∧
      (proofShape p).leaves≤30 ∧ (proofShape p).nodes≤59 := by
  unfold planarWithDirection at H
  split at H
  · rename_i S
    simp only [Bool.and_eq_true] at S
    have W := (scoped_exact _ _).mp S.1
    dsimp only at H
    split at H
    · have T := completeProducer_sound ⟨2,base⟩ W p H
      obtain ⟨u,rfl⟩ := producer_is_close _ _ H
      exact ⟨T,by simp [proofShape,Shape.leaves],by simp [proofShape,Shape.nodes]⟩
    · split at H
      · contradiction
      · split at H
        · rename_i D
          obtain ⟨L,N⟩ := planeWindow_shape _ _ _ _ _ H
          exact ⟨planeWindow_checked _ _ _ _ W _ H,by omega,by omega⟩
        · contradiction
  · contradiction

theorem planarWithDirection_complete (a : Fin 2→ℤ) (base : List Row)
    (W : wellScoped 2 base) (P : divisor a=1) (G : BoundedRelaxation ⟨2,base⟩)
    (N : ¬∃ xs,check ⟨2,base⟩ xs=true)
    (D : (normalBand base a).empty=true ∨
      ∃ lo hi,(normalBand base a).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤14) :
    ∃ p,planarWithDirection a base=some p := by
  by_cases E : (normalBand base a).empty=true
  · have NR : ¬RationalFeasible base := fun F=> by
      simp [normalBand_nonempty a base W F] at E
    obtain ⟨p,Q⟩ := (completeProducer_exact ⟨2,base⟩ W).mpr NR
    exact ⟨p,by simp [planarWithDirection,(scoped_exact _ _).mpr W,P,E,Q]⟩
  · have F := Bool.eq_false_iff.mpr E
    obtain ⟨lo,hi,Y,C⟩ := D.resolve_left E
    have S := (normalBand base a).gap_count lo hi Y F
    obtain ⟨L,R⟩ := band_tails a base lo hi W (by omega) Y
    obtain ⟨p,Q⟩ := planeWindow_total a P base lo _ W G N L R
    exact ⟨p,by simp [planarWithDirection,(scoped_exact _ _).mpr W,P,F,Y,C,Q]⟩

#print axioms planarWithDirection_certified
#print axioms planarWithDirection_complete
end BurningVerified.Symbolic.Refute.Transport
