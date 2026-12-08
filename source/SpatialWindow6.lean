import SpatialSlice6
set_option maxHeartbeats 3600000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

def spatialInside6 (a : Fin 3→ℤ) : List Row→ℤ→ℕ→Option Planar.Answer
  | base,k,0 => (completeProducer ⟨3,before a k::base⟩).map .inr
  | base,k,s+1 => do
    match ← spatialSlice6 a k base with
    | .inl xs => pure (.inl xs)
    | .inr p =>
      match ← spatialInside6 a (before a k::base) (k+1) s with
      | .inl xs => pure (.inl xs)
      | .inr q => pure (.inr (.split (denseTerms a) k p q))

def spatialWindow6 (a : Fin 3→ℤ) (base : List Row) (lo : ℤ) (s : ℕ) : Option Planar.Answer := do
  let p ← completeProducer ⟨3,low (denseTerms a) (lo-1)::base⟩
  match ← spatialInside6 a base lo s with
  | .inl xs => pure (.inl xs)
  | .inr q => pure (.inr (.split (denseTerms a) (lo-1) p q))

theorem spatialInside6_checked (a : Fin 3→ℤ) (base : List Row) (lo : ℤ) (s : ℕ)
    (W : wellScoped 3 base) (r : Planar.Answer) (E : spatialInside6 a base lo s=some r) :
    SliceOkay ⟨3,before a lo::base⟩ (14*s+1) (28*s+1) r := by
  induction s generalizing base lo r with
  | zero =>
    have S : wellScoped 3 (before a lo::base) := addScopedRow W _ (before_scope a lo)
    obtain ⟨p,G,rfl⟩ := Option.map_eq_some_iff.mp E
    have V := completeProducer_sound ⟨3,before a lo::base⟩ S p G
    obtain ⟨u,rfl⟩ := producer_is_close _ _ G
    simp [SliceOkay,V,purePlanarTree,proofShape,Shape.leaves,Shape.nodes]
  | succ s ih =>
    have S : wellScoped 3 (before a lo::base) := addScopedRow W _ (before_scope a lo)
    unfold spatialInside6 at E
    cases L : spatialSlice6 a lo base with
    | none => simp [L] at E
    | some left =>
      cases left with
      | inl xs =>
        have J : Sum.inl xs=r := by simpa [L] using E
        subst r
        have H := spatialSlice6_checked a lo base W (.inl xs) L
        exact restrict_integer (fun u U=>List.mem_cons_of_mem _ U) H
      | inr p =>
        have LP := spatialSlice6_checked a lo base W (.inr p) L
        cases R : spatialInside6 a (before a lo::base) (lo+1) s with
        | none => simp [L,R] at E
        | some right =>
          have RP := ih _ _ S _ R
          cases right with
          | inl xs =>
            have J : Sum.inl xs=r := by simpa [L,R] using E
            subst r
            exact restrict_integer (fun u U=>List.mem_cons_of_mem _ U) RP
          | inr q =>
            have J : Sum.inr (.split (denseTerms a) lo p q)=r := by simpa [L,R] using E
            subst r
            obtain ⟨A,B,C,D⟩ := LP
            obtain ⟨F,G,H,I⟩ := RP
            rw [before_shift] at F
            refine ⟨checked_split a _ lo S p q A F,by simp [purePlanarTree,B,G],?_,?_⟩
            · simp only [proofShape,Shape.leaves]; omega
            · simp only [proofShape,Shape.nodes]; omega

theorem spatialWindow6_checked (a : Fin 3→ℤ) (base : List Row) (lo : ℤ) (s : ℕ)
    (W : wellScoped 3 base) (r : Planar.Answer) (E : spatialWindow6 a base lo s=some r) :
    SliceOkay ⟨3,base⟩ (14*s+2) (28*s+3) r := by
  unfold spatialWindow6 at E
  cases L : completeProducer ⟨3,low (denseTerms a) (lo-1)::base⟩ with
  | none => simp [L] at E
  | some p =>
    cases R : spatialInside6 a base lo s with
    | none => simp [L,R] at E
    | some result =>
      have T := spatialInside6_checked a base lo s W result R
      cases result with
      | inl xs =>
        have J : Sum.inl xs=r := by simpa [L,R] using E
        subst r
        exact restrict_integer (fun u U=>List.mem_cons_of_mem _ U) T
      | inr q =>
        have J : Sum.inr (.split (denseTerms a) (lo-1) p q)=r := by simpa [L,R] using E
        subst r
        obtain ⟨A,B,C,D⟩ := T
        have PL := completeProducer_sound _ (addScopedRow W _ (dense_scope a)) p L
        have PR : checkNumbered ⟨3,high (denseTerms a) (lo-1)::base⟩ q=true := A
        obtain ⟨u,rfl⟩ := producer_is_close _ _ L
        refine ⟨checked_split a base (lo-1) W _ q PL PR,by simp [purePlanarTree,B],?_,?_⟩
        · simp only [proofShape,Shape.leaves]; omega
        · simp only [proofShape,Shape.nodes]; omega

theorem spatialInside6_total (a : Fin 3→ℤ) (P : divisor a=1) (base : List Row)
    (lo : ℤ) (s : ℕ) (W : wellScoped 3 base) (G : BoundedRelaxation ⟨3,base⟩)
    (R : ¬RationalFeasible (windowEnd a base lo s)) :
    ∃ r,spatialInside6 a base lo s=some r := by
  induction s generalizing base lo with
  | zero =>
    obtain ⟨p,Q⟩ := (completeProducer_exact ⟨3,before a lo::base⟩
      (addScopedRow W _ (before_scope a lo))).mpr R
    exact ⟨.inr p,by simp [spatialInside6,Q]⟩
  | succ s ih =>
    obtain ⟨result,E⟩ := spatialSlice6_total a P lo base W G
    cases result with
    | inl xs => exact ⟨.inl xs,by simp [spatialInside6,E]⟩
    | inr p =>
      have S : wellScoped 3 (before a lo::base) := addScopedRow W _ (before_scope a lo)
      have T : BoundedRelaxation (⟨3,before a lo::base⟩ : Numbered) :=
        BoundedRelaxation.push (A:=⟨3,base⟩) (B:=⟨3,before a lo::base⟩)
          rfl (fun u U=>List.mem_cons_of_mem _ U) G
      obtain ⟨res,F⟩ := ih _ _ S T R
      cases res with
      | inl xs => exact ⟨.inl xs,by simp [spatialInside6,E,F]⟩
      | inr q => exact ⟨.inr (.split (denseTerms a) lo p q),by simp [spatialInside6,E,F]⟩

theorem spatialWindow6_total (a : Fin 3→ℤ) (P : divisor a=1) (base : List Row)
    (lo : ℤ) (s : ℕ) (W : wellScoped 3 base) (G : BoundedRelaxation ⟨3,base⟩)
    (L : ¬RationalFeasible (low (denseTerms a) (lo-1)::base))
    (R : ¬RationalFeasible (windowEnd a base lo s)) :
    ∃ r,spatialWindow6 a base lo s=some r := by
  obtain ⟨p,E⟩ := (completeProducer_exact ⟨3,low (denseTerms a) (lo-1)::base⟩
    (addScopedRow W _ (dense_scope a))).mpr L
  obtain ⟨result,F⟩ := spatialInside6_total a P base lo s W G R
  cases result with
  | inl xs => exact ⟨.inl xs,by simp [spatialWindow6,E,F]⟩
  | inr q => exact ⟨.inr (.split (denseTerms a) (lo-1) p q),by simp [spatialWindow6,E,F]⟩

/-- An exact supplied direction, with an explicit runtime branch cap.
    Failure to meet the cap does not establish infeasibility. -/
def solveSpatial6 (a : Fin 3→ℤ) (cap : ℕ) (base : List Row) : Option Planar.Answer :=
  if scopeCheck 3 base && decide (divisor a=1) then
    let B := normalBand base a
    if B.empty then (completeProducer ⟨3,base⟩).map .inr
    else match B.finiteLevels with
      | some (lo,hi) =>
        let n := windowCount lo hi
        if n≤cap then spatialWindow6 a base lo n else none
      | none => none
  else none

theorem solveSpatial6_checked (a : Fin 3→ℤ) (cap : ℕ) (base : List Row)
    (r : Planar.Answer) (H : solveSpatial6 a cap base=some r) :
    SliceOkay ⟨3,base⟩ (14*cap+2) (28*cap+3) r := by
  unfold solveSpatial6 at H
  split at H
  · rename_i GS
    simp only [Bool.and_eq_true] at GS
    have W := (scoped_exact _ _).mp GS.1
    dsimp only at H
    split at H
    · obtain ⟨p,E,rfl⟩ := Option.map_eq_some_iff.mp H
      have Q := completeProducer_sound ⟨3,base⟩ W p E
      obtain ⟨u,rfl⟩ := producer_is_close _ _ E
      refine ⟨Q,rfl,?_,?_⟩ <;> simp only [proofShape,Shape.leaves,Shape.nodes] <;> omega
    · split at H
      · split at H
        · rename_i S
          have P := spatialWindow6_checked _ _ _ _ W _ H
          cases r with
          | inl xs => exact P
          | inr p =>
            obtain ⟨V,U,L,N⟩ := P
            exact ⟨V,U,by omega,by omega⟩
        · contradiction
      · contradiction
  · contradiction

theorem solveSpatial6_total (a : Fin 3→ℤ) (cap : ℕ) (base : List Row)
    (W : wellScoped 3 base) (P : divisor a=1) (G : BoundedRelaxation ⟨3,base⟩)
    (D : (normalBand base a).empty=true ∨
      ∃ lo hi,(normalBand base a).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤cap) :
    ∃ r,solveSpatial6 a cap base=some r ∧ SliceOkay ⟨3,base⟩ (14*cap+2) (28*cap+3) r := by
  by_cases E : (normalBand base a).empty=true
  · have F : ¬RationalFeasible base := fun H=> by simp [normalBand_nonempty a base W H] at E
    obtain ⟨p,R⟩ := (completeProducer_exact ⟨3,base⟩ W).mpr F
    have A : solveSpatial6 a cap base=some (.inr p) := by
      simp [solveSpatial6,(scoped_exact _ _).mpr W,P,E,R]
    exact ⟨_,A,solveSpatial6_checked a cap base _ A⟩
  · have F := Bool.eq_false_iff.mpr E
    obtain ⟨lo,hi,Y,C⟩ := D.resolve_left E
    have Z := (normalBand base a).gap_count lo hi Y F
    obtain ⟨L,R⟩ := band_tails a base lo hi W (by omega) Y
    obtain ⟨r,A⟩ := spatialWindow6_total a P base lo _ W G L R
    have T : solveSpatial6 a cap base=some r := by
      simp [solveSpatial6,(scoped_exact _ _).mpr W,P,F,Y,C,A]
    exact ⟨r,T,solveSpatial6_checked a cap base _ T⟩

#print axioms solveSpatial6_checked
#print axioms solveSpatial6_total
end BurningVerified.Symbolic.Refute.Transport
