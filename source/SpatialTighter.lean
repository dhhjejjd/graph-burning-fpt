import SpatialFlatness
import PlanarModels
set_option maxHeartbeats 3400000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

/-- The exact planar width-selection premise: all affine dimensions,
    including the empty rational relaxation, are represented. -/
def ThreeLevelPlanarSelection : Prop :=
  ∀ base : List Row, wellScoped 2 base → BoundedRelaxation ⟨2,base⟩ →
    (¬∃ xs,check ⟨2,base⟩ xs=true) →
    ∃ c : Fin 2→ℤ, divisor c=1 ∧ ((normalBand base c).empty=true ∨
      ∃ lo hi,(normalBand base c).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤3)

theorem plane_three_level_small (a : Fin 2→ℤ) (base : List Row) (W : wellScoped 2 base)
    (P : divisor a=1) (G : BoundedRelaxation ⟨2,base⟩) (N : ¬∃ xs,check ⟨2,base⟩ xs=true)
    (D : (normalBand base a).empty=true ∨ ∃ lo hi,
      (normalBand base a).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤3) :
    ∃ p, checkNumbered ⟨2,base⟩ p=true ∧ purePlanarTree p=true ∧
      (proofShape p).leaves≤8 ∧ (proofShape p).nodes≤15 := by
  by_cases E : (normalBand base a).empty=true
  · have Y : ¬RationalFeasible base := fun F=>by simp [normalBand_nonempty a base W F] at E
    obtain ⟨p,R⟩ := (completeProducer_exact ⟨2,base⟩ W).mpr Y
    have Q := completeProducer_sound ⟨2,base⟩ W p R
    obtain ⟨u,rfl⟩ := producer_is_close _ _ R
    exact ⟨_,Q,rfl,by simp [proofShape,Shape.leaves],by simp [proofShape,Shape.nodes]⟩
  · have F := Bool.eq_false_iff.mpr E
    obtain ⟨lo,hi,Y,C⟩ := D.resolve_left E
    have S := (normalBand base a).gap_count lo hi Y F
    obtain ⟨L,R⟩ := band_tails a base lo hi W (by omega) Y
    obtain ⟨p,H⟩ := planeWindow_total a P base lo _ W G N L R
    obtain ⟨A,B⟩ := planeWindow_shape a base lo _ p H
    exact ⟨p,planeWindow_checked _ _ _ _ W _ H,planeWindow_pure _ _ _ _ _ H,by omega,by omega⟩

theorem spatial_tight_slice (C : ThreeLevelPlanarSelection) (a : Fin 3→ℤ) (P : divisor a=1)
    (k : ℤ) (base : List Row) (W : wellScoped 3 base) (G : BoundedRelaxation ⟨3,base⟩)
    (N : ¬∃ xs,check ⟨3,base⟩ xs=true) :
    ∃ p,checkNumbered ⟨3,activeRows a k base⟩ p=true ∧ purePlanarTree p=true ∧
      (proofShape p).leaves≤8 ∧ (proofShape p).nodes≤15 := by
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
  obtain ⟨d,D,Q⟩ := C A.rows T B Z
  obtain ⟨p,K,H,L,M⟩ := plane_three_level_small d A.rows T D B Z Q
  obtain ⟨q,R⟩ := directSliceLift_total a P k base W p H K
  obtain ⟨V,Y,J,_,_⟩ := directSliceLift_checked a k base p q R
  exact ⟨q,V,Y,by simpa only [J] using L,by simpa only [J] using M⟩

theorem spatial_tight_inside (C : ThreeLevelPlanarSelection) (a : Fin 3→ℤ) (P : divisor a=1)
    (base : List Row) (lo : ℤ) (size : ℕ) (W : wellScoped 3 base) (G : BoundedRelaxation ⟨3,base⟩)
    (N : ¬∃ xs,check ⟨3,base⟩ xs=true)
    (H : ¬RationalFeasible (windowEnd a base lo size)) :
    ∃ p,checkNumbered ⟨3,before a lo::base⟩ p=true ∧ purePlanarTree p=true ∧
      (proofShape p).leaves≤8*size+1 ∧ (proofShape p).nodes≤16*size+1 := by
  induction size generalizing base lo with
  | zero =>
    have S := addScopedRow W _ (before_scope a lo)
    obtain ⟨p,P⟩ := (completeProducer_exact ⟨3,before a lo::base⟩ S).mpr H
    have Q := completeProducer_sound ⟨3,before a lo::base⟩ S p P
    obtain ⟨u,rfl⟩ := producer_is_close _ _ P
    exact ⟨_,Q,rfl,by simp [proofShape,Shape.leaves],by simp [proofShape,Shape.nodes]⟩
  | succ s ih =>
    have S : wellScoped 3 (before a lo::base) := addScopedRow W _ (before_scope a lo)
    have B : BoundedRelaxation (⟨3,before a lo::base⟩ : Numbered) :=
      BoundedRelaxation.push (A:=⟨3,base⟩) (B:=⟨3,before a lo::base⟩)
        rfl (fun r R=>List.mem_cons_of_mem _ R) G
    have D : ¬∃ xs,check ⟨3,before a lo::base⟩ xs=true :=
      fun ⟨xs,X⟩=>N ⟨xs,restrict_integer (fun r R=>List.mem_cons_of_mem _ R) X⟩
    obtain ⟨p,PL,PP,L1,L2⟩ := spatial_tight_slice C a P lo base W G N
    obtain ⟨q,QR,QP,R1,R2⟩ := ih _ _ S B D H
    rw [before_shift] at QR
    refine ⟨.split (denseTerms a) lo p q,checked_split a _ lo S p q PL QR,
      by simp [purePlanarTree,PP,QP],?_,?_⟩
    · simp only [proofShape,Shape.leaves]; omega
    · simp only [proofShape,Shape.nodes]; omega

/-- With at most four outside levels and three available inside each
    planar slice, the existential bound drops to 34 leaves and 67 nodes.
    Both width selection premises are explicit. -/
theorem spatial_sixty_seven (C : ThreeLevelPlanarSelection) (a : Fin 3→ℤ) (base : List Row)
    (W : wellScoped 3 base) (P : divisor a=1) (G : BoundedRelaxation ⟨3,base⟩)
    (N : ¬∃ xs,check ⟨3,base⟩ xs=true)
    (D : (normalBand base a).empty=true ∨ ∃ lo hi,
      (normalBand base a).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤4) :
    ∃ p,checkNumbered ⟨3,base⟩ p=true ∧ purePlanarTree p=true ∧
      (proofShape p).leaves≤34 ∧ (proofShape p).nodes≤67 := by
  by_cases E : (normalBand base a).empty=true
  · have N : ¬RationalFeasible base := fun F=>by simp [normalBand_nonempty a base W F] at E
    obtain ⟨p,P⟩ := (completeProducer_exact ⟨3,base⟩ W).mpr N
    have Q := completeProducer_sound ⟨3,base⟩ W p P
    obtain ⟨u,rfl⟩ := producer_is_close _ _ P
    exact ⟨_,Q,rfl,by simp [proofShape,Shape.leaves],by simp [proofShape,Shape.nodes]⟩
  · have F := Bool.eq_false_iff.mpr E
    obtain ⟨lo,hi,Y,A⟩ := D.resolve_left E
    have V := (normalBand base a).gap_count lo hi Y F
    obtain ⟨L,R⟩ := band_tails a base lo hi W (by omega) Y
    obtain ⟨p,H⟩ := (completeProducer_exact ⟨3,low (denseTerms a) (lo-1)::base⟩
      (addScopedRow W _ (dense_scope a))).mpr L
    have PL := completeProducer_sound _ (addScopedRow W _ (dense_scope a)) p H
    obtain ⟨q,QR,QP,B,T⟩ := spatial_tight_inside C a P base lo _ W G N R
    obtain ⟨us,rfl⟩ := producer_is_close _ _ H
    refine ⟨.split (denseTerms a) (lo-1) (.close us) q,checked_split a _ (lo-1) W _ q PL QR,
      by simp [purePlanarTree,QP],?_,?_⟩
    · simp only [proofShape,Shape.leaves]; omega
    · simp only [proofShape,Shape.nodes]; omega

#print axioms spatial_sixty_seven
end BurningVerified.Symbolic.Refute.Transport
