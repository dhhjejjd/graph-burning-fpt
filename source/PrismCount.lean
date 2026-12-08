import PrismMatrix
set_option maxHeartbeats 2600000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

theorem prism_unit_multiplier (a : Fin 3→ℤ) (D : divisor a=1)
    (A : a 0=2*(a 1-a 0)) (B : a 1=3*(a 1-a 0)) (C : a 2=5*(a 1-a 0)) :
    a 1-a 0=1 ∨ a 1-a 0= -1 := by
  obtain ⟨x,X⟩ := (form_range_iff a 1).mpr (by simp [D])
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v:=2*x 0+3*x 1+5*x 2)
  calc
    _ = (2*(a 1-a 0))*x 0+(3*(a 1-a 0))*x 1+(5*(a 1-a 0))*x 2 := by ring
    _ = a 0*x 0+a 1*x 1+a 2*x 2 := by rw [← A,← B,← C]
    _ = 1 := by simpa [form,Fin.sum_univ_succ,add_assoc] using X

theorem prism_no_direction_level (b : ℕ) (K : 4≤b) (a : Fin 3→ℤ)
    (D : divisor a=1) (H : HasShort (prismRows b) a 4) (z : ℤ)
    (v : ℕ→ℚ) (V : System v (prismRows b)) :
    lin v (denseTerms a) ≠ (z:ℚ) := by
  have BK : (4:ℚ)≤b := by exact_mod_cast K
  obtain ⟨A,B,C⟩ := prism_short_only b BK a ((prism_width_equiv b K a).mp H)
  let β := a 1-a 0
  have E : β=1 ∨ β= -1 := prism_unit_multiplier a D A B C
  have Eq : lin v (denseTerms a)=(β:ℚ)*narrowForm (pack v) := by
    rw [lin_castQ]
    have A' : (a 0:ℚ)=2*(β:ℚ) := by exact_mod_cast A
    have B' : (a 1:ℚ)=3*(β:ℚ) := by exact_mod_cast B
    have C' : (a 2:ℚ)=5*(β:ℚ) := by exact_mod_cast C
    unfold dotQ castQ narrowForm
    rw [A',B',C']
    ring
  obtain ⟨I,J,_⟩ := prism_bounds (b:ℚ) (by linarith only [BK]) _
    ((prism_rows_exact b v).mp V)
  intro Z
  rw [Eq] at Z
  rcases E with E|E
  · rw [E] at Z
    norm_num at Z
    have L : (0:ℤ)<z := by exact_mod_cast (show (0:ℚ)<z by linarith only [I,Z])
    have U : z<(1:ℤ) := by exact_mod_cast (show (z:ℚ)<1 by linarith only [J,Z])
    omega
  · rw [E] at Z
    norm_num at Z
    have L : (-1:ℤ)<z := by exact_mod_cast (show (-1:ℚ)<z by linarith only [J,Z])
    have U : z<(0:ℤ) := by exact_mod_cast (show (z:ℚ)<0 by linarith only [I,Z])
    omega

theorem prism_exact_three_nodes (b : ℕ) (K : 4≤b) :
    ∃ p,solveByWidth 4 (prismRows b)=some (.inr p) ∧ checkNumbered ⟨3,prismRows b⟩ p=true ∧
      Planar.purePlanarTree p=true ∧ (proofShape p).nodes=3 := by
  let rs := prismRows b
  let A : Numbered := ⟨3,rs⟩
  have W : wellScoped 3 rs := prism_scope b
  have B : BoundedRelaxation A := prism_bounded b K
  have F : RationalFeasible rs := prism_rational_feasible b K
  obtain ⟨a,E,_⟩ := prism_find_works b K
  obtain ⟨P,H⟩ := findSpatial_sound rs W B F 4 a E
  have HH := H
  obtain ⟨l,u,L,U,_,_⟩ := H
  have Fe := normalBand_nonempty a rs W F
  have Levels : (normalBand rs a).finiteLevels=some (ceilR l,u.floor) :=
    ((normalBand rs a).finiteLevels_spec _ _).mpr ⟨l,u,L,U,rfl,rfl⟩
  have Gap : u.floor<ceilR l := by
    by_contra! D
    obtain ⟨v,V,Z⟩ := (directionBand_levels A _ W (dense_scope a) Fe _ _ _ Levels).mpr ⟨le_rfl,D⟩
    exact prism_no_direction_level b K a P HH _ v V Z
  have C0 : windowCount (ceilR l) u.floor=0 := by unfold windowCount; omega
  obtain ⟨r,R,Q⟩ := solveSpatial_total a 0 rs W P B (.inr ⟨_,_,Levels,by omega⟩)
  have U0 : solveSpatial a 4 rs=some r := by
    simpa [solveSpatial,(scoped_exact _ _).mpr W,P,Fe,Levels,C0] using R
  have Em : completeProducer A=none := by
    cases J : completeProducer A with
    | none => rfl
    | some p => exact (((completeProducer_exact A W).mp ⟨p,J⟩) F).elim
  have Fuse : solveByWidth 4 rs=some r := by
    simp [solveByWidth,(scoped_exact _ _).mpr W,show completeProducer ⟨3,rs⟩=none from Em,show findSpatial rs 4=some a from E,U0]
  cases r with
  | inl xs => exact (prism_checked_no_model b K ⟨xs,Q⟩).elim
  | inr p =>
    have V : spatialWindow a rs (ceilR l) 0=some (.inr p) := by
      simpa [solveSpatial,(scoped_exact _ _).mpr W,P,Fe,Levels,C0] using R
    unfold spatialWindow at V
    cases LP : completeProducer ⟨3,low (denseTerms a) (ceilR l-1)::rs⟩ with
    | none => simp [LP] at V
    | some left =>
      cases RP : completeProducer ⟨3,before a (ceilR l)::rs⟩ with
      | none => simp [LP,spatialInside,RP] at V
      | some right =>
        have Y : .split (denseTerms a) (ceilR l-1) left right=p := by
          simpa [LP,spatialInside,RP] using V
        subst p
        obtain ⟨xs,rfl⟩ := producer_is_close _ _ LP
        obtain ⟨ys,rfl⟩ := producer_is_close _ _ RP
        exact ⟨_,Fuse,Q.1,Q.2.1,rfl⟩

#print axioms prism_exact_three_nodes
end BurningVerified.Symbolic.Refute.Spatial
