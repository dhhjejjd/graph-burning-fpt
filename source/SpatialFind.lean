import DualSearch
set_option maxHeartbeats 4800000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

theorem divide_dot (a : Fin 3→ℤ) (d : Q3) :
    dotQ d (castQ a)=(divisor a:ℚ)*dotQ d (castQ (primitiveNormal a)) := by
  have E (i : Fin 3) : (a i:ℚ)=(divisor a:ℚ)*(primitiveNormal a i:ℚ) := by
    have V : a i=(divisor a:ℤ)*primitiveNormal a i := by
      simpa only [form_basis] using divide_form a (Pi.single i 1)
    exact_mod_cast V
  unfold dotQ castQ
  rw [E 0,E 1,E 2]
  ring

theorem normalize_narrow (ds : List Q3) (k : ℚ) (a : Fin 3→ℤ)
    (A : ∃ i,a i≠0) (N : Narrow ds k (castQ a)) :
    Narrow ds k (castQ (primitiveNormal a)) := by
  have P : 0<divisor a := divisor_pos_of_nonzero _ A
  have D : (1:ℚ)≤divisor a := by exact_mod_cast P
  intro d M
  have E := N d M
  rw [divide_dot,abs_mul,abs_of_nonneg (by positivity : (0:ℚ)≤divisor a)] at E
  exact lt_of_le_of_lt (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right D
      (abs_nonneg (dotQ d (castQ (primitiveNormal a))))) E

def spatialDirs (base : List Row) : List Q3 := differences (vertices (base.map rowData))

def findSpatial (base : List Row) (k : ℕ) : Option (Fin 3→ℤ) :=
  (findNarrow (spatialDirs base) k).map primitiveNormal

def HasShort (base : List Row) (a : Fin 3→ℤ) (k : ℕ) : Prop :=
  ∃ l u, (normalBand base a).lower=some l ∧
    (normalBand base a).upper=some u ∧ l≤u ∧ u-l<(k:ℚ)

theorem findSpatial_sound (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base) (k : ℕ)
    (a : Fin 3→ℤ) (E : findSpatial base k=some a) : divisor a=1 ∧ HasShort base a k := by
  obtain ⟨b,D,E'⟩ := Option.map_eq_some_iff.mp E
  subst a
  obtain ⟨X,N⟩ := findNarrow_sound _ k b D
  exact ⟨primitiveNormal_primitive _ X,(vertices_exact_width base W B F _ _).mp
    (normalize_narrow _ _ _ X N)⟩

theorem findSpatial_complete (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base) (k : ℕ)
    (K : 0<k) (a : Fin 3→ℤ) (A : ∃ i,a i≠0) (H : HasShort base a k) :
    ∃ c,findSpatial base k=some c := by
  obtain ⟨c,C⟩ := findNarrow_complete (spatialDirs base) k K a A
    ((vertices_exact_width base W B F a _).mpr H)
  exact ⟨primitiveNormal c,by simp [findSpatial,C]⟩

theorem findSpatial_exact (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base) (k : ℕ) (K : 0<k) :
    (∃ c,findSpatial base k=some c) ↔ ∃ a,divisor a=1 ∧ HasShort base a k := by
  constructor
  · rintro ⟨c,E⟩
    exact ⟨c,findSpatial_sound base W B F k c E⟩
  · rintro ⟨a,A,H⟩
    have N : ∃ i,a i≠0 := by
      by_contra Z
      push Not at Z
      have E : a=(fun _=>0) := funext Z
      rw [E] at A
      exact absurd A (by decide)
    exact findSpatial_complete base W B F k K a N H

def solveByWidth (k : ℕ) (base : List Row) : Option Planar.Answer :=
  if scopeCheck 3 base then
    match completeProducer ⟨3,base⟩ with
    | some p => some (.inr p)
    | none => (findSpatial base k).bind fun a=>solveSpatial a k base
  else none

theorem solveByWidth_checked (k : ℕ) (base : List Row) (r : Planar.Answer)
    (H : solveByWidth k base=some r) :
    SliceOkay ⟨3,base⟩ (30*k+2) (60*k+3) r := by
  unfold solveByWidth at H
  split at H
  · rename_i S
    cases E : completeProducer ⟨3,base⟩ with
    | none =>
      rw [E] at H
      obtain ⟨a,_,A⟩ := Option.bind_eq_some_iff.mp H
      exact solveSpatial_checked a k base r A
    | some p =>
      have J : Sum.inr p=r := by simpa [E] using H
      subst r
      have V := completeProducer_sound ⟨3,base⟩ ((scoped_exact _ _).mp S) p E
      obtain ⟨u,rfl⟩ := producer_is_close _ _ E
      refine ⟨V,rfl,?_,?_⟩ <;> simp only [proofShape,Shape.nodes,Shape.leaves] <;> omega
  · contradiction

theorem solveByWidth_total (k : ℕ) (base : List Row)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩)
    (H : ¬RationalFeasible base ∨ 0<k ∧ ∃ a,divisor a=1 ∧ HasShort base a k) :
    ∃ r,solveByWidth k base=some r ∧ SliceOkay ⟨3,base⟩ (30*k+2) (60*k+3) r := by
  let A : Numbered := ⟨3,base⟩
  cases E : completeProducer A with
  | some p =>
    have J : solveByWidth k base=some (.inr p) := by
      simp [solveByWidth,(scoped_exact _ _).mpr W,show completeProducer ⟨3,base⟩=some p from E]
    exact ⟨_,J,solveByWidth_checked _ _ _ J⟩
  | none =>
    have F : RationalFeasible base := by
      by_contra D
      obtain ⟨p,P⟩ := (completeProducer_exact A W).mpr D
      simp [E] at P
    obtain ⟨K,H'⟩ := H.resolve_left (not_not_intro F)
    obtain ⟨a,X⟩ := (findSpatial_exact base W B F k K).mpr H'
    obtain ⟨Prim,l,u,L,U,T,S⟩ := findSpatial_sound base W B F k a X
    have V : (normalBand base a).finiteLevels=some (ceilR l,u.floor) :=
      ((normalBand base a).finiteLevels_spec _ _).mpr ⟨l,u,L,U,rfl,rfl⟩
    obtain ⟨r,R,Rok⟩ := solveSpatial_total a k base W Prim B
      (.inr ⟨_,_,V,levels_lt_width l u T k S⟩)
    exact ⟨r,by simp [solveByWidth,(scoped_exact _ _).mpr W,
      show completeProducer ⟨3,base⟩=none from E,X,R],Rok⟩

theorem solveByWidth_refutation (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (J : ¬∃ xs,Symbolic.check ⟨3,base⟩ xs=true)
    (H : ¬RationalFeasible base ∨ ∃ a,divisor a=1 ∧ HasShort base a 4) :
    ∃ p,solveByWidth 4 base=some (.inr p) ∧ checkNumbered ⟨3,base⟩ p=true ∧
      Planar.purePlanarTree p=true ∧ (proofShape p).leaves≤122 ∧ (proofShape p).nodes≤243 := by
  obtain ⟨r,R,V⟩ := solveByWidth_total 4 base W B (H.imp_right (fun K=>⟨by decide,K⟩))
  cases r with
  | inl xs => exact (J ⟨xs,V⟩).elim
  | inr p => exact ⟨p,R,V⟩

#print axioms findSpatial_exact
#print axioms solveByWidth_refutation
end BurningVerified.Symbolic.Refute.Spatial
