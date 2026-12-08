import SpatialLLLProposer
import SharpSpatial
set_option maxHeartbeats 3300000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def fastSpatial (fuel : ℕ) (base : List Row) (k : ℕ) : Option (Fin 3→ℤ) :=
  match tryNative3 fuel base with
  | none => findSpatial base k
  | some a =>
    let ps := vertices (base.map rowData)
    if spatialWidth ps (rat3 a)<(k:ℚ) then some (primitiveNormal (vector3 a))
    else none

theorem width_hasShort_iff (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base) (a : Fin 3→ℤ) (k : ℕ) :
    spatialWidth (vertices (base.map rowData)) (castQ a)<(k:ℚ) ↔ HasShort base a k := by
  obtain ⟨l,u,L,U,J,E⟩ := spatialWidth_band base W B F a
  rw [E]
  constructor
  · exact fun H=>⟨l,u,L,U,J,H⟩
  · rintro ⟨l',u',L',U',_,H⟩
    have E1 := Option.some.inj (L.symm.trans L')
    have E2 := Option.some.inj (U.symm.trans U')
    simpa only [← E1,← E2] using H

theorem width_to_narrow (ps : List Q3) (a : Q3) (k : ℚ) (W : spatialWidth ps a<k) :
    Narrow (differences ps) k a := by
  intro d D
  obtain ⟨p,P,Q'⟩ := List.mem_flatMap.mp D
  obtain ⟨q,Q,rfl⟩ := List.mem_map.mp Q'
  rw [dot_comm (subQ p q),dot_sub]
  exact (spatialWidth_difference ps _ _ _ P Q).trans_lt W

theorem fastSpatial_sound (fuel : ℕ) (base : List Row) (k : ℕ)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base)
    (a : Fin 3→ℤ) (H : fastSpatial fuel base k=some a) : divisor a=1 ∧ HasShort base a k := by
  unfold fastSpatial at H
  cases E : tryNative3 fuel base with
  | none => exact findSpatial_sound base W B F k a (by simpa [E] using H)
  | some z =>
    rw [E] at H
    change (if spatialWidth (vertices (base.map rowData)) (rat3 z)<(k:ℚ)
      then some (primitiveNormal (vector3 z)) else none)=some a at H
    split at H
    · rename_i L
      have J := Option.some.inj H
      rw [← J]
      have Z := (tryNative3_exact fuel base W B z E).1
      have A : ∃ i, vector3 z i≠0 := (castQ_nz _).mp (by
        rw [cast_vector3]
        exact fun P=>Z (rat3_zero_reflect z P))
      have B' : Narrow (spatialDirs base) (k:ℚ) (castQ (vector3 z)) := by
        rw [cast_vector3]
        exact width_to_narrow _ _ _ L
      exact ⟨primitiveNormal_primitive _ A,(vertices_exact_width base W B F _ _).mp
        (normalize_narrow _ _ _ A B')⟩
    · contradiction

theorem fastSpatial_exact (fuel : ℕ) (base : List Row) (k : ℕ) (K : 0<k)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base) :
    (∃ a,fastSpatial fuel base k=some a) ↔ ∃ a,divisor a=1 ∧ HasShort base a k := by
  constructor
  · rintro ⟨a,A⟩
    exact ⟨a,fastSpatial_sound fuel base k W B F a A⟩
  · rintro ⟨a,A,H⟩
    unfold fastSpatial
    cases E : tryNative3 fuel base with
    | none => exact (findSpatial_exact base W B F k K).mpr ⟨a,A,H⟩
    | some z =>
      let b := triple3 a
      have Bn : b≠(0,0,0) := by
        intro Q
        have S : a=(fun _=>0) := (triple3_inverse a).symm.trans (by rw [show triple3 a=(0,0,0) from Q]; funext i; fin_cases i <;> rfl)
        rw [S] at A
        exact absurd A (by decide)
      have L := (tryNative3_exact fuel base W B z E).2 b Bn
      have T : rat3 b=castQ a := by rw [← cast_vector3,triple3_inverse]
      rw [T] at L
      have P := L.trans_lt ((width_hasShort_iff base W B F a k).mpr H)
      exact ⟨primitiveNormal (vector3 z),if_pos P⟩

theorem normal_width_le (ps : List Q3) (a : Fin 3→ℤ) (A : ∃ i,a i≠0) :
    spatialWidth ps (castQ (primitiveNormal a))≤spatialWidth ps (castQ a) := by
  by_cases E : ps=[]
  · simp [spatialWidth,Planar.spread,E]
  · obtain ⟨p,P,q,Q,J⟩ := spatialWidth_attained ps _ E
    have H := (abs_le.mp (spatialWidth_difference ps (castQ a) q p Q P)).2
    have scaled (x : Q3) : dotQ (castQ a) x=(divisor a:ℚ)*dotQ (castQ (primitiveNormal a)) x := by
      rw [dot_comm,divide_dot,dot_comm x]
    rw [scaled q,scaled p,← mul_sub,← J] at H
    have D : (1:ℚ)≤divisor a := by exact_mod_cast divisor_pos_of_nonzero a A
    have T := mul_le_mul_of_nonneg_right D (spatialWidth_nonneg ps (castQ (primitiveNormal a)))
    rw [one_mul] at T
    exact T.trans H

theorem nativeNormalized_exact (fuel : ℕ) (base : List Row)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩) (z : Z3)
    (Z : tryNative3 fuel base=some z) :
    let ps := vertices (base.map rowData)
    let a := primitiveNormal (vector3 z)
    divisor a=1 ∧ ∀ b : Fin 3→ℤ,(∃ i,b i≠0) →
      spatialWidth ps (castQ a)≤spatialWidth ps (castQ b) := by
  let ps := vertices (base.map rowData)
  obtain ⟨N,C⟩ := tryNative3_exact fuel base W B z Z
  have U : ∃ i,vector3 z i≠0 := (castQ_nz _).mp (by
    rw [cast_vector3]
    exact fun X=>N (rat3_zero_reflect z X))
  refine ⟨primitiveNormal_primitive _ U,?_⟩
  intro b K
  have E : rat3 (triple3 b)=castQ b := by rw [← cast_vector3,triple3_inverse]
  have Y : triple3 b≠(0,0,0) := fun X=>((castQ_nz b).mpr K) (E.symm.trans (by rw [X]; rfl))
  have H := C (triple3 b) Y
  rw [E,← cast_vector3] at H
  exact (normal_width_le ps _ U).trans H

/-- The threshold-only path may return the first proposed column as soon as
    the *actual* vertex width verifies the threshold. An unsuccessful
    suggestion still requires the exact decision below. -/
def firstNarrow (fuel : ℕ) (base : List Row) (k : ℕ) : Option (Fin 3→ℤ) := do
  let ps := vertices (base.map rowData)
  let U ← lllPropose (bestTet ps) fuel false identity3
  if decide (U.u≠(0,0,0)) && decide (spatialWidth ps (rat3 U.u)<(k:ℚ)) then
    some (primitiveNormal (vector3 U.u))
  else none

theorem firstNarrow_sound (fuel : ℕ) (base : List Row) (k : ℕ)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base)
    (a : Fin 3→ℤ) (H : firstNarrow fuel base k=some a) : divisor a=1 ∧ HasShort base a k := by
  unfold firstNarrow at H
  dsimp only at H
  obtain ⟨U,_,Q⟩ := Option.bind_eq_some_iff.mp H
  split at Q
  · rename_i V
    simp only [Bool.and_eq_true,decide_eq_true_eq] at V
    have J := Option.some.inj Q
    rw [← J]
    have A : ∃ i, vector3 U.u i≠0 := (castQ_nz _).mp (by
      rw [cast_vector3]
      exact fun P=>V.1 (rat3_zero_reflect _ P))
    have B' : Narrow (spatialDirs base) (k:ℚ) (castQ (vector3 U.u)) := by
      rw [cast_vector3]
      exact width_to_narrow _ _ _ V.2
    exact ⟨primitiveNormal_primitive _ A,
      (vertices_exact_width base W B F _ _).mp (normalize_narrow _ _ _ A B')⟩
  · contradiction

def fasterSpatial (fuel : ℕ) (base : List Row) (k : ℕ) : Option (Fin 3→ℤ) :=
  (firstNarrow fuel base k).orElse (fun _=>fastSpatial fuel base k)

theorem fasterSpatial_sound (fuel : ℕ) (base : List Row) (k : ℕ)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base)
    (a : Fin 3→ℤ) (H : fasterSpatial fuel base k=some a) : divisor a=1 ∧ HasShort base a k := by
  cases E : firstNarrow fuel base k with
  | none => exact fastSpatial_sound fuel base k W B F a (by simpa [fasterSpatial,E] using H)
  | some z =>
    have K : z=a := by simpa [fasterSpatial,E] using H
    subst a
    exact firstNarrow_sound fuel base k W B F z E

theorem fasterSpatial_exact (fuel : ℕ) (base : List Row) (k : ℕ) (K : 0<k)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base) :
    (∃ a,fasterSpatial fuel base k=some a) ↔ ∃ a,divisor a=1 ∧ HasShort base a k := by
  constructor
  · rintro ⟨a,A⟩
    exact ⟨a,fasterSpatial_sound fuel base k W B F a A⟩
  · intro D
    cases E : firstNarrow fuel base k with
    | none =>
      obtain ⟨a,A⟩ := (fastSpatial_exact fuel base k K W B F).mpr D
      exact ⟨a,by simp [fasterSpatial,E,A]⟩
    | some a => exact ⟨a,by simp [fasterSpatial,E]⟩

#print axioms fasterSpatial_exact
#print axioms nativeNormalized_exact
#print axioms fastSpatial_exact
end BurningVerified.Symbolic.Refute.Spatial
