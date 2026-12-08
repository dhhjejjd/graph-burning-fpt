import LinearSlotClauses
import MinimumPolicy

namespace BurningVerified.Corridors
open CapacityList
open scoped BigOperators

def affineFeasible {m} (S : RSet m) (ds : List ℕ) : Prop :=
  let es := orderedDemands ds
  let caps := clipped S ds
  ∃ xss : AffineGroups, AffineChecks m es caps xss ∧
    LinearGlobal S (radii xss) ∧
    ((es.drop caps.length).sum:ℤ) + (mass S:ℤ) + charged xss ≤ m^2

theorem affineFeasible_iff {m} (S : RSet m) (ds : List ℕ) :
    Fit S ds ↔ affineFeasible S ds := by
  simp only [affineFeasible,linear_global_iff]
  exact affine_capacity_iff S ds

variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c))

def specialGood (B : Fin m → G.Home) (S : Finset (Fin m)) : Prop :=
  S.card≤h ∧ (∀ a, G.InBalls B S (.inl a)) ∧
    (∀ s∈G.specialSources B S, ∃ a, Ball G.Edge s.r s.home.loc (.inl a))

noncomputable def demands (B : Fin m → G.Home) (S : Finset (Fin m)) : List ℕ :=
  List.ofFn (fun e : Fin c => G.gapLength m (G.specialSources B S) [] e)

/-- Equivalence for fixed numerical geometry: the large suffix has
    no radius variables, and all small radius rows are affine clauses. -/
theorem fixed_geometry_affine_iff (B : Fin m → G.Home) (S : Finset (Fin m)) :
    (∃ O, G.GeometricForm B S O) ↔
      G.specialGood B S ∧ affineFeasible S (G.demands B S) := by
  let d := fun e : Fin c => G.gapLength m (G.specialSources B S) [] e
  have P := indexed_fit_iff S d
  constructor
  · rintro ⟨O,H⟩
    refine ⟨⟨H.small,H.marks,H.contact⟩,?_⟩
    exact (affineFeasible_iff S _).mp (P.mpr ⟨O,H.avoids,H.separate,H.enough⟩)
  · rintro ⟨⟨small,marks,contact⟩,H⟩
    obtain ⟨O,avoid,sep,enough⟩ := P.mp ((affineFeasible_iff S _).mpr H)
    exact ⟨O,⟨small,marks,contact,avoid,sep,enough⟩⟩

theorem corridor_burning_affine_iff (default : G.Vertex) :
    (∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v) ↔
    ∃ (B : Fin m → G.Home) (S : Finset (Fin m)),
      G.specialGood B S ∧ affineFeasible S (G.demands B S) := by
  rw [G.geometric_normal_form_iff default]
  constructor
  · rintro ⟨B,S,O,H⟩
    exact ⟨B,S,(G.fixed_geometry_affine_iff B S).mp ⟨O,H⟩⟩
  · rintro ⟨B,S,H⟩
    obtain ⟨O,F⟩ := (G.fixed_geometry_affine_iff B S).mpr H
    exact ⟨B,S,O,F⟩

theorem demands_length (B : Fin m → G.Home) (S : Finset (Fin m)) :
    (G.demands B S).length = c := List.length_ofFn

/-- Two integer variables per row; the bound is independent of m and the
    actual numerical residual lengths. -/
theorem affine_geometry_slots (B : Fin m → G.Home) (S : Finset (Fin m))
    (good : G.specialGood B S) {xs : AffineGroups}
    (tests : AffineChecks m (orderedDemands (G.demands B S)) (clipped S (G.demands B S)) xs) :
    2*xs.flatten.length ≤ 2*uniformSlots h c := by
  have H := uniform_slot_bound h good.1 tests
  rw [G.demands_length] at H
  omega

theorem affine_geometry_slots_sharper (B : Fin m → G.Home) (S : Finset (Fin m))
    (good : G.specialGood B S) {xs : AffineGroups}
    (tests : AffineChecks m (orderedDemands (G.demands B S)) (clipped S (G.demands B S)) xs) :
    2*xs.flatten.length ≤ 2*(verifiedPolicy (c-1)).slotBound h c := by
  have T := (affine_slot_bound S (G.demands B S) tests).trans
    (verified_slotBound_mono ((G.demands B S).length-1) (G.demands B S).length good.1)
  rw [G.demands_length] at T
  omega

#print axioms fixed_geometry_affine_iff
#print axioms corridor_burning_affine_iff
#print axioms affine_geometry_slots
#print axioms affine_geometry_slots_sharper
end BurningVerified.Corridors
