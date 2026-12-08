import ProfileGuards
import AffineGraphBridge

namespace BurningVerified.CapacityList

/-- A bounded family of symbolic split points: once one of the c+1
    possible prefix lengths is chosen, all slot counts are constants
    determined by the known parameter bounds. -/
theorem affine_split_iff {m} (S : RSet m) (ds : List ℕ) :
    let es := orderedDemands ds
    let P := verifiedPolicy (ds.length-1)
    Fit S ds ↔
      ∃ k, ProfileTests P S.card es k ∧
        ∃ xss : AffineGroups, AffineChecks m es ((P.headCaps S.card k).map (min m)) xss ∧
          LinearGlobal S (radii xss) ∧ ((es.drop k).sum:ℤ) + (mass S:ℤ) + charged xss ≤ m^2 := by
  let es := orderedDemands ds
  let P := verifiedPolicy (ds.length-1)
  have E := Corridors.affineFeasible_iff S ds
  constructor
  · intro F
    obtain ⟨xss,A,G,B⟩ := E.mp F
    let k := (P.schedule S.card es).length
    have T : ProfileTests P S.card es k :=
      (profile_tests_iff P S.card es k).mp (profile_exists P S.card es)
    have H := (schedule_iff_guards P S.card es k).mpr T
    have W : clipped S ds = (P.headCaps S.card k).map (min m) := congrArg (List.map (min m)) H
    change AffineChecks m es (clipped S ds) xss at A
    change ((es.drop (clipped S ds).length).sum:ℤ) + (mass S:ℤ) + charged xss ≤ m^2 at B
    rw [W] at A B
    simp only [List.length_map,Policy.headCaps_length] at B
    exact ⟨k,T,xss,A,G,B⟩
  · rintro ⟨k,T,xss,A,G,B⟩
    have H := (schedule_iff_guards P S.card es k).mpr T
    have W : clipped S ds = (P.headCaps S.card k).map (min m) := congrArg (List.map (min m)) H
    apply E.mpr
    refine ⟨xss,?_,G,?_⟩
    · rw [W]
      exact A
    · rw [W,List.length_map,Policy.headCaps_length]
      exact B

#print axioms affine_split_iff
end BurningVerified.CapacityList
