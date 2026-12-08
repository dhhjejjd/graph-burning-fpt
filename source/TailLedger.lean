import TailRecovery

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c}

/-- Equality of the actual chosen small rows, not merely existence of a new
    assignment that happens to have the same demand totals. -/
theorem runTail_keeps_small (D : Payload C) (H : D.valid G m) {groups : List (List (Fin m))}
    (Run : runTail G D H=some groups) :
    groups.take C.cut=decodedGroups m D := by
  unfold runTail at Run
  cases E : BurningPartition.oddRun (holes G D H) m (tailN C) (tailExponent C) (suffixDemand D) with
  | none => simp [E] at Run
  | some out =>
    rw [E] at Run
    obtain rfl := Option.some.inj Run
    exact List.take_left' (decoded_group_len G D H)

/-- No real, unreserved radius is lost, including surplus radii that the
    last corridor can choose not to ignite during legal replay. -/
theorem runTail_conserves_free (D : Payload C) (H : D.valid G m)
    (HC : C∈choices h c) (T : C.cut<c) {groups : List (List (Fin m))}
    (Run : runTail G D H=some groups) :
    ((groups.drop C.cut).flatten.map Fin.val).Perm
      (BurningOrdinary.stream (holes G D H) ∅ 0 m) := by
  obtain ⟨B,A,P,_,_⟩ := BurningPartition.oddRun_ok (holes G D H) m (tailN C)
    (tailExponent C) (suffixDemand D) (holes_in_range G D H)
    (tail_exponent_ok G D H T) (tail_demand_ok G D H HC T) (tail_budget_ok G D H HC T)
  unfold runTail at Run
  rw [A] at Run
  obtain rfl := Option.some.inj Run
  rw [List.drop_left' (decoded_group_len G D H)]
  have Each (i : Fin (tailN C+1)) (a : ℕ) (M : a∈B i) : a<m := by
    have I : a∈(List.ofFn B).flatten :=
      List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩) M
    have J := (BurningOrdinary.mem_stream (holes G D H) ∅ 0 m a).mp (P.mem_iff.mp I)
    simpa only [Nat.zero_add] using J.2.1
  have E : ((List.ofFn (fun i => toRadii m (B i))).flatten.map Fin.val) = (List.ofFn B).flatten := by
    rw [List.map_flatten,List.map_ofFn]
    apply congrArg List.flatten
    congr 1
    funext i
    exact toRadii_values m (B i) (Each i)
  rw [E]
  exact P

#print axioms runTail_keeps_small
#print axioms runTail_conserves_free
end BurningVerified.Symbolic.Compact
