import ThinRawExact

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList HistoryIO
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c (dim G)}

theorem runTail_conserves_free (D : Payload C) (H : PayloadOK G (m:=m) D)
    (HC : C∈choices G) (T : C.cut<dim G) {groups : List (List (Fin m))}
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
  have E : ((List.ofFn (fun i => Compact.toRadii m (B i))).flatten.map Fin.val) = (List.ofFn B).flatten := by
    rw [List.map_flatten,List.map_ofFn]
    apply congrArg List.flatten
    congr 1
    funext i
    exact Compact.toRadii_values m (B i) (Each i)
  rw [E]
  exact P


theorem Plan.tail_conserves {P : GraphInput} (R : Plan P) (T : R.C.cut<dim P.net) :
    ((R.groups.drop R.C.cut).flatten.map Fin.val).Perm
      (BurningOrdinary.stream (holes P.net R.D R.check) ∅ 0 P.m) := by
  apply runTail_conserves_free P.net R.D R.check R.pos T
  have A := R.run
  rwa [fullGroups,if_neg (Nat.ne_of_lt T)] at A

#print axioms runTail_conserves_free
#print axioms Plan.tail_conserves
end BurningVerified.Symbolic.Thin
