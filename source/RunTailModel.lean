import TailRecovery
import CompactOdd
import RunGraphPlan

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList BurningOrdinary BurningOrdinary.Batch BurningPartition
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c}

def singletonRadii (xs : List (Fin m)) : List Run :=
  singletons (xs.map Fin.val)

theorem expand_singletonRadii (xs : List (Fin m)) :
    expandRuns (singletonRadii xs)=xs.map Fin.val :=
  expand_singletons _

theorem boundedFin_map (xs : List (Fin m)) : boundedFin m (xs.map Fin.val)=xs := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp [boundedFin,i.isLt,ih]

theorem singletonRadii_back (xs : List (Fin m)) :
    boundedFin m (expandRuns (singletonRadii xs))=xs := by
  rw [expand_singletonRadii,boundedFin_map]

theorem singletonRadii_in (xs : List (Fin m)) (q : ℕ)
    (A : q∈expandRuns (singletonRadii xs)) : q<m := by
  rw [expand_singletonRadii] at A
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp A
  exact i.isLt

def compressTail (D : Payload C) (H : D.valid G m) : Option (List (List Run)) :=
  (oddCompact (holes G D H) m (tailN C) (tailExponent C) (suffixDemand D)).map fun out =>
    (decodedGroups m D).map singletonRadii ++ List.ofFn out

def graphRunOwner (groups : List (List Run)) (order : List (Fin c)) (e : Fin c) : List Run :=
  (groups[order.idxOf e]?).getD []

theorem graphRunOwner_back (groups : List (List Run)) (order : List (Fin c)) (e : Fin c) :
    boundedFin m (expandRuns (graphRunOwner groups order e)) =
      groupOwner (groups.map (fun rs => boundedFin m (expandRuns rs))) order e := by
  simp only [graphRunOwner,groupOwner,List.getElem?_map]
  cases groups[order.idxOf e]? <;> rfl

theorem compressTail_exact (D : Payload C) (H : D.valid G m) :
    (compressTail G D H).map (List.map fun rs => boundedFin m (expandRuns rs)) = runTail G D H := by
  unfold compressTail runTail
  rw [← oddCompact_expand]
  cases Q : oddCompact (holes G D H) m (tailN C) (tailExponent C) (suffixDemand D) with
  | none => rfl
  | some O =>
    simp only [Option.map_some,List.map_append,List.map_map,singletonRadii_back,
      Function.comp_def,List.map_ofFn]
    rw [show (fun x : List (Fin m) => x)=id from rfl,List.map_id]
    rfl

theorem compressTail_ranges (D : Payload C) (H : D.valid G m) (HC : C∈choices h c)
    (T : C.cut<c) (groups : List (List Run)) (E : compressTail G D H=some groups) :
    ∀ rs∈groups,∀ q∈expandRuns rs,q<m := by
  let p := tailN C
  let n := tailExponent C
  let Z := holes G D H
  let d := suffixDemand D
  obtain ⟨B,Old,Perm,_,_⟩ := oddRun_ok Z m p n d (holes_in_range G D H)
    (tail_exponent_ok G D H T) (tail_demand_ok G D H HC T) (tail_budget_ok G D H HC T)
  have S := oddCompact_expand Z m p n d
  unfold compressTail at E
  change (oddCompact Z m p n d).map _=some groups at E
  cases F : oddCompact Z m p n d with
  | none => rw [F] at E; contradiction
  | some out =>
    rw [F] at E S
    have A := Option.some.inj E
    have V : expandGroups out=B := by
      rw [Old] at S
      exact Option.some.inj S
    subst groups
    intro rs R q Q
    rcases List.mem_append.mp R with R|R
    · obtain ⟨xs,_,rfl⟩ := List.mem_map.mp R
      exact singletonRadii_in xs q Q
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp R
      have J : q∈B i := by rw [← V]; exact Q
      have K : q∈(List.ofFn B).flatten :=
        List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩) J
      simpa only [Nat.zero_add] using ((mem_stream ..).mp (Perm.mem_iff.mp K)).2.1

/-- The empty-tail and nonempty-tail branches never enumerate [0,m). -/
def compressedOwner (D : Payload C) (H : D.valid G m) : Option (Fin c → List Run) :=
  if C.cut=c then some (fun e => singletonRadii (decodedOwner m D e))
  else (compressTail G D H).map (fun groups => graphRunOwner groups C.order)

theorem compressedOwner_ok (D : Payload C) (H : D.valid G m) (HC : C∈choices h c) :
    ∃ R, compressedOwner G D H=some R ∧
      (∀ e q,q∈expandRuns (R e) → q<m) ∧
      G.ListAssignment (decodedSources G D H) (fun e => boundedFin m (expandRuns (R e))) := by
  by_cases A : C.cut=c
  · refine ⟨fun e => singletonRadii (decodedOwner m D e),by simp [compressedOwner,A],?_,?_⟩
    · intro e q Q
      exact singletonRadii_in _ _ Q
    · simpa only [singletonRadii_back] using pureSmall_assignment G D H HC A
  · have T : C.cut<c := by have := (choice_valid HC).2.2; omega
    obtain ⟨old,Old,Val⟩ := tail_groups_ok G D H HC T
    have Exact := compressTail_exact G D H
    rw [Old] at Exact
    cases E : compressTail G D H with
    | none => rw [E] at Exact; contradiction
    | some rows =>
      rw [E] at Exact
      have Same : rows.map (fun rs => boundedFin m (expandRuns rs))=old := Option.some.inj Exact
      refine ⟨fun e => graphRunOwner rows C.order e,by simp [compressedOwner,A,E],?_,?_⟩
      · intro e q Q
        have F := compressTail_ranges G D H HC T rows E
        revert Q
        change q∈expandRuns ((rows[C.order.idxOf e]?).getD []) → q<m
        cases K : rows[C.order.idxOf e]? with
        | none => simp [expandRuns]
        | some rs => exact F rs (List.mem_of_getElem? K) q
      · simpa only [graphRunOwner_back,Same] using Val

theorem compressedOwner_valid (D : Payload C) (H : D.valid G m) (HC : C∈choices h c)
    (R : Fin c → List Run) (E : compressedOwner G D H=some R) :
    (∀ e q,q∈expandRuns (R e) → q<m) ∧
      G.ListAssignment (decodedSources G D H) (fun e => boundedFin m (expandRuns (R e))) := by
  obtain ⟨X,F,V⟩ := compressedOwner_ok G D H HC
  rw [E] at F
  obtain rfl := Option.some.inj F
  exact V

#print axioms compressTail_exact
#print axioms compressedOwner_ok
end BurningVerified.Symbolic.Compact
