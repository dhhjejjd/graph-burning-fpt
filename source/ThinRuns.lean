import ThinWire
import RunEndToEnd
import ThinConservation

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList BurningOrdinary BurningOrdinary.Batch BurningPartition
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c (dim G)}

def compressTail (D : Payload C) (H : PayloadOK G (m:=m) D) : Option (List (List Run)) :=
  (oddCompact (holes G D H) m (tailN C) (tailExponent C) (suffixDemand D)).map fun out =>
    (decodedGroups m D).map Compact.singletonRadii ++ List.ofFn out

theorem compressTail_exact (D : Payload C) (H : PayloadOK G (m:=m) D) :
    (compressTail G D H).map (List.map fun rs => boundedFin m (expandRuns rs)) = runTail G D H := by
  unfold compressTail runTail
  rw [← oddCompact_expand]
  cases Q : oddCompact (holes G D H) m (tailN C) (tailExponent C) (suffixDemand D) with
  | none => rfl
  | some O =>
    simp only [Option.map_some,List.map_append,List.map_map,Compact.singletonRadii_back,
      Function.comp_def,List.map_ofFn]
    rw [show (fun x : List (Fin m) => x)=id from rfl,List.map_id]
    rfl

theorem compressTail_ranges (D : Payload C) (H : PayloadOK G (m:=m) D) (HC : C∈choices G)
    (T : C.cut<dim G) (groups : List (List Run)) (E : compressTail G D H=some groups) :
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
      exact Compact.singletonRadii_in xs q Q
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp R
      have J : q∈B i := by rw [← V]; exact Q
      have K : q∈(List.ofFn B).flatten :=
        List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩) J
      simpa only [Nat.zero_add] using ((mem_stream ..).mp (Perm.mem_iff.mp K)).2.1

theorem decodedSources_unique_radii (D : Payload C) (V : PayloadOK G (m:=m) D) :
    ((decodedSources G D V).map Source.r).Nodup := by
  have I := (payload_intlayout G D V).2.2.2.1
  have inj : Function.Injective (fun i => (D.r i).toNat) := I
  have L : ((decodedSources G D V).map Source.r) =
      (List.finRange C.q).map (fun i => (D.r i).toNat) := by
    simp only [decodedSources,sources,List.map_map,Function.comp_def]
    rw [List.attach_map_val (l:=layout C.tag) (f:=fun b => b.r.eval (layoutVal (fun i => (D.x i).toNat) (fun i => (D.r i).toNat)))]
    simp [layout,List.ofFn_eq_map]
    intro i
    rfl
  rw [L]
  exact (List.nodup_finRange _).map inj

theorem compressTail_positive (D : Payload C) (V : PayloadOK G (m:=m) D) (rows : List (List Run))
    (E : compressTail G D V=some rows) : ∀ rs∈rows,∀ r∈rs,r.lo<r.hi := by
  unfold compressTail at E
  cases F : oddCompact (holes G D V) m (tailN C) (tailExponent C) (suffixDemand D) with
  | none => simp [F] at E
  | some out =>
    rw [F] at E
    obtain rfl := Option.some.inj E
    intro rs R
    rcases List.mem_append.mp R with R|R
    · obtain ⟨xs,_,rfl⟩ := List.mem_map.mp R
      exact Compact.singletonRadii_positive xs
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp R
      unfold oddCompact at F
      exact BurningPartition.CompactCheck.exactCompact_positive _ _ _ _ _ _ _ F i


/-- Neither branch materializes the unassigned interval [0,m). The small
    branch only converts the explicit input slots to singleton runs. -/
def compressGroups (D : Payload C) (H : PayloadOK G (m:=m) D) : Option (List (List Run)) :=
  if C.cut=dim G then some ((decodedGroups m D).map Compact.singletonRadii) else compressTail G D H

theorem compressGroups_exact (D : Payload C) (H : PayloadOK G (m:=m) D) :
    (compressGroups G D H).map (List.map fun rs => boundedFin m (expandRuns rs))=fullGroups G D H := by
  by_cases A : C.cut=dim G
  · simp [compressGroups,fullGroups,A,List.map_map,Function.comp_def,Compact.singletonRadii_back]
  · simp only [compressGroups,fullGroups,if_neg A,compressTail_exact]

theorem compressGroups_ranges (D : Payload C) (H : PayloadOK G (m:=m) D) (HC : C∈choices G)
    {groups : List (List Run)} (E : compressGroups G D H=some groups) :
    ∀ rs∈groups,∀ q∈expandRuns rs,q<m := by
  by_cases A : C.cut=dim G
  · simp only [compressGroups,if_pos A,Option.some.injEq] at E
    subst groups
    intro rs R
    obtain ⟨xs,_,rfl⟩ := List.mem_map.mp R
    exact Compact.singletonRadii_in xs
  · have T : C.cut<dim G := Nat.lt_of_le_of_ne (choice_arith G HC).2.2 A
    have F : compressTail G D H=some groups := by simpa [compressGroups,A] using E
    exact compressTail_ranges G D H HC T groups F

theorem compressGroups_positive (D : Payload C) (H : PayloadOK G (m:=m) D)
    {groups : List (List Run)} (E : compressGroups G D H=some groups) :
    ∀ rs∈groups,∀ r∈rs,r.lo<r.hi := by
  by_cases A : C.cut=dim G
  · simp only [compressGroups,if_pos A,Option.some.injEq] at E
    subst groups
    intro rs R
    obtain ⟨xs,_,rfl⟩ := List.mem_map.mp R
    exact Compact.singletonRadii_positive xs
  · have F : compressTail G D H=some groups := by simpa [compressGroups,A] using E
    exact compressTail_positive G D H groups F

def runOwner (get : Fin (dim G)→List Run) (e : Fin c) : List Run :=
  if J : (longIds G).idxOf e<dim G then get ⟨(longIds G).idxOf e,J⟩ else []

theorem runOwner_short (get : Fin (dim G)→List Run) {e : Fin c} (H : G.len e≤1) :
    runOwner G get e=[] := by
  have N : ¬(longIds G).idxOf e<dim G := fun T =>
    (Nat.not_lt_of_ge H) ((mem_longIds G e).mp (List.idxOf_lt_length_iff.mp T))
  simp [runOwner,N]

theorem runOwner_back (groups : List (List Run)) (order : List (Fin (dim G))) (e : Fin c) :
    boundedFin m (expandRuns (runOwner G (Compact.graphRunOwner groups order) e)) =
      owner G (Compact.groupOwner (groups.map fun rs => boundedFin m (expandRuns rs)) order) e := by
  by_cases E : (longIds G).idxOf e<dim G
  · simp only [runOwner,owner,dif_pos E,Compact.graphRunOwner_back]
  · simp [runOwner,owner,E,expandRuns,boundedFin]

theorem runOwner_group (groups : List (List Run)) (order : List (Fin (dim G))) {e : Fin c}
    {r : Run} (M : r∈runOwner G (Compact.graphRunOwner groups order) e) :
    ∃ rs∈groups,r∈rs := by
  unfold runOwner at M
  split at M
  · rename_i J
    change r∈(groups[order.idxOf ⟨(longIds G).idxOf e,J⟩]?).getD [] at M
    cases E : groups[order.idxOf ⟨(longIds G).idxOf e,J⟩]? with
    | none => simp [E] at M
    | some rs => exact ⟨rs,List.mem_of_getElem? E,by simpa [E] using M⟩
  · simp at M

def compressedOwner (D : Payload C) (H : PayloadOK G (m:=m) D) : Option (Fin c→List Run) :=
  (compressGroups G D H).map (fun rows => runOwner G (Compact.graphRunOwner rows C.order))

theorem compressedOwner_ok (D : Payload C) (H : PayloadOK G (m:=m) D) (HC : C∈choices G) :
    ∃ R, compressedOwner G D H=some R ∧
      (∀ e q,q∈expandRuns (R e) → q<m) ∧
      G.ListAssignment (decodedSources G D H) (fun e => boundedFin m (expandRuns (R e))) ∧
      (∀ e r,r∈R e → r.lo<r.hi) ∧ (∀ e,G.len e≤1 → R e=[]) := by
  obtain ⟨old,Old,Val⟩ := fullGroups_ok G D H HC
  have Exact := compressGroups_exact G D H
  rw [Old] at Exact
  cases E : compressGroups G D H with
  | none => rw [E] at Exact; contradiction
  | some rows =>
    rw [E] at Exact
    have Same : rows.map (fun rs => boundedFin m (expandRuns rs))=old := Option.some.inj Exact
    refine ⟨runOwner G (Compact.graphRunOwner rows C.order),by simp [compressedOwner,E],?_,?_,?_,?_⟩
    · intro e q Q
      have F := compressGroups_ranges G D H HC E
      revert Q
      unfold runOwner
      split
      · rename_i J
        change q∈expandRuns ((rows[C.order.idxOf ⟨(longIds G).idxOf e,J⟩]?).getD []) → q<m
        cases K : rows[C.order.idxOf ⟨(longIds G).idxOf e,J⟩]? with
        | none => simp [expandRuns]
        | some rs => exact F rs (List.mem_of_getElem? K) q
      · simp [expandRuns]
    · have V := assembled G D H HC old Val
      simpa only [runOwner_back,Same] using V
    · intro e r Q
      obtain ⟨rs,R,S⟩ := runOwner_group G rows C.order Q
      exact compressGroups_positive G D H E rs R r S
    · exact fun e A => runOwner_short G _ A

theorem compressedOwner_valid (D : Payload C) (H : PayloadOK G (m:=m) D) (HC : C∈choices G)
    (R : Fin c→List Run) (E : compressedOwner G D H=some R) :
    (∀ e q,q∈expandRuns (R e) → q<m) ∧
      G.ListAssignment (decodedSources G D H) (fun e => boundedFin m (expandRuns (R e))) ∧
      (∀ e r,r∈R e → r.lo<r.hi) ∧ (∀ e,G.len e≤1 → R e=[]) := by
  obtain ⟨X,F,V⟩ := compressedOwner_ok G D H HC
  rw [E] at F
  obtain rfl := Option.some.inj F
  exact V

#print axioms compressGroups_exact
#print axioms compressedOwner_ok
end BurningVerified.Symbolic.Thin
