import ThinLedger
import HistoryIO

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList
open scoped BigOperators
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c (dim G)}

structure GroupOK (D : Payload C) (H : PayloadOK G (m:=m) D) (groups : List (List (Fin m))) : Prop where
  length : groups.length=dim G
  nodup : groups.flatten.Nodup
  free : ∀ i∈groups.flatten, i∉reserved (payload_intlayout G D H).2.1
  enough : ∀ j, gap G C.tag (fun i => (D.x i).toNat) (fun i => (D.r i).toNat) j ≤
    charges (Compact.groupOwner groups C.order j)

def tailExponent {h c p : ℕ} (C : Choice h c p) : ℕ :=
  (verifiedPolicy (p-1)).exponent ((verifiedPolicy (p-1)).atIndex C.q C.cut)

def runTail (D : Payload C) (H : PayloadOK G (m:=m) D) : Option (List (List (Fin m))) :=
  (BurningPartition.oddRun (holes G D H) m (tailN C) (tailExponent C) (suffixDemand D)).map
    fun out => decodedGroups m D ++ List.ofFn (fun i => Compact.toRadii m (out i))

theorem tail_groups_ok (D : Payload C) (H : PayloadOK G (m:=m) D) (HC : C∈choices G) (T : C.cut<(dim G)) :
    ∃ groups, runTail G D H=some groups ∧
      GroupOK G D H groups := by
  let p := tailN C
  let cut := tailExponent C
  have Budget := tail_budget_ok G D H HC T
  obtain ⟨B,Run,P,Front,Last⟩ := BurningPartition.oddRun_ok (holes G D H) m p cut (suffixDemand D)
    (holes_in_range G D H) (tail_exponent_ok G D H T) (tail_demand_ok G D H HC T) Budget
  let used := decodedGroups m D
  let ts := List.ofFn (fun i => Compact.toRadii m (B i))
  let out := used++ts
  have UT : used.length = C.cut := decoded_group_len G D H
  have TL : ts.length=p+1 := List.length_ofFn
  have OL : out.length=(dim G) := by
    change (used++ts).length=(dim G)
    rw [List.length_append,UT,TL]
    dsimp [p,tailN]
    omega
  have Good (a : ℕ) (A : a∈(List.ofFn B).flatten) :
      a<m ∧ a∉holes G D H := by
    have M := (BurningOrdinary.mem_stream (holes G D H) ∅ 0 m a).mp (P.mem_iff.mp A)
    exact ⟨by simpa only [Nat.zero_add] using M.2.1,M.2.2.1⟩
  have Each (i : Fin (p+1)) (a : ℕ) (A : a∈B i) : a<m :=
    (Good a (List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩) A)).1
  have V : ts.flatten.map Fin.val = (List.ofFn B).flatten := by
    rw [List.map_flatten]
    change (List.map (List.map Fin.val) (List.ofFn fun i => Compact.toRadii m (B i))).flatten=_
    rw [List.map_ofFn]
    apply congrArg List.flatten
    congr 1
    funext i
    exact Compact.toRadii_values m (B i) (Each i)
  have VT (i : Fin m) (I : i∈ts.flatten) : i∉holesSet G D H := by
    have F := List.mem_map_of_mem (f:=Fin.val) I
    rw [V] at F
    exact fun J => (Good _ F).2 ((holes_mem G D H i).mpr J)
  have TN : ts.flatten.Nodup := by
    have F := P.nodup_iff.mpr (BurningOrdinary.stream_nodup ..)
    rw [← V] at F
    exact F.of_map _
  obtain ⟨N,Used⟩ := (slots_real_of_model G D H).2
  rw [Compact.activeAll_groups] at N Used
  have UN : used.flatten.Nodup := N
  have OutN : out.flatten.Nodup := by
    change (used++ts).flatten.Nodup
    rw [List.flatten_append,List.nodup_append]
    refine ⟨UN,TN,?_⟩
    intro a A b B eq
    subst b
    apply VT a B
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr A)
  let R := (payload_intlayout G D H).2.1
  have Free : ∀ i∈out.flatten,i∉reserved R := by
    intro i J
    change i∈(used++ts).flatten at J
    rw [List.flatten_append] at J
    rcases List.mem_append.mp J with U|S
    · exact Used i U
    · intro M
      exact VT i S (Finset.mem_union_left _ M)
  have TailWeight (i : Fin (p+1)) : suffixDemand D i ≤ charges (Compact.toRadii m (B i)) := by
    have E : charges (Compact.toRadii m (B i)) = BurningOrdinary.mass BurningOrdinary.odd (B i) := by
      calc
        charges (Compact.toRadii m (B i)) =
            BurningOrdinary.mass BurningOrdinary.odd ((Compact.toRadii m (B i)).map Fin.val) := by
          simp only [charges,BurningOrdinary.mass,List.map_map,Function.comp_def]
          rfl
        _ = _ := congrArg (BurningOrdinary.mass BurningOrdinary.odd) (Compact.toRadii_values m (B i) (Each i))
    rw [E]
    refine Fin.lastCases (motive:=fun i => suffixDemand D i ≤ BurningOrdinary.mass BurningOrdinary.odd (B i)) ?_ ?_ i
    · change suffixDemand D (Fin.last p) ≤ BurningOrdinary.mass BurningOrdinary.odd (B (Fin.last p))
      rw [Last]
      change ∑ i : Fin (p+1), suffixDemand D i ≤ _ at Budget
      omega
    · intro j
      rw [Front j]
  let g := gap G C.tag (fun i => (D.x i).toNat) (fun i => (D.r i).toNat)
  have Cast (e : Fin (dim G)) : (D.d e).toNat=g e := by
    have J := (payload_intlayout G D H).2.2.2.2.2 e
    simp [J,g]
  have Order (e : Fin (dim G)) : e∈C.order := (choice_arith G HC).2.1.symm.subset (List.mem_finRange e)
  have OrderLen : C.order.length=(dim G) := by simpa using (choice_arith G HC).2.1.length_eq
  have Enough (e : Fin (dim G)) : g e≤charges (Compact.groupOwner out C.order e) := by
    let i := C.order.idxOf e
    have I : i<(dim G) := by simpa only [OrderLen] using (List.idxOf_lt_length_iff.mpr (Order e))
    by_cases Earlier : i<C.cut
    · have K : i<used.length := by rwa [UT]
      have Span : i<(branchCaps m (dim G) C.q C.cut).length := by
        simpa [branchCaps,Policy.headCaps_length] using Earlier
      have X := Compact.slotChecks_at (slots_real_of_model G D H).1 i Span
      have Z : (used[i]?).getD [] = active (((decodedRows m D)[i]?).getD []) := by
        simp only [used,decodedGroups,List.getElem?_map]
        cases (decodedRows m D)[i]? <;> rfl
      have Y : ((C.order.map g)[i]?).getD 0 = g e := by
        simp only [i,List.getElem?_map,List.getElem?_idxOf (Order e),Option.map_some,Option.getD_some]
      change g e≤charges (((used++ts)[i]?).getD [])
      rwa [List.getElem?_append_left K,Z,← Y]
    · have J : i-C.cut<p+1 := by dsimp [p,tailN]; omega
      let j : Fin (p+1) := ⟨i-C.cut,J⟩
      have W : suffixDemand D j = g e := by
        unfold suffixDemand natDemands
        rw [List.getElem?_drop]
        have S : C.cut+j.val=i := by dsimp [j]; omega
        rw [S]
        simp only [i,List.getElem?_map,List.getElem?_idxOf (Order e),Option.map_some,Option.getD_some,Cast]
      have Z : i-used.length=j.val := by simp [j,UT]
      change g e≤charges (((used++ts)[i]?).getD [])
      rw [List.getElem?_append_right (by rw [UT]; omega),Z]
      change g e≤charges (((List.ofFn (fun a => Compact.toRadii m (B a)))[j.val]?).getD [])
      rw [List.getElem?_ofFn,dif_pos j.isLt]
      exact W ▸ TailWeight j
  refine ⟨out,?_,⟨OL,OutN,Free,Enough⟩⟩
  unfold runTail
  change (BurningPartition.oddRun (holes G D H) m p cut (suffixDemand D)).map _ = _
  rw [Run]
  rfl


theorem fullSmall_ok (D : Payload C) (H : PayloadOK G (m:=m) D) (HC : C∈choices G)
    (A : C.cut=dim G) : GroupOK G D H (decodedGroups m D) := by
  obtain ⟨_,P,_⟩ := choice_arith G HC
  obtain ⟨N,W⟩ := (slots_real_of_model G D H).2
  rw [Compact.activeAll_groups] at N W
  refine ⟨(decoded_group_len G D H).trans A,N,W,?_⟩
  let g := gap G C.tag (fun i => (D.x i).toNat) (fun i => (D.r i).toNat)
  intro e
  have Order : e∈C.order := P.symm.subset (List.mem_finRange e)
  let i := C.order.idxOf e
  have L : C.order.length=dim G := by simpa using P.length_eq
  have I : i<dim G := by simpa only [L] using List.idxOf_lt_length_iff.mpr Order
  have B : i<(branchCaps m (dim G) C.q C.cut).length := by
    simpa [branchCaps,Policy.headCaps_length,A] using I
  have J := Compact.slotChecks_at (slots_real_of_model G D H).1 i B
  have Z : ((decodedGroups m D)[i]?).getD []=active (((decodedRows m D)[i]?).getD []) := by
    simp only [decodedGroups,List.getElem?_map]
    cases (decodedRows m D)[i]? <;> rfl
  have Y : ((C.order.map g)[i]?).getD 0=g e := by simp [i,List.getElem?_map,Order]
  change g e≤charges (((decodedGroups m D)[i]?).getD [])
  rwa [Z,← Y]

def fullGroups (D : Payload C) (H : PayloadOK G (m:=m) D) : Option (List (List (Fin m))) :=
  if C.cut=dim G then some (decodedGroups m D) else runTail G D H

theorem fullGroups_ok (D : Payload C) (H : PayloadOK G (m:=m) D) (HC : C∈choices G) :
    ∃ groups, fullGroups G D H=some groups ∧ GroupOK G D H groups := by
  by_cases E : C.cut=dim G
  · exact ⟨_,by simp [fullGroups,E],fullSmall_ok G D H HC E⟩
  · have K := (choice_arith G HC).2.2
    simpa [fullGroups,E] using tail_groups_ok G D H HC (by omega : C.cut<dim G)

theorem fullGroups_prefix (D : Payload C) (H : PayloadOK G (m:=m) D) {gs : List (List (Fin m))}
    (P : fullGroups G D H=some gs) : gs.take C.cut=decodedGroups m D := by
  unfold fullGroups at P
  split at P
  · obtain rfl := Option.some.inj P
    rw [← decoded_group_len G D H]; simp
  · unfold runTail at P
    cases K : BurningPartition.oddRun (holes G D H) m (tailN C) (tailExponent C) (suffixDemand D) with
    | none => simp [K] at P
    | some B =>
      rw [K] at P
      obtain rfl := Option.some.inj P
      exact List.take_left' (decoded_group_len G D H)

#print axioms tail_groups_ok
#print axioms fullGroups_ok
#print axioms fullGroups_prefix
end BurningVerified.Symbolic.Thin
