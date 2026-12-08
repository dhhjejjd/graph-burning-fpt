import TailArithmetic
import ModelGroupAssembly

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList
open scoped BigOperators
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c}

def toRadii (m : ℕ) (xs : List ℕ) : List (Fin m) :=
  xs.filterMap fun a => if A : a<m then some ⟨a,A⟩ else none

theorem toRadii_values (m : ℕ) (xs : List ℕ) (ok : ∀ a∈xs,a<m) :
    (toRadii m xs).map Fin.val = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have A := ok a (by simp)
    have B := ih (fun b B => ok b (by simp [B]))
    simpa [toRadii,A] using congrArg (a::·) B

def tailExponent (C : Choice h c) : ℕ :=
  (verifiedPolicy (c-1)).exponent ((verifiedPolicy (c-1)).atIndex C.q C.cut)

def runTail (D : Payload C) (H : D.valid G m) : Option (List (List (Fin m))) :=
  (BurningPartition.oddRun (holes G D H) m (tailN C) (tailExponent C) (suffixDemand D)).map
    fun out => decodedGroups m D ++ List.ofFn (fun i => toRadii m (out i))

theorem tail_groups_ok (D : Payload C) (H : D.valid G m) (HC : C∈choices h c) (T : C.cut<c) :
    ∃ groups, runTail G D H=some groups ∧
      G.ListAssignment (decodedSources G D H) (groupOwner groups C.order) := by
  let p := tailN C
  let cut := tailExponent C
  have Budget := tail_budget_ok G D H HC T
  obtain ⟨B,Run,P,Front,Last⟩ := BurningPartition.oddRun_ok (holes G D H) m p cut (suffixDemand D)
    (holes_in_range G D H) (tail_exponent_ok G D H T) (tail_demand_ok G D H HC T) Budget
  let used := decodedGroups m D
  let ts := List.ofFn (fun i => toRadii m (B i))
  let out := used++ts
  have UT : used.length = C.cut := decoded_group_len G D H
  have TL : ts.length=p+1 := List.length_ofFn
  have OL : out.length=c := by
    change (used++ts).length=c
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
    change (List.map (List.map Fin.val) (List.ofFn fun i => toRadii m (B i))).flatten=_
    rw [List.map_ofFn]
    apply congrArg List.flatten
    congr 1
    funext i
    exact toRadii_values m (B i) (Each i)
  have VT (i : Fin m) (I : i∈ts.flatten) : i∉holesSet G D H := by
    have F := List.mem_map_of_mem (f:=Fin.val) I
    rw [V] at F
    exact fun J => (Good _ F).2 ((holes_mem G D H i).mpr J)
  have TN : ts.flatten.Nodup := by
    have F := P.nodup_iff.mpr (BurningOrdinary.stream_nodup ..)
    rw [← V] at F
    exact F.of_map _
  obtain ⟨N,Used⟩ := (slots_real_of_model G D H).2
  rw [activeAll_groups] at N Used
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
  have TailWeight (i : Fin (p+1)) : suffixDemand D i ≤ charges (toRadii m (B i)) := by
    have E : charges (toRadii m (B i)) = BurningOrdinary.mass BurningOrdinary.odd (B i) := by
      calc
        charges (toRadii m (B i)) =
            BurningOrdinary.mass BurningOrdinary.odd ((toRadii m (B i)).map Fin.val) := by
          simp only [charges,BurningOrdinary.mass,List.map_map,Function.comp_def]
          rfl
        _ = _ := congrArg (BurningOrdinary.mass BurningOrdinary.odd) (toRadii_values m (B i) (Each i))
    rw [E]
    refine Fin.lastCases (motive:=fun i => suffixDemand D i ≤ BurningOrdinary.mass BurningOrdinary.odd (B i)) ?_ ?_ i
    · change suffixDemand D (Fin.last p) ≤ BurningOrdinary.mass BurningOrdinary.odd (B (Fin.last p))
      rw [Last]
      change ∑ i : Fin (p+1), suffixDemand D i ≤ _ at Budget
      omega
    · intro j
      rw [Front j]
  let g := gapVal G C.tag (fun i => (D.x i).toNat) (fun i => (D.r i).toNat)
  have Cast (e : Fin c) : (D.d e).toNat=g e := by
    have J := (payload_intlayout G D H).2.2.2.2.2 e
    simp [J,g]
  have Order (e : Fin c) : e∈C.order := (choice_valid HC).2.1.symm.subset (List.mem_finRange e)
  have OrderLen : C.order.length=c := by simpa using (choice_valid HC).2.1.length_eq
  have Enough (e : Fin c) : g e≤charges (groupOwner out C.order e) := by
    let i := C.order.idxOf e
    have I : i<c := by simpa only [OrderLen] using (List.idxOf_lt_length_iff.mpr (Order e))
    by_cases Earlier : i<C.cut
    · have K : i<used.length := by rwa [UT]
      have Span : i<(branchCaps m c C.q C.cut).length := by
        simpa [branchCaps,Policy.headCaps_length] using Earlier
      have X := slotChecks_at (slots_real_of_model G D H).1 i Span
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
      change g e≤charges (((List.ofFn (fun a => toRadii m (B a)))[j.val]?).getD [])
      rw [List.getElem?_ofFn,dif_pos j.isLt]
      exact W ▸ TailWeight j
  refine ⟨out,?_,assembled_groups_cover G D H HC out OL OutN Free Enough⟩
  unfold runTail
  change (BurningPartition.oddRun (holes G D H) m p cut (suffixDemand D)).map _ = _
  rw [Run]
  rfl

#print axioms tail_groups_ok
end BurningVerified.Symbolic.Compact
