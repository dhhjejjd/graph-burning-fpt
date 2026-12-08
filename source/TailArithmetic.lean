import SingleTail
import OddExec

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList
open scoped BigOperators

variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c}

def holesSet (D : Payload C) (H : D.valid G m) : Finset (Fin m) :=
  reserved (payload_intlayout G D H).2.1 ∪ (decodedGroups m D).flatten.toFinset

def holes (D : Payload C) (H : D.valid G m) : Finset ℕ :=
  (holesSet G D H).map ⟨Fin.val,Fin.val_injective⟩

theorem holes_mem (D : Payload C) (H : D.valid G m) (i : Fin m) :
    i.val∈holes G D H ↔ i∈holesSet G D H := by
  simp only [holes,Finset.mem_map,Function.Embedding.coeFn_mk,Fin.val_inj,exists_eq_right]

theorem holes_in_range (D : Payload C) (H : D.valid G m) :
    holes G D H ⊆ Finset.range m := by
  intro a A
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp A
  exact Finset.mem_range.mpr i.isLt

theorem holes_weight (D : Payload C) (H : D.valid G m) :
    (∑ a∈holes G D H,BurningOrdinary.odd a) =
      mass (reserved (payload_intlayout G D H).2.1) + charges (decodedGroups m D).flatten := by
  obtain ⟨N,W⟩ := (slots_real_of_model G D H).2
  rw [activeAll_groups] at N W
  have Nd : ((decodedGroups m D).flatten).Nodup := N
  unfold holes
  rw [Finset.sum_map]
  change mass (holesSet G D H) = _
  unfold holesSet
  have dis : Disjoint (reserved (payload_intlayout G D H).2.1) (decodedGroups m D).flatten.toFinset :=
    Finset.disjoint_left.mpr (fun i I J => W i (List.mem_toFinset.mp J) I)
  rw [mass_union dis,charges_toFinset _ Nd]

theorem policy_index_sum {p} (P : Policy p) (q k : ℕ) :
    q + (P.headCaps q k).sum = P.atIndex q k := by
  induction k generalizing q with
  | zero => simp [Policy.headCaps,Policy.atIndex]
  | succ k ih =>
    rw [Policy.headCaps,Policy.atIndex,List.sum_cons,← Nat.add_assoc]
    exact ih (P.next q)

theorem sum_clipped_cap (m : ℕ) (xs : List ℕ) : (xs.map (min m)).sum≤xs.sum := by
  induction xs with
  | nil => simp
  | cons a as ih => exact Nat.add_le_add (Nat.min_le_right _ _) ih

theorem decoded_groups_card_bound (D : Payload C) (H : D.valid G m) :
    (decodedGroups m D).flatten.length ≤ (branchCaps m c C.q C.cut).sum := by
  have S := H.2.2.2.1.shape
  have E : ((radii D.slots).map List.length).sum = (branchCaps m c C.q C.cut).sum := by
    simpa [radii,List.map_map,Function.comp_def] using congrArg List.sum S
  have L : ∀ aa : RawGroups, ((aa.map (fun row => active (row.map (CapacityList.decode m)))).flatten).length
      ≤ (aa.map List.length).sum := by
    intro aa
    induction aa with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons,List.flatten_cons,List.length_append,List.sum_cons]
      exact Nat.add_le_add (by
        unfold active
        exact (List.length_filterMap_le id (a.map (CapacityList.decode m))).trans (by simp))
        ih
  rw [← E]
  simpa only [decodedGroups,decodedRows,List.map_map,Function.comp_def] using L (radii D.slots)

theorem holes_card_budget (D : Payload C) (H : D.valid G m) :
    (holes G D H).card ≤ (verifiedPolicy (c-1)).atIndex C.q C.cut := by
  let R := (payload_intlayout G D H).2.1
  have I := (payload_intlayout G D H).2.2.2.1
  rw [holes,Finset.card_map,holesSet]
  have F := Finset.card_union_le (reserved R) (decodedGroups m D).flatten.toFinset
  have S := card_reserved R I
  have J := (List.toFinset_card_le (decodedGroups m D).flatten).trans
    (decoded_groups_card_bound G D H)
  have K := sum_clipped_cap m ((verifiedPolicy (c-1)).headCaps C.q C.cut)
  have E := policy_index_sum (verifiedPolicy (c-1)) C.q C.cut
  change (reserved R ∪ (decodedGroups m D).flatten.toFinset).card ≤ _
  change (branchCaps m c C.q C.cut).sum ≤ _ at K
  omega

def natDemands (D : Payload C) : List ℕ := C.order.map fun e => (D.d e).toNat

def tailN (C : Choice h c) : ℕ := c-C.cut-1

def suffixDemand (D : Payload C) (i : Fin (tailN C+1)) : ℕ :=
  ((natDemands D).drop C.cut)[i.val]?.getD 0

theorem tail_list_exact (D : Payload C) (HC : C∈choices h c) (T : C.cut<c) :
    List.ofFn (suffixDemand D)=(natDemands D).drop C.cut := by
  obtain ⟨_,P,_⟩ := choice_valid HC
  have L : C.order.length=c := by simpa using P.length_eq
  have M : ((natDemands D).drop C.cut).length=tailN C+1 := by simp [natDemands,L,tailN]; omega
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_ofFn]
  by_cases H : j<tailN C+1
  · have J : j<((natDemands D).drop C.cut).length := by rwa [M]
    rw [dif_pos H]
    change some ((((natDemands D).drop C.cut)[j]?).getD 0) = _
    rw [getElem?_pos ((natDemands D).drop C.cut) j J]
    rfl
  · have J : ((natDemands D).drop C.cut).length≤j := by rw [M]; omega
    simp [H,List.getElem?_eq_none J]

theorem tail_exponent_ok (D : Payload C) (H : D.valid G m) (T : C.cut<c) :
    BurningPartition.admissible (tailN C) (holes G D H).card
      ((verifiedPolicy (c-1)).exponent ((verifiedPolicy (c-1)).atIndex C.q C.cut)) := by
  apply BurningPartition.admissible_mono
    (show tailN C≤c-1 by dsimp [tailN]; omega) (holes_card_budget G D H)
  exact (verifiedPolicy (c-1)).valid _

theorem tail_demand_ok (D : Payload C) (H : D.valid G m) (HC : C∈choices h c)
    (T : C.cut<c) (i : Fin (tailN C+1)) :
    (2^((verifiedPolicy (c-1)).exponent ((verifiedPolicy (c-1)).atIndex C.q C.cut)))^2
      ≤ suffixDemand D i := by
  obtain ⟨_,P,_⟩ := choice_valid HC
  let es := C.order.map D.d
  have L : es.length=c := by simpa [es] using P.length_eq
  have First : C.cut<es.length := by rwa [L]
  have Later : C.cut+i.val<es.length := by
    have I := i.isLt
    unfold tailN at I
    omega
  have E0 := H.2.2.1.2.2 es[C.cut] (getElem?_pos es _ First)
  have E1 : es[C.cut] ≤ es[C.cut+i.val] := by
    by_cases Z : i.val=0
    · simp [Z]
    · exact List.pairwise_iff_getElem.mp H.2.1 _ _ First Later (by omega)
  have E2 : suffixDemand D i = (es[C.cut+i.val]).toNat := by
    unfold suffixDemand natDemands
    rw [List.getElem?_drop]
    have F : (C.order.map (fun e => (D.d e).toNat)) = es.map Int.toNat := by
      simp [es,List.map_map,Function.comp_def]
    rw [F,List.getElem?_map,getElem?_pos es _ Later]
    rfl
  rw [E2]
  have Z : (((2^((verifiedPolicy (c-1)).exponent ((verifiedPolicy (c-1)).atIndex C.q C.cut)))^2:ℕ):ℤ) ≤ es[C.cut] := by
    simpa [Policy.cut,Int.natCast_pow] using E0
  omega

theorem tail_budget_ok (D : Payload C) (H : D.valid G m) (HC : C∈choices h c) (T : C.cut<c) :
    ∑ i, suffixDemand D i ≤ m^2 - ∑ a∈holes G D H,BurningOrdinary.odd a := by
  obtain ⟨_,_,_,I,_,Gaps⟩ := payload_intlayout G D H
  let R := (payload_intlayout G D H).2.1
  have V : D.r = fun i => (((D.r i).toNat):ℤ) := funext fun i => ((payload_intlayout G D H).1 i).2.symm
  have Pos (e : Fin c) : ((D.d e).toNat:ℤ)=D.d e := by rw [Gaps e]; simp
  have Es : C.order.map D.d = (natDemands D).map Int.ofNat := by
    simp only [natDemands,List.map_map]
    exact congrArg (fun f => C.order.map f) (funext fun e => (Pos e).symm)
  have B := H.2.2.2.2.2
  rw [Es,← List.map_drop,sum_ofNat,V,← reserved_mass R I,← decodedRows_charge G D H] at B
  have C' := tail_list_exact D HC T
  have E : ∑ i, suffixDemand D i = ((natDemands D).drop C.cut).sum := by
    rw [← C',List.sum_ofFn]
  rw [E,holes_weight G D H]
  change (((natDemands D).drop C.cut).sum:ℤ) + (mass (reserved R):ℤ) +
    (charges (decodedGroups m D).flatten:ℤ)≤(m:ℤ)^2 at B
  have N : ((natDemands D).drop C.cut).sum + mass (reserved R) +
      charges (decodedGroups m D).flatten≤m^2 := by exact_mod_cast B
  omega

#print axioms tail_demand_ok
#print axioms tail_budget_ok
end BurningVerified.Symbolic.Compact
