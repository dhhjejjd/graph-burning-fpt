import ThinRecovery
import TailRecovery

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList
open scoped BigOperators

def decodedRows (m : ℕ) {h c p : ℕ} {C : Choice h c p} (D : Payload C) : SlotGroups m :=
  (radii D.slots).map (List.map (CapacityList.decode m))

def decodedGroups (m : ℕ) {h c p : ℕ} {C : Choice h c p} (D : Payload C) : List (List (Fin m)) :=
  (decodedRows m D).map active

def natDemands {h c p : ℕ} {C : Choice h c p} (D : Payload C) : List ℕ :=
  C.order.map fun e => (D.d e).toNat

def tailN {h c p : ℕ} (C : Choice h c p) : ℕ := p-C.cut-1

def suffixDemand {h c p : ℕ} {C : Choice h c p} (D : Payload C) (i : Fin (tailN C+1)) : ℕ :=
  ((natDemands D).drop C.cut)[i.val]?.getD 0

variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c (dim G)}

abbrev PayloadOK (D : Payload C) := Payload.valid G (m:=m) D

theorem payload_intlayout (D : Payload C) (H : PayloadOK G (m:=m) D) :
    let x := fun i => (D.x i).toNat
    let r := fun i => (D.r i).toNat
    (∀ i, (x i:ℤ)=D.x i ∧ (r i:ℤ)=D.r i) ∧
    (∀ i, r i<m) ∧ coordsValid G C.tag x ∧ Function.Injective r ∧
    layoutGood G C.tag x r ∧ (∀ j, D.d j=(gap G C.tag x r j:ℤ)) := by
  obtain ⟨V,R,A,_,_,I⟩ := positions_nat G H.1.1
  exact ⟨V,R,A,I,H.1.2.1,H.1.2.2⟩

def decodedSources (D : Payload C) (H : PayloadOK G (m:=m) D) : List G.Source :=
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  sources G (layout C.tag) (layoutVal x r) (layout_valid G (payload_intlayout G D H).2.2.1)

theorem decodedSources_mem (D : Payload C) (H : PayloadOK G (m:=m) D) (s : G.Source) :
    s∈decodedSources G D H ↔ ∃ i,
      s=⟨(D.r i).toNat,homeAt G (payload_intlayout G D H).2.2.1 i⟩ :=
  mem_layout_sources G _ s

theorem choice_arith {C : Choice h c (dim G)} (HC : C∈choices G) :
    C.q≤h ∧ C.order.Perm (List.finRange (dim G)) ∧ C.cut≤dim G := by
  obtain ⟨A,_,P,K⟩ := (choices_spec G C).mp HC
  exact ⟨A,P,K⟩

theorem slots_real_of_model (D : Payload C) (H : PayloadOK G (m:=m) D) :
    let x := fun i => (D.x i).toNat
    let r := fun i => (D.r i).toNat
    let g := gap G C.tag x r
    let R := (payload_intlayout G D H).2.1
    SlotChecks (C.order.map g) (branchCaps m (dim G) C.q C.cut) (decodedRows m D) ∧
      Global (reserved R) (decodedRows m D) := by
  obtain ⟨Vals,R,_,_,_,Gap⟩ := payload_intlayout G D H
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  let g := gap G C.tag x r
  have V : D.r = fun i => (r i:ℤ) := funext fun i => (Vals i).2.symm
  have Es : C.order.map D.d = (C.order.map g).map Int.ofNat := by
    rw [List.map_map]
    exact congrArg (fun F => C.order.map F) (funext Gap)
  have Rows : RowsZ m (C.order.map D.d) (branchCaps m (dim G) C.q C.cut) D.slots := H.2.2.2.1
  have S : AffineChecks m (C.order.map g) (branchCaps m (dim G) C.q C.cut) D.slots :=
    (rowsZ_iff _ _ _).mp (Es ▸ Rows)
  have Raw := (affine_to_raw S).1
  have Dec : wireGroups (decodedRows m D) = radii D.slots :=
    wire_groups_decode _ (raw_checks_domain Raw)
  have Glob : LinearSpecial D.r (radii D.slots) := H.2.2.2.2.1
  rw [V] at Glob
  have Glob' := (linear_global_iff (reserved R) _).mp ((linear_special_iff R _).mp Glob)
  rw [← Dec] at Raw Glob'
  exact ⟨(raw_checks_iff _ _ _).mp Raw,(raw_global_iff _ _).mp Glob'⟩

theorem decoded_group_len (D : Payload C) (H : PayloadOK G (m:=m) D) :
    (decodedGroups m D).length=C.cut := by
  have L := Compact.slotChecks_len (slots_real_of_model G D H).1
  simpa [decodedGroups,branchCaps,Policy.headCaps_length] using L

theorem decodedRows_charge (D : Payload C) (H : PayloadOK G (m:=m) D) :
    (charges (decodedGroups m D).flatten:ℤ) = charged D.slots := by
  obtain ⟨_,_,_,_,_,Gap⟩ := payload_intlayout G D H
  let g := gap G C.tag (fun i => (D.x i).toNat) (fun i => (D.r i).toNat)
  have Es : C.order.map D.d = (C.order.map g).map Int.ofNat := by
    rw [List.map_map]
    exact congrArg (fun F => C.order.map F) (funext Gap)
  have Rows : RowsZ m (C.order.map D.d) (branchCaps m (dim G) C.q C.cut) D.slots := H.2.2.2.1
  have S : AffineChecks m (C.order.map g) (branchCaps m (dim G) C.q C.cut) D.slots :=
    (rowsZ_iff _ _ _).mp (Es ▸ Rows)
  obtain ⟨Raw,Fee⟩ := affine_to_raw S
  have Dec : wireGroups (decodedRows m D) = radii D.slots :=
    wire_groups_decode _ (raw_checks_domain Raw)
  rw [← Dec,wire_flatten,wire_total] at Fee
  change (charges ((decodedRows m D).map active).flatten:ℤ) = _
  rw [← Compact.activeAll_groups]
  exact Fee.symm

def holesSet (D : Payload C) (H : PayloadOK G (m:=m) D) : Finset (Fin m) :=
  reserved (payload_intlayout G D H).2.1 ∪ (decodedGroups m D).flatten.toFinset

def holes (D : Payload C) (H : PayloadOK G (m:=m) D) : Finset ℕ :=
  (holesSet G D H).map ⟨Fin.val,Fin.val_injective⟩

theorem holes_mem (D : Payload C) (H : PayloadOK G (m:=m) D) (i : Fin m) :
    i.val∈holes G D H ↔ i∈holesSet G D H := by
  simp only [holes,Finset.mem_map,Function.Embedding.coeFn_mk,Fin.val_inj,exists_eq_right]

theorem holes_in_range (D : Payload C) (H : PayloadOK G (m:=m) D) :
    holes G D H ⊆ Finset.range m := by
  intro a A
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp A
  exact Finset.mem_range.mpr i.isLt

theorem holes_weight (D : Payload C) (H : PayloadOK G (m:=m) D) :
    (∑ a∈holes G D H,BurningOrdinary.odd a) =
      mass (reserved (payload_intlayout G D H).2.1) + charges (decodedGroups m D).flatten := by
  obtain ⟨N,W⟩ := (slots_real_of_model G D H).2
  rw [Compact.activeAll_groups] at N W
  have Nd : ((decodedGroups m D).flatten).Nodup := N
  unfold holes
  rw [Finset.sum_map]
  change mass (holesSet G D H) = _
  unfold holesSet
  have dis : Disjoint (reserved (payload_intlayout G D H).2.1) (decodedGroups m D).flatten.toFinset :=
    Finset.disjoint_left.mpr (fun i I J => W i (List.mem_toFinset.mp J) I)
  rw [mass_union dis,charges_toFinset _ Nd]

theorem decoded_groups_card_bound (D : Payload C) (H : PayloadOK G (m:=m) D) :
    (decodedGroups m D).flatten.length ≤ (branchCaps m (dim G) C.q C.cut).sum := by
  have S := H.2.2.2.1.shape
  have E : ((radii D.slots).map List.length).sum = (branchCaps m (dim G) C.q C.cut).sum := by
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

theorem holes_card_budget (D : Payload C) (H : PayloadOK G (m:=m) D) :
    (holes G D H).card ≤ (verifiedPolicy ((dim G)-1)).atIndex C.q C.cut := by
  let R := (payload_intlayout G D H).2.1
  have I := (payload_intlayout G D H).2.2.2.1
  rw [holes,Finset.card_map,holesSet]
  have F := Finset.card_union_le (reserved R) (decodedGroups m D).flatten.toFinset
  have S := card_reserved R I
  have J := (List.toFinset_card_le (decodedGroups m D).flatten).trans
    (decoded_groups_card_bound G D H)
  have K := Compact.sum_clipped_cap m ((verifiedPolicy ((dim G)-1)).headCaps C.q C.cut)
  have E := Compact.policy_index_sum (verifiedPolicy ((dim G)-1)) C.q C.cut
  change (reserved R ∪ (decodedGroups m D).flatten.toFinset).card ≤ _
  change (branchCaps m (dim G) C.q C.cut).sum ≤ _ at K
  omega

theorem tail_list_exact (D : Payload C) (HC : C∈choices G) (T : C.cut<(dim G)) :
    List.ofFn (suffixDemand D)=(natDemands D).drop C.cut := by
  obtain ⟨_,P,_⟩ := choice_arith G HC
  have L : C.order.length=(dim G) := by simpa using P.length_eq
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

theorem tail_exponent_ok (D : Payload C) (H : PayloadOK G (m:=m) D) (T : C.cut<(dim G)) :
    BurningPartition.admissible (tailN C) (holes G D H).card
      ((verifiedPolicy ((dim G)-1)).exponent ((verifiedPolicy ((dim G)-1)).atIndex C.q C.cut)) := by
  apply BurningPartition.admissible_mono
    (show tailN C≤(dim G)-1 by dsimp [tailN]; omega) (holes_card_budget G D H)
  exact (verifiedPolicy ((dim G)-1)).valid _

theorem tail_demand_ok (D : Payload C) (H : PayloadOK G (m:=m) D) (HC : C∈choices G)
    (T : C.cut<(dim G)) (i : Fin (tailN C+1)) :
    (2^((verifiedPolicy ((dim G)-1)).exponent ((verifiedPolicy ((dim G)-1)).atIndex C.q C.cut)))^2
      ≤ suffixDemand D i := by
  obtain ⟨_,P,_⟩ := choice_arith G HC
  let es := C.order.map D.d
  have L : es.length=(dim G) := by simpa [es] using P.length_eq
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
  have Z : (((2^((verifiedPolicy ((dim G)-1)).exponent ((verifiedPolicy ((dim G)-1)).atIndex C.q C.cut)))^2:ℕ):ℤ) ≤ es[C.cut] := by
    simpa [Policy.cut,Int.natCast_pow] using E0
  omega

theorem tail_budget_ok (D : Payload C) (H : PayloadOK G (m:=m) D) (HC : C∈choices G) (T : C.cut<(dim G)) :
    ∑ i, suffixDemand D i ≤ m^2 - ∑ a∈holes G D H,BurningOrdinary.odd a := by
  obtain ⟨_,_,_,I,_,Gaps⟩ := payload_intlayout G D H
  let R := (payload_intlayout G D H).2.1
  have V : D.r = fun i => (((D.r i).toNat):ℤ) := funext fun i => ((payload_intlayout G D H).1 i).2.symm
  have Pos (e : Fin (dim G)) : ((D.d e).toNat:ℤ)=D.d e := by rw [Gaps e]; simp
  have Es : C.order.map D.d = (natDemands D).map Int.ofNat := by
    simp only [natDemands,List.map_map]
    exact congrArg (fun f => C.order.map f) (funext fun e => (Pos e).symm)
  have B := H.2.2.2.2.2
  rw [Es,← List.map_drop,sum_ofNat,V,← reserved_mass R I,← decodedRows_charge G D H] at B
  have C' := tail_list_exact G D HC T
  have E : ∑ i, suffixDemand D i = ((natDemands D).drop C.cut).sum := by
    rw [← C',List.sum_ofFn]
  rw [E,holes_weight G D H]
  change (((natDemands D).drop C.cut).sum:ℤ) + (mass (reserved R):ℤ) +
    (charges (decodedGroups m D).flatten:ℤ)≤(m:ℤ)^2 at B
  have N : ((natDemands D).drop C.cut).sum + mass (reserved R) +
      charges (decodedGroups m D).flatten≤m^2 := by exact_mod_cast B
  omega

#print axioms slots_real_of_model
#print axioms tail_budget_ok
#print axioms tail_demand_ok
end BurningVerified.Symbolic.Thin
