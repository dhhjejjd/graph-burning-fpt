import ListCoverPlan
import PayloadPlan

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c}

def decodedRows (m : ℕ) {C : Choice h c} (D : Payload C) : SlotGroups m :=
  (radii D.slots).map (List.map (CapacityList.decode m))

def decodedGroups (m : ℕ) {C : Choice h c} (D : Payload C) : List (List (Fin m)) :=
  (decodedRows m D).map active

def decodedOwner (m : ℕ) {C : Choice h c} (D : Payload C) (e : Fin c) : List (Fin m) :=
  ((decodedGroups m D)[C.order.idxOf e]?).getD []

theorem activeAll_groups {m : ℕ} (zs : SlotGroups m) :
    activeAll zs = (zs.map active).flatten := by
  induction zs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem slotChecks_at {m : ℕ} {ds caps : List ℕ} {zs : SlotGroups m}
    (H : SlotChecks ds caps zs) (i : ℕ) (I : i<caps.length) :
    (ds[i]?).getD 0 ≤ charges (active ((zs[i]?).getD [])) := by
  induction H generalizing i with
  | nil => simp at I
  | @cons d cap ds caps xs zs len cov tail ih =>
    cases i with
    | zero => simpa using cov
    | succ i => exact ih i (by simpa using I)

theorem slotChecks_len {m : ℕ} {ds caps : List ℕ} {zs : SlotGroups m}
    (H : SlotChecks ds caps zs) : zs.length=caps.length := by induction H <;> simp [*]

abbrev payload_intlayout (D : Payload C) (H : D.valid G m) :=
  int_layout_to_nat G H.1

def decodedSources (D : Payload C) (H : D.valid G m) : List G.Source :=
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  sources G (layout C.tag) (layoutVal x r) (layout_valid G (payload_intlayout G D H).2.2.1)

theorem decodedSources_mem (D : Payload C) (H : D.valid G m) (s : G.Source) :
    s∈decodedSources G D H ↔ ∃ i,
      s=⟨(D.r i).toNat,homeAt G (payload_intlayout G D H).2.2.1 i⟩ :=
  mem_layout_sources G _ s

theorem slots_real_of_model (D : Payload C) (H : D.valid G m) :
    let x := fun i => (D.x i).toNat
    let r := fun i => (D.r i).toNat
    let g := gapVal G C.tag x r
    let R := (payload_intlayout G D H).2.1
    SlotChecks (C.order.map g) (branchCaps m c C.q C.cut) (decodedRows m D) ∧
      Global (reserved R) (decodedRows m D) := by
  obtain ⟨Vals,R,_,_,_,Gap⟩ := payload_intlayout G D H
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  let g := gapVal G C.tag x r
  have V : D.r = fun i => (r i:ℤ) := funext fun i => (Vals i).2.symm
  have Es : C.order.map D.d = (C.order.map g).map Int.ofNat := by
    rw [List.map_map]
    exact congrArg (fun F => C.order.map F) (funext Gap)
  have Rows : RowsZ m (C.order.map D.d) (branchCaps m c C.q C.cut) D.slots := H.2.2.2.1
  have S : AffineChecks m (C.order.map g) (branchCaps m c C.q C.cut) D.slots :=
    (rowsZ_iff _ _ _).mp (Es ▸ Rows)
  have Raw := (affine_to_raw S).1
  have Dec : wireGroups (decodedRows m D) = radii D.slots :=
    wire_groups_decode _ (raw_checks_domain Raw)
  have Glob : LinearSpecial D.r (radii D.slots) := H.2.2.2.2.1
  rw [V] at Glob
  have Glob' := (linear_global_iff (reserved R) _).mp ((linear_special_iff R _).mp Glob)
  rw [← Dec] at Raw Glob'
  exact ⟨(raw_checks_iff _ _ _).mp Raw,(raw_global_iff _ _).mp Glob'⟩

theorem decoded_group_len (D : Payload C) (H : D.valid G m) :
    (decodedGroups m D).length=C.cut := by
  have L := slotChecks_len (slots_real_of_model G D H).1
  simpa [decodedGroups,branchCaps,Policy.headCaps_length] using L

theorem pureSmall_assignment (D : Payload C) (H : D.valid G m)
    (HC : C∈choices h c) (All : C.cut=c) :
    G.ListAssignment (decodedSources G D H) (decodedOwner m D) := by
  obtain ⟨_,P,_⟩ := choice_valid HC
  obtain ⟨_,R,X,I,Good,Gap⟩ := payload_intlayout G D H
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  let ss := decodedSources G D H
  let g := gapVal G C.tag x r
  let groups := decodedGroups m D
  have L : groups.length=c := (decoded_group_len G D H).trans All
  have OL : C.order.length=c := by simpa using P.length_eq
  have OI (e : Fin c) : C.order.idxOf e<c := by
    have M : C.order.idxOf e < C.order.length :=
      List.idxOf_lt_length_iff.mpr (P.symm.subset (List.mem_finRange e))
    simpa only [OL] using M
  have E (e : Fin c) : C.order[C.order.idxOf e]'(by rw [OL]; exact OI e)=e := List.getElem_idxOf _
  have O (e : Fin c) : decodedOwner m D e=groups[C.order.idxOf e]'(by rw [L]; exact OI e) := by
    have K : C.order.idxOf e < (decodedGroups m D).length := by change C.order.idxOf e<groups.length; rw [L]; exact OI e
    exact congrArg (fun (u : Option (List (Fin m))) => u.getD []) (getElem?_pos (decodedGroups m D) (C.order.idxOf e) K)
  have test := (slots_real_of_model G D H).1
  have Global := (slots_real_of_model G D H).2
  have Glob : groups.flatten.Nodup ∧ ∀ i∈groups.flatten, i∉reserved R := by
    obtain ⟨N,W⟩ := Global
    rw [activeAll_groups] at N W
    exact ⟨N,W⟩
  have Split := List.nodup_flatten.mp Glob.1
  have Members (s : G.Source) : s∈ss ↔ ∃ i, s=⟨r i,homeAt G X i⟩ :=
    decodedSources_mem G D H s
  have Ready (s : G.Source) (S : s∈ss) : s.r<m := by
    obtain ⟨i,rfl⟩ := (Members s).mp S
    exact R i
  have Score (i : Fin C.q) (a : Fin h) :
      0 < (layoutScore G C.tag i a).eval (layoutVal x r) ↔
        Ball G.Edge (r i) (homeAt G X i).loc (.inl a) :=
    coverExpr_exact G (layoutVal x r) (C.tag i) (.var (i,false)) (.var (i,true)) (X i) a
  refine ⟨Ready,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a
    obtain ⟨i,I⟩ := Good.1 a
    exact ⟨_,(Members _).mpr ⟨i,rfl⟩,(Score i a).mp I⟩
  · intro s S
    obtain ⟨i,rfl⟩ := (Members s).mp S
    obtain ⟨a,A⟩ := Good.2 i
    exact ⟨a,(Score i a).mp A⟩
  · intro s S t T eq
    obtain ⟨i,rfl⟩ := (Members s).mp S
    obtain ⟨j,rfl⟩ := (Members t).mp T
    obtain rfl : i=j := I eq
    rfl
  · intro e i I s S eq
    obtain ⟨a,rfl⟩ := (Members s).mp S
    have M : i∈groups.flatten := by
      rw [O e] at I
      exact List.mem_flatten_of_mem (List.getElem_mem _) I
    exact Glob.2 i M (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,Fin.ext eq⟩)
  · intro e f i EI FI
    rw [O e] at EI
    rw [O f] at FI
    have Hx : C.order.idxOf e = C.order.idxOf f := by
      rcases lt_trichotomy (C.order.idxOf e) (C.order.idxOf f) with A|A|A
      · exact False.elim ((List.disjoint_left.mp ((List.pairwise_iff_getElem.mp Split.2) _ _ _ _ A)) EI FI)
      · exact A
      · exact False.elim ((List.disjoint_left.mp ((List.pairwise_iff_getElem.mp Split.2) _ _ _ _ A)) FI EI)
    have J := congrArg (fun n : ℕ => C.order[n]?) Hx
    simpa [List.getElem?_idxOf,P.symm.subset (List.mem_finRange e),P.symm.subset (List.mem_finRange f)] using J
  · intro e
    have HH : C.order.idxOf e < (branchCaps m c C.q C.cut).length := by
      simpa [branchCaps,Policy.headCaps_length,All] using OI e
    have J := slotChecks_at test (C.order.idxOf e) HH
    have Gp : g e = G.gapLength m ss [] e :=
      gapExpr_exact G (layout C.tag) (layoutVal x r) (layout_valid G X) m Ready e
    rw [← Gp]
    change g e ≤ charges (decodedOwner m D e)
    have I0 := P.symm.subset (List.mem_finRange e)
    have ZZ : ((decodedGroups m D)[C.order.idxOf e]?).getD [] =
      active (((decodedRows m D)[C.order.idxOf e]?).getD []) := by
      simp only [decodedGroups,List.getElem?_map]
      cases (decodedRows m D)[C.order.idxOf e]? <;> rfl
    simpa only [decodedOwner,ZZ,List.getElem?_map,List.getElem?_idxOf I0, Option.map_some,Option.getD_some] using J
  · intro e
    rw [O e]
    exact Split.1 _ (List.getElem_mem _)

#print axioms pureSmall_assignment
end BurningVerified.Symbolic.Compact
