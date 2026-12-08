import ModelHistory

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList
open scoped BigOperators
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c}

def freeRadii (m : ℕ) {C : Choice h c} (D : Payload C) : List (Fin m) :=
  (List.finRange m).filter fun i =>
    !(decodedGroups m D).flatten.contains i &&
    !((List.finRange C.q).any fun a => (D.r a).toNat == i.val)

def tailOwner (m : ℕ) {C : Choice h c} (D : Payload C) (e : Fin c) : List (Fin m) :=
  if C.order.idxOf e < C.cut then decodedOwner m D e else freeRadii m D

theorem freeRadii_mem (D : Payload C) (R : ∀ a, (D.r a).toNat<m) (i : Fin m) :
    i∈freeRadii m D ↔ i∉(decodedGroups m D).flatten ∧ i∉reserved R := by
  have S : i∈reserved R ↔ ∃ a, (D.r a).toNat=i.val := by
    constructor
    · intro I
      obtain ⟨a,_,A⟩ := Finset.mem_image.mp I
      exact ⟨a,congrArg Fin.val A⟩
    · rintro ⟨a,A⟩
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,Fin.ext A⟩
  simp [freeRadii,Bool.not_eq_true',S,List.any_eq_true]

theorem freeRadii_nodup (D : Payload C) : (freeRadii m D).Nodup :=
  (List.nodup_finRange m).filter _

theorem decodedRows_charge (D : Payload C) (H : D.valid G m) :
    (charges (decodedGroups m D).flatten:ℤ) = charged D.slots := by
  obtain ⟨_,_,_,_,_,Gap⟩ := payload_intlayout G D H
  let g := gapVal G C.tag (fun i => (D.x i).toNat) (fun i => (D.r i).toNat)
  have Es : C.order.map D.d = (C.order.map g).map Int.ofNat := by
    rw [List.map_map]
    exact congrArg (fun F => C.order.map F) (funext Gap)
  have Rows : RowsZ m (C.order.map D.d) (branchCaps m c C.q C.cut) D.slots := H.2.2.2.1
  have S : AffineChecks m (C.order.map g) (branchCaps m c C.q C.cut) D.slots :=
    (rowsZ_iff _ _ _).mp (Es ▸ Rows)
  obtain ⟨Raw,Fee⟩ := affine_to_raw S
  have Dec : wireGroups (decodedRows m D) = radii D.slots :=
    wire_groups_decode _ (raw_checks_domain Raw)
  rw [← Dec,wire_flatten,wire_total] at Fee
  change (charges ((decodedRows m D).map active).flatten:ℤ) = _
  rw [← activeAll_groups]
  exact Fee.symm

theorem freeRadii_total (D : Payload C) (H : D.valid G m) :
    charges (freeRadii m D) + mass (reserved (payload_intlayout G D H).2.1) +
      charges (decodedGroups m D).flatten = m^2 := by
  let p := (decodedGroups m D).flatten
  let R := (payload_intlayout G D H).2.1
  let S := reserved R
  let F := (freeRadii m D).toFinset
  have Global := (slots_real_of_model G D H).2
  obtain ⟨N,W⟩ := Global
  rw [activeAll_groups] at N W
  have Dis : Disjoint S p.toFinset := Finset.disjoint_left.mpr
    (fun i I J => W i (List.mem_toFinset.mp J) I)
  have Other : Disjoint F (S∪p.toFinset) := Finset.disjoint_left.mpr (by
    intro a A T
    have U := (freeRadii_mem D R a).mp (List.mem_toFinset.mp A)
    exact (Finset.mem_union.mp T).elim U.2 (fun t => U.1 (List.mem_toFinset.mp t)))
  have All : F∪(S∪p.toFinset)=Finset.univ := by
    ext v
    simp only [F,List.mem_toFinset,freeRadii_mem D R,Finset.mem_union,Finset.mem_univ]
    by_cases P : v∈p
    · simp [P,p]
    · by_cases Q : v∈S <;> simp [P,Q,p,S]
  have E := congrArg mass All
  rw [mass_union Other,mass_union Dis] at E
  have T : mass (Finset.univ : RSet m) = m^2 := total_capacity m
  rw [T] at E
  change charges (freeRadii m D) + mass S + charges p = m^2
  have NP : p.Nodup := N
  rw [charges_toFinset _ (freeRadii_nodup D),charges_toFinset _ NP]
  exact (Nat.add_assoc _ _ _).trans E

theorem oneTail_enough (D : Payload C) (H : D.valid G m) (HC : C∈choices h c)
    (Tail : C.cut+1=c) {e : Fin c} (Pos : C.order.idxOf e=C.cut) :
    G.gapLength m (decodedSources G D H) [] e ≤ charges (freeRadii m D) := by
  obtain ⟨_,P,_⟩ := choice_valid HC
  obtain ⟨Vals,R,X,I,_,Gap⟩ := payload_intlayout G D H
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  let g := gapVal G C.tag x r
  have V : D.r = fun i => (r i:ℤ) := funext fun i => (Vals i).2.symm
  have Es : C.order.map D.d = (C.order.map g).map Int.ofNat := by
    rw [List.map_map]
    exact congrArg (fun F => C.order.map F) (funext Gap)
  have OL : C.order.length=c := by simpa using P.length_eq
  have U : (C.order.drop C.cut).length=1 := by simp [OL]; omega
  obtain ⟨a,A⟩ := List.length_eq_one_iff.mp U
  have Q : (C.order.drop C.cut)[0]?=some e := by
    rw [List.getElem?_drop,Nat.add_zero,← Pos,List.getElem?_idxOf (P.symm.subset (List.mem_finRange e))]
  have Z : a=e := by simpa [A] using Q
  subst a
  have Budget := H.2.2.2.2.2
  rw [Es,← List.map_drop,sum_ofNat,← List.map_drop,A,V,← reserved_mass R I,← decodedRows_charge G D H] at Budget
  have K := freeRadii_total G D H
  have Ready (s : G.Source) (S : s∈decodedSources G D H) : s.r<m := by
    obtain ⟨i,rfl⟩ := (decodedSources_mem G D H s).mp S
    exact R i
  have Gp : g e = G.gapLength m (decodedSources G D H) [] e :=
    gapExpr_exact G (layout C.tag) (layoutVal x r) (layout_valid G X) m Ready e
  rw [← Gp]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at Budget
  change (g e:ℤ) + (mass (reserved R):ℤ) + (charges (decodedGroups m D).flatten:ℤ) ≤ (m:ℤ)^2 at Budget
  have KZ : (charges (freeRadii m D):ℤ) + (mass (reserved R):ℤ) +
      (charges (decodedGroups m D).flatten:ℤ) = (m:ℤ)^2 := by exact_mod_cast K
  omega

theorem soleTail_assignment (D : Payload C) (H : D.valid G m)
    (HC : C∈choices h c) (Tail : C.cut+1=c) :
    G.ListAssignment (decodedSources G D H) (tailOwner m D) := by
  obtain ⟨_,P,_⟩ := choice_valid HC
  obtain ⟨_,R,X,I,Good,_⟩ := payload_intlayout G D H
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  let ss := decodedSources G D H
  let g := gapVal G C.tag x r
  let groups := decodedGroups m D
  have OL : C.order.length=c := by simpa using P.length_eq
  have OI (e : Fin c) : C.order.idxOf e<c := by
    have L : C.order.idxOf e<C.order.length :=
      List.idxOf_lt_length_iff.mpr (P.symm.subset (List.mem_finRange e))
    simpa only [OL] using L
  have L : groups.length=C.cut := decoded_group_len G D H
  have E (e : Fin c) (A : C.order.idxOf e<C.cut) :
      tailOwner m D e=groups[C.order.idxOf e]'(by rw [L]; exact A) := by
    have W : C.order.idxOf e<(decodedGroups m D).length := by change _<groups.length; rwa [L]
    rw [tailOwner,if_pos A]
    exact congrArg (fun (u : Option (List (Fin m))) => u.getD [])
      (getElem?_pos (decodedGroups m D) (C.order.idxOf e) W)
  have sameIndex (e f : Fin c) (H : C.order.idxOf e=C.order.idxOf f) : e=f := by
    have J := congrArg (fun n : ℕ => C.order[n]?) H
    simpa [List.getElem?_idxOf,P.symm.subset (List.mem_finRange e),P.symm.subset (List.mem_finRange f)] using J
  obtain ⟨N,Safe⟩ := (slots_real_of_model G D H).2
  rw [activeAll_groups] at N Safe
  have Split := List.nodup_flatten.mp N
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
  · intro e i II s S eq
    obtain ⟨a,rfl⟩ := (Members s).mp S
    have RR : i∈reserved R := Finset.mem_image.mpr ⟨a,Finset.mem_univ _,Fin.ext eq⟩
    by_cases U : C.order.idxOf e<C.cut
    · rw [E e U] at II
      exact Safe i (List.mem_flatten_of_mem (List.getElem_mem _) II) RR
    · rw [tailOwner,if_neg U] at II
      exact ((freeRadii_mem D R i).mp II).2 RR
  · intro e f i EI FI
    by_cases U : C.order.idxOf e<C.cut <;> by_cases W : C.order.idxOf f<C.cut
    · rw [E e U] at EI
      rw [E f W] at FI
      apply sameIndex
      rcases lt_trichotomy (C.order.idxOf e) (C.order.idxOf f) with A|A|A
      · exact False.elim ((List.disjoint_left.mp ((List.pairwise_iff_getElem.mp Split.2) _ _ _ _ A)) EI FI)
      · exact A
      · exact False.elim ((List.disjoint_left.mp ((List.pairwise_iff_getElem.mp Split.2) _ _ _ _ A)) FI EI)
    · rw [E e U] at EI
      rw [tailOwner,if_neg W] at FI
      exact False.elim (((freeRadii_mem D R i).mp FI).1 (List.mem_flatten_of_mem (List.getElem_mem _) EI))
    · rw [tailOwner,if_neg U] at EI
      rw [E f W] at FI
      exact False.elim (((freeRadii_mem D R i).mp EI).1 (List.mem_flatten_of_mem (List.getElem_mem _) FI))
    · have A := OI e
      have B := OI f
      exact sameIndex _ _ (by omega)
  · intro e
    by_cases U : C.order.idxOf e<C.cut
    · rw [tailOwner,if_pos U]
      have HH : C.order.idxOf e < (branchCaps m c C.q C.cut).length := by
        simpa [branchCaps,Policy.headCaps_length] using U
      have J := slotChecks_at (slots_real_of_model G D H).1 (C.order.idxOf e) HH
      have Gp : g e = G.gapLength m ss [] e :=
        gapExpr_exact G (layout C.tag) (layoutVal x r) (layout_valid G X) m Ready e
      rw [← Gp]
      change g e≤charges (decodedOwner m D e)
      have I0 := P.symm.subset (List.mem_finRange e)
      have ZZ : ((decodedGroups m D)[C.order.idxOf e]?).getD [] =
          active (((decodedRows m D)[C.order.idxOf e]?).getD []) := by
        simp only [decodedGroups,List.getElem?_map]
        cases (decodedRows m D)[C.order.idxOf e]? <;> rfl
      simpa only [decodedOwner,ZZ,List.getElem?_map,List.getElem?_idxOf I0, Option.map_some,Option.getD_some] using J
    · rw [tailOwner,if_neg U]
      have A := OI e
      exact oneTail_enough G D H HC Tail (by omega)
  · intro e
    by_cases U : C.order.idxOf e<C.cut
    · rw [E e U]; exact Split.1 _ (List.getElem_mem _)
    · rw [tailOwner,if_neg U]; exact freeRadii_nodup D

#print axioms soleTail_assignment
end BurningVerified.Symbolic.Compact
