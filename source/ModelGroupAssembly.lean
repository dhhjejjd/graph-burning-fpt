import ModelHistory

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c}

def groupOwner (groups : List (List (Fin m))) (order : List (Fin c)) (e : Fin c) :
    List (Fin m) := (groups[order.idxOf e]?).getD []

theorem assembled_groups_cover (D : Payload C) (H : D.valid G m)
    (HC : C∈choices h c) (groups : List (List (Fin m))) (L : groups.length=c)
    (N : groups.flatten.Nodup)
    (Free : ∀ i∈groups.flatten, i∉reserved (payload_intlayout G D H).2.1)
    (Enough : ∀ e, gapVal G C.tag (fun i => (D.x i).toNat) (fun i => (D.r i).toNat) e ≤
      charges (groupOwner groups C.order e)) :
    G.ListAssignment (decodedSources G D H) (groupOwner groups C.order) := by
  obtain ⟨_,P,_⟩ := choice_valid HC
  obtain ⟨_,R,X,I,Good,Gap⟩ := payload_intlayout G D H
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  let ss := decodedSources G D H
  let g := gapVal G C.tag x r
  have OL : C.order.length=c := by simpa using P.length_eq
  have OI (e : Fin c) : C.order.idxOf e<c := by
    have M : C.order.idxOf e < C.order.length :=
      List.idxOf_lt_length_iff.mpr (P.symm.subset (List.mem_finRange e))
    simpa only [OL] using M
  have E (e : Fin c) : C.order[C.order.idxOf e]'(by rw [OL]; exact OI e)=e := List.getElem_idxOf _
  have O (e : Fin c) : groupOwner groups C.order e=groups[C.order.idxOf e]'(by rw [L]; exact OI e) := by
    have K : C.order.idxOf e<groups.length := by rw [L]; exact OI e
    exact congrArg (fun (u : Option (List (Fin m))) => u.getD []) (getElem?_pos groups (C.order.idxOf e) K)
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
  · intro e i I s S eq
    obtain ⟨a,rfl⟩ := (Members s).mp S
    have M : i∈groups.flatten := by
      rw [O e] at I
      exact List.mem_flatten_of_mem (List.getElem_mem _) I
    exact Free i M (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,Fin.ext eq⟩)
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
    have Gp : g e = G.gapLength m ss [] e :=
      gapExpr_exact G (layout C.tag) (layoutVal x r) (layout_valid G X) m Ready e
    rw [← Gp]
    exact Enough e
  · intro e
    rw [O e]
    exact Split.1 _ (List.getElem_mem _)

#print axioms assembled_groups_cover
end BurningVerified.Symbolic.Compact
