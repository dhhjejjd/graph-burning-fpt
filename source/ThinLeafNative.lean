import ThinLeafQuot

namespace BurningVerified.Corridors
open SimpleGraph

variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))
noncomputable section
open Classical in
def nativeMarkLeaves (ir : ∀ x, ¬G.Edge x x) : Finset (Fin h) :=
  Finset.univ.filter fun a => (G.fullGraph ir).degree (.inl a)=1

theorem native_and_long_leaves_of_kept (ir : ∀ x, ¬G.Edge x x) (S : Finset (Fin c))
    (H : (G.cutGraph ir S).Connected) :
    G.longCount+(G.nativeMarkLeaves ir).card ≤ LeafBounds.maxLeaves (G.fullGraph ir)+S.card := by
  classical
  let I := (Finset.univ : Finset G.Long).filter (fun e => e.val∈S)
  let J := (Finset.univ : Finset G.Long).filter (fun e => e.val∉S)
  have D : I.card+J.card=G.longCount := by
    simpa [I,J,longCount] using (Finset.univ : Finset G.Long).card_filter_add_card_filter_not
      (fun e => e.val∈S)
  have Icap : I.card≤S.card := by
    rw [← Finset.card_image_of_injective I Subtype.val_injective]
    apply Finset.card_le_card
    intro e E
    obtain ⟨y,Y,rfl⟩ := Finset.mem_image.mp E
    exact (Finset.mem_filter.mp Y).2
  obtain ⟨T,K,C⟩ := H.exists_isTree_le
  have TK := K.trans (G.cutGraph_le ir S)
  let W := J.image G.cutLeaf
  let N := (G.nativeMarkLeaves ir).image (Sum.inl : Fin h→G.Vertex)
  have Wsub : W⊆LeafBounds.leafVertices T := by
    intro v V
    obtain ⟨e,E,rfl⟩ := Finset.mem_image.mp V
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ?_⟩
    have ⟨z,Z,Unique⟩ := G.cutLeaf_unique ir S e (Finset.mem_filter.mp E).2
    have N : G.cutLeaf e≠z := Z.ne
    obtain ⟨r⟩ := C.connected.preconnected (G.cutLeaf e) z
    cases r with
    | nil => exact (N rfl).elim
    | cons a rest =>
      have Q := Unique _ (K a)
      exact ⟨z,Q ▸ a,fun _ B => Unique _ (K B)⟩
  have Nsub : N⊆LeafBounds.leafVertices T := by
    intro v V
    obtain ⟨a,E,rfl⟩ := Finset.mem_image.mp V
    have O : (G.fullGraph ir).degree (.inl a)=1 := (Finset.mem_filter.mp E).2
    obtain ⟨z,Z,_⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp O
    let _ : Nontrivial G.Vertex := nontrivial_of_ne _ _ Z.ne
    have P := C.connected.preconnected.degree_pos_of_nontrivial (.inl a)
    have Q : T.degree (.inl a)≤(G.fullGraph ir).degree (.inl a) := T.degree_le_of_le TK
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have sep : Disjoint W N := by
    apply Finset.disjoint_left.mpr
    intro v HW HN
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp HW
    obtain ⟨a,_,A⟩ := Finset.mem_image.mp HN
    cases A
  have Jcap : J.card+(G.nativeMarkLeaves ir).card≤LeafBounds.leaves T := by
    have U := Finset.card_le_card (Finset.union_subset Wsub Nsub)
    rwa [Finset.card_union_of_disjoint sep,Finset.card_image_of_injective J G.cutLeaf_injective,
      Finset.card_image_of_injective (G.nativeMarkLeaves ir) Sum.inl_injective] at U
  have M := LeafBounds.maxLeaves_upper (G.fullGraph ir) T TK C
  omega

theorem longCount_native_shortComponents (ir : ∀ x, ¬G.Edge x x) (H : (G.fullGraph ir).Connected) :
    G.longCount+(G.nativeMarkLeaves ir).card≤LeafBounds.maxLeaves (G.fullGraph ir)+(G.shortComponents-1) := by
  classical
  have B := G.support_connected ir H
  obtain ⟨T,A,Ttree⟩ := (G.links_connected B).exists_isTree_le
  obtain ⟨S,SC,J⟩ := G.select_links T A
  have Cut := G.cut_connected ir S (T:=G.keptSupport S) le_rfl
    (G.keptSupport_connected S T J Ttree.connected B.nonempty)
  have X := G.native_and_long_leaves_of_kept ir S Cut
  have N := Ttree.card_edgeFinset
  change _+1=G.shortComponents at N
  omega

#print axioms longCount_native_shortComponents
end
end BurningVerified.Corridors
