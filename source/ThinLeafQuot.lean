import ThinLeaf
open SimpleGraph

namespace BurningVerified.Corridors
variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))
noncomputable section

def shortGraph : SimpleGraph (Fin h) := G.supportGraph (fun e => G.len e≤1)
abbrev ShortComponent := G.shortGraph.ConnectedComponent
def shortClass : Fin h→G.ShortComponent := G.shortGraph.connectedComponentMk
noncomputable instance shortFinite : Fintype G.ShortComponent := Fintype.ofFinite _
noncomputable def shortComponents : ℕ := Fintype.card G.ShortComponent

theorem shortComponents_le : G.shortComponents≤h := by
  have P : Function.Surjective G.shortClass := Quot.mk_surjective
  have W := Fintype.card_le_of_surjective G.shortClass P
  simpa [shortComponents] using W

def links (P : Fin c→Prop) : SimpleGraph G.ShortComponent where
  Adj a b := a≠b ∧ ∃ e, P e ∧
    ((a=G.shortClass (G.left e) ∧ b=G.shortClass (G.right e)) ∨
     (b=G.shortClass (G.left e) ∧ a=G.shortClass (G.right e)))
  symm := ⟨by
    rintro a b ⟨N,e,W,Z⟩
    exact ⟨N.symm,e,W,Z.symm⟩⟩
  loopless := ⟨fun _ Z => Z.1 rfl⟩

theorem links_connected (C : (G.supportGraph (fun _ => True)).Connected) :
    (G.links (fun _ => True)).Connected := by
  let _ : Nonempty G.ShortComponent := C.nonempty.map G.shortClass
  refine ⟨?_⟩
  apply SimpleGraph.ConnectedComponent.ind₂
  intro a b
  obtain ⟨w⟩ := C.preconnected a b
  induction w with
  | nil => rfl
  | @cons u v w J _ I =>
    have R : (G.links (fun _ => True)).Reachable (G.shortClass u) (G.shortClass v) := by
      by_cases E : G.shortClass u=G.shortClass v
      · rw [E]
      · obtain ⟨_,e,U,Z⟩ := J
        apply SimpleGraph.Adj.reachable (G:=G.links (fun _ => True))
        refine ⟨E,e,U,?_⟩
        rcases Z with Z|Z
        · exact Or.inl ⟨congrArg G.shortClass Z.1,congrArg G.shortClass Z.2⟩
        · exact Or.inr ⟨congrArg G.shortClass Z.1,congrArg G.shortClass Z.2⟩
    exact R.trans I

open scoped Sym2 in
theorem select_links (T : SimpleGraph G.ShortComponent) [DecidableRel T.Adj]
    (A : T≤G.links (fun _ => True)) :
    ∃ S : Finset (Fin c), S.card≤T.edgeFinset.card ∧ T≤G.links (fun e => e∈S) := by
  classical
  have P (p : T.edgeFinset) : ∃ e, s(G.shortClass (G.left e),G.shortClass (G.right e))=p.val := by
    obtain ⟨⟨a,b⟩,E⟩ := Sym2.mk_surjective p.val
    have H : T.Adj a b := by
      apply T.mem_edgeSet.mp
      rw [show s(a,b)=p.val from E]
      exact mem_edgeFinset.mp p.property
    obtain ⟨_,e,_,Z|Z⟩ := A H
    · exact ⟨e,(Sym2.eq_iff.mpr (Or.inl ⟨Z.1.symm,Z.2.symm⟩)).trans E⟩
    · exact ⟨e,(Sym2.eq_iff.mpr (Or.inr ⟨Z.1.symm,Z.2.symm⟩)).trans E⟩
  let S := T.edgeFinset.attach.image fun p => (P p).choose
  refine ⟨S,Finset.card_image_le.trans_eq Finset.card_attach,?_⟩
  intro a b H
  let p : T.edgeFinset := ⟨s(a,b),mem_edgeFinset.mpr (T.mem_edgeSet.mpr H)⟩
  let e := (P p).choose
  have E : e∈S := Finset.mem_image.mpr ⟨p,Finset.mem_attach _ _,rfl⟩
  have F : s(G.shortClass (G.left e),G.shortClass (G.right e))=s(a,b) := (P p).choose_spec
  exact ⟨H.ne,e,E,(Sym2.eq_iff.mp F.symm).imp id And.symm⟩

def keptSupport (S : Finset (Fin c)) : SimpleGraph (Fin h) :=
  G.supportGraph (fun e => e∈S ∨ G.len e≤1)

theorem keptSupport_connected (S : Finset (Fin c)) (T : SimpleGraph G.ShortComponent)
    (J : T≤G.links (fun e => e∈S)) (C : T.Connected)
    (M : Nonempty (Fin h)) : (G.keptSupport S).Connected := by
  let _ := M
  have H : G.shortGraph≤G.keptSupport S := by
    rintro a b ⟨N,e,P,Z⟩
    exact ⟨N,e,Or.inr P,Z⟩
  have same (a b : Fin h) (E : G.shortClass a=G.shortClass b) :
      (G.keptSupport S).Reachable a b :=
    (SimpleGraph.ConnectedComponent.exact E).map (SimpleGraph.Hom.ofLE H)
  have lift {p q : G.ShortComponent} (w : T.Walk p q) :
      ∀ a b : Fin h, G.shortClass a=p → G.shortClass b=q → (G.keptSupport S).Reachable a b := by
    induction w with
    | nil =>
      intro a b A B
      exact same _ _ (A.trans B.symm)
    | @cons p q r edge _ I =>
      intro a b A B
      obtain ⟨N,e,E,Z|Z⟩ := J edge
      · have D : G.left e≠G.right e := fun F => N (Z.1.trans ((congrArg G.shortClass F).trans Z.2.symm))
        have V : (G.keptSupport S).Adj (G.left e) (G.right e) := ⟨D,e,Or.inl E,Or.inl ⟨rfl,rfl⟩⟩
        exact (same a _ (A.trans Z.1)).trans (V.reachable.trans (I _ b Z.2.symm B))
      · have D : G.left e≠G.right e := fun F => N (Z.2.trans ((congrArg G.shortClass F.symm).trans Z.1.symm))
        have V : (G.keptSupport S).Adj (G.left e) (G.right e) := ⟨D,e,Or.inl E,Or.inl ⟨rfl,rfl⟩⟩
        exact (same a _ (A.trans Z.2)).trans (V.reachable.symm.trans (I _ b Z.1.symm B))
  refine ⟨fun a b => ?_⟩
  obtain ⟨w⟩ := C.preconnected (G.shortClass a) (G.shortClass b)
  exact lift w a b rfl rfl

/-- Dense edges between marked vertices are retained in the metric
    but can save selected long links, not increase the demand count bound. -/
theorem longCount_shortComponents (ir : ∀ x, ¬G.Edge x x) (H : (G.fullGraph ir).Connected) :
    G.longCount≤LeafBounds.maxLeaves (G.fullGraph ir)+(G.shortComponents-1) := by
  classical
  have B := G.support_connected ir H
  obtain ⟨T,A,Ttree⟩ := (G.links_connected B).exists_isTree_le
  obtain ⟨S,SC,J⟩ := G.select_links T A
  have Cut := G.cut_connected ir S (T:=G.keptSupport S) le_rfl
    (G.keptSupport_connected S T J Ttree.connected B.nonempty)
  have X := G.long_leaves_of_kept ir S Cut
  have N := Ttree.card_edgeFinset
  change _+1=G.shortComponents at N
  omega

#print axioms longCount_shortComponents
end
end BurningVerified.Corridors
