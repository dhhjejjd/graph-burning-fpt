import ThinCorridor
import LeafBoundary

namespace BurningVerified.Corridors
open SimpleGraph
variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))
noncomputable section

def fullGraph (ir : ∀ x, ¬G.Edge x x) : SimpleGraph G.Vertex :=
  ⟨G.Edge, ⟨G.edgeSymm⟩, ⟨ir⟩⟩

def kept (S : Finset (Fin c)) (e : Fin c) (x : ℕ) : Prop :=
  e∈S ∨ G.len e≤1 ∨ 0<x

/-- Cutting only the first edge of each nonselected long corridor leaves
    all its vertices connected to its right endpoint. -/
def cutAdj (S : Finset (Fin c)) (u v : G.Vertex) : Prop :=
  ∃ (e : Fin c) (x : ℕ), x<G.len e ∧ G.kept S e x ∧
    ((u=G.site e x ∧ v=G.site e (x+1)) ∨ (v=G.site e x ∧ u=G.site e (x+1)))

theorem cutAdj_full {S : Finset (Fin c)} {u v : G.Vertex} (H : G.cutAdj S u v) : G.Edge u v := by
  obtain ⟨e,x,L,_,A|A⟩ := H
  · rw [A.1,A.2]; exact .fwd _ _ L
  · rw [A.2,A.1]; exact .bwd _ _ L

def cutGraph (ir : ∀ x, ¬G.Edge x x) (S : Finset (Fin c)) : SimpleGraph G.Vertex where
  Adj := G.cutAdj S
  symm := ⟨by
    rintro u v ⟨e,x,L,K,P⟩
    exact ⟨e,x,L,K,P.symm⟩⟩
  loopless := ⟨fun u E => ir u (G.cutAdj_full E)⟩

theorem cutGraph_le (ir : ∀ x, ¬G.Edge x x) (S : Finset (Fin c)) :
    G.cutGraph ir S ≤ G.fullGraph ir := fun _ _ => G.cutAdj_full

def supportGraph (P : Fin c→Prop) : SimpleGraph (Fin h) where
  Adj a b := a≠b ∧ ∃ e, P e ∧
    ((a=G.left e ∧ b=G.right e) ∨ (b=G.left e ∧ a=G.right e))
  symm := ⟨by
    rintro a b ⟨N,e,W,Z⟩
    exact ⟨N.symm,e,W,Z.symm⟩⟩
  loopless := ⟨fun _ A => A.1 rfl⟩

def markOf : G.Vertex→Fin h
  | .inl a => a
  | .inr ⟨e,_⟩ => G.right e

theorem markOf_site_pos (e : Fin c) (x : ℕ) (H : 0<x) :
    G.markOf (G.site e x)=G.right e := by
  rw [site,dif_neg (show ¬x=0 by omega)]
  split <;> rfl

theorem markOf_edge {u v : G.Vertex} (E : G.Edge u v) :
    (G.supportGraph (fun _ => True)).Reachable (G.markOf u) (G.markOf v) := by
  have A (e : Fin c) (x : ℕ) : (G.supportGraph (fun _ => True)).Reachable
      (G.markOf (G.site e x)) (G.markOf (G.site e (x+1))) := by
    rw [G.markOf_site_pos e (x+1) (by omega)]
    by_cases Z : x=0
    · subst x
      simp only [site_zero,markOf]
      by_cases L : G.left e=G.right e
      · rw [L]
      · exact SimpleGraph.Adj.reachable (G:=G.supportGraph (fun _ => True)) ⟨L,e,trivial,Or.inl ⟨rfl,rfl⟩⟩
    · rw [G.markOf_site_pos e x (by omega)]
  cases E with
  | fwd e x L => exact A e x
  | bwd e x L => exact (A e x).symm

theorem support_connected (ir : ∀ x, ¬G.Edge x x) (H : (G.fullGraph ir).Connected) :
    (G.supportGraph (fun _ => True)).Connected := by
  let _ : Nonempty (Fin h) := H.nonempty.map G.markOf
  refine ⟨?_⟩
  intro a b
  obtain ⟨w⟩ := H.preconnected (.inl a) (.inl b)
  have W {u v : G.Vertex} (r : (G.fullGraph ir).Walk u v) :
      (G.supportGraph (fun _ => True)).Reachable (G.markOf u) (G.markOf v) := by
    induction r with
    | nil => rfl
    | cons E _ I => exact (G.markOf_edge E).trans I
  exact W w

theorem cut_walk (ir : ∀ x, ¬G.Edge x x) (S : Finset (Fin c)) (e : Fin c) (x l : ℕ)
    (L : x+l≤G.len e) (K : G.kept S e x) :
    (G.cutGraph ir S).Reachable (G.site e x) (G.site e (x+l)) := by
  induction l generalizing x with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ l I =>
    have A : (G.cutGraph ir S).Adj (G.site e x) (G.site e (x+1)) :=
      ⟨e,x,by omega,K,Or.inl ⟨rfl,rfl⟩⟩
    have B := I (x+1) (by omega) (Or.inr (Or.inr (by omega)))
    rw [show x+(l+1)=(x+1)+l by omega]
    exact A.reachable.trans B

theorem cut_reaches_mark (ir : ∀ x, ¬G.Edge x x) (S : Finset (Fin c)) (v : G.Vertex) :
    (G.cutGraph ir S).Reachable v (.inl (G.markOf v)) := by
  rcases v with a|⟨e,j⟩
  · rfl
  · have A := j.isLt
    have R := G.cut_walk ir S e (j.val+1) (G.len e-(j.val+1))
      (by omega) (Or.inr (Or.inr (by omega)))
    simpa [show j.val+1+(G.len e-(j.val+1))=G.len e by omega,site_inner,markOf] using R

theorem cut_connected (ir : ∀ x, ¬G.Edge x x) (S : Finset (Fin c))
    {T : SimpleGraph (Fin h)} (K : T≤G.supportGraph (fun e => e∈S ∨ G.len e≤1))
    (C : T.Connected) : (G.cutGraph ir S).Connected := by
  let _ : Nonempty G.Vertex := C.nonempty.map Sum.inl
  refine ⟨?_⟩
  intro u v
  have W {a b : Fin h} (r : T.Walk a b) :
      (G.cutGraph ir S).Reachable (.inl a) (.inl b) := by
    induction r with
    | nil => rfl
    | @cons u v w A _ I =>
      obtain ⟨_,e,E,Z⟩ := K A
      have R := G.cut_walk ir S e 0 (G.len e) (by simp) (E.elim Or.inl (fun x => Or.inr (Or.inl x)))
      rw [Nat.zero_add,site_zero,site_end] at R
      have U : (G.cutGraph ir S).Reachable (Sum.inl u) (Sum.inl v) := by
        rcases Z with Z|Z
        · rw [Z.1,Z.2]; exact R
        · rw [Z.2,Z.1]; exact R.symm
      exact U.trans I
  obtain ⟨r⟩ := C.preconnected (G.markOf u) (G.markOf v)
  exact (G.cut_reaches_mark ir S u).trans ((W r).trans (G.cut_reaches_mark ir S v).symm)

theorem site_eq_inner_iff (f e : Fin c) (x : ℕ) (j : Fin (G.len e-1)) :
    G.site f x=.inr ⟨e,j⟩ ↔ f=e ∧ x=j.val+1 := by
  constructor
  · unfold site
    split
    · simp
    · rename_i P
      split
      · intro Z
        have E := Sum.inr.inj Z
        have J : f=e := congrArg Sigma.fst E
        have X := congrArg (fun a : Σ e : Fin c, Fin (G.len e-1) => a.2.val) E
        exact ⟨J,by simp only at X; omega⟩
      · simp
  · rintro ⟨rfl,rfl⟩
    exact G.site_inner _ _

def cutLeaf (e : G.Long) : G.Vertex :=
  .inr ⟨e.val,⟨0,by have H := e.property; omega⟩⟩

theorem cutLeaf_injective : Function.Injective G.cutLeaf := by
  intro a b E
  exact Subtype.ext (congrArg Sigma.fst (Sum.inr.inj E))

theorem cutLeaf_unique (ir : ∀ x, ¬G.Edge x x) (S : Finset (Fin c))
    (e : G.Long) (N : e.val∉S) :
    ∃! w, (G.cutGraph ir S).Adj (G.cutLeaf e) w := by
  have L := e.property
  refine ⟨G.site e.val 2,?_,?_⟩
  · refine ⟨e.val,1,L,Or.inr (Or.inr (by omega)),Or.inl ⟨?_,rfl⟩⟩
    symm
    exact G.site_inner e.val ⟨0,by omega⟩
  · rintro w ⟨f,x,T,K,Z|Z⟩
    · have ⟨E,X⟩ := (G.site_eq_inner_iff f e.val x _).mp Z.1.symm
      subst f
      rw [Z.2,X]
    · have ⟨E,X⟩ := (G.site_eq_inner_iff f e.val (x+1) _).mp Z.2.symm
      subst f
      have A : x=0 := by simp only at X; omega
      exact (K.elim N (fun I => I.elim (by omega) (by omega))).elim


theorem long_leaves_of_kept (ir : ∀ x, ¬G.Edge x x) (S : Finset (Fin c))
    (H : (G.cutGraph ir S).Connected) :
    G.longCount ≤ LeafBounds.maxLeaves (G.fullGraph ir)+S.card := by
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
  have Jcap : J.card≤LeafBounds.leaves T := by
    rw [← Finset.card_image_of_injective J (G.cutLeaf_injective)]
    apply Finset.card_le_card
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
  have M := LeafBounds.maxLeaves_upper (G.fullGraph ir) T (K.trans (G.cutGraph_le ir S)) C
  omega

open scoped Sym2 in
theorem select_support (T : SimpleGraph (Fin h)) [DecidableRel T.Adj] (A : T≤G.supportGraph (fun _ => True)) :
    ∃ S : Finset (Fin c), S.card≤T.edgeFinset.card ∧
      T≤G.supportGraph (fun e => e∈S ∨ G.len e≤1) := by
  classical
  have P (p : T.edgeFinset) : ∃ e, s(G.left e,G.right e)=p.val := by
    obtain ⟨⟨a,b⟩,E⟩ := Sym2.mk_surjective p.val
    have H : T.Adj a b := by
      apply T.mem_edgeSet.mp
      rw [show s(a,b)=p.val from E]
      exact mem_edgeFinset.mp p.property
    obtain ⟨_,e,_,Z|Z⟩ := A H
    · exact ⟨e,(Sym2.eq_iff.mpr (Or.inl ⟨Z.1.symm,Z.2.symm⟩)).trans E⟩
    · exact ⟨e,(Sym2.eq_iff.mpr (Or.inr ⟨Z.1.symm,Z.2.symm⟩)).trans E⟩
  let S := T.edgeFinset.attach.image fun p => (P p).choose
  refine ⟨S,(Finset.card_image_le).trans_eq Finset.card_attach,?_⟩
  intro a b H
  let p : T.edgeFinset := ⟨s(a,b),mem_edgeFinset.mpr (T.mem_edgeSet.mpr H)⟩
  let e := (P p).choose
  have E : e∈S := Finset.mem_image.mpr ⟨p,Finset.mem_attach _ _,rfl⟩
  have F : s(G.left e,G.right e)=s(a,b) := (P p).choose_spec
  exact ⟨H.ne,e,Or.inl E,(Sym2.eq_iff.mp F.symm).imp id And.symm⟩

theorem longCount_leaves (ir : ∀ x, ¬G.Edge x x) (H : (G.fullGraph ir).Connected) :
    G.longCount ≤ LeafBounds.maxLeaves (G.fullGraph ir)+(h-1) := by
  classical
  obtain ⟨T,A,B⟩ := (G.support_connected ir H).exists_isTree_le
  obtain ⟨S,K,J⟩ := G.select_support T A
  have X := G.long_leaves_of_kept ir S (G.cut_connected ir S J B.connected)
  have E := B.card_edgeFinset
  rw [Fintype.card_fin] at E
  omega

#print axioms cut_connected
#print axioms cutLeaf_unique
#print axioms long_leaves_of_kept
#print axioms longCount_leaves
end
end BurningVerified.Corridors
