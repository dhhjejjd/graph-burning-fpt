import ThinMatrix

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c))

theorem decoded_plan (default : G.Home) {C : Choice h c (dim G)} (D : Payload C)
    (OK : Payload.valid G (m:=m) D) (HC : C∈choices G) :
    ∃ (B : Fin m→G.Home) (S : Finset (Fin m)) (O : Fin c→Finset (Fin m))
      (R : ∀ i, (D.r i).toNat<m),
      G.GeometricForm B S O ∧
      (∀ i, ∃ X : ∀ e, C.tag i=.inr e → (D.x i).toNat<G.len e,
        radiusAt R i∈S ∧ B (radiusAt R i)=interpret G (C.tag i) (D.x i).toNat X) ∧
      (∀ j, D.d j=(G.gapLength m (G.specialSources B S) [] (edgeAt G j):ℤ)) ∧
      (∀ e, G.len e≤1 → O e=∅) := by
  classical
  obtain ⟨Q,_,P,_⟩ := (choices_spec G C).mp HC
  obtain ⟨⟨POS,Gd,Gap⟩,Al⟩ := OK
  obtain ⟨V,R,H,_,_,I⟩ := positions_nat G POS
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  let S := reserved R
  let B : Fin m→G.Home := fun j =>
    if E : ∃ i, radiusAt R i=j then homeAt G H (Classical.choose E) else default
  have BS (i : Fin C.q) : B (radiusAt R i)=homeAt G H i := by
    have E : ∃ j, radiusAt R j=radiusAt R i := ⟨i,rfl⟩
    simp only [B,dif_pos E]
    exact congrArg _ (I (congrArg Fin.val (Classical.choose_spec E)))
  have RA : D.r=(fun i => (r i:ℤ)) := funext fun i => (V i).2.symm
  have DA : D.d=(fun j => (gap G C.tag x r j:ℤ)) := funext Gap
  rw [RA,DA] at Al
  have Fit := fit_of_alloc R I P Al
  have Geo := (layout_good_iff G H R I Q B BS).mp Gd
  have Dem := layout_thin_gaps G H R B BS
  have Main := (gap_order_iff G C.tag x r S).mp ((Corridors.affineFeasible_iff S _).mp Fit)
  rw [Dem] at Main
  obtain ⟨O,K⟩ := (G.fixed_geometry_thin_iff B S).mpr ⟨Geo,Main⟩
  let W : Fin c→Finset (Fin m) := fun e => if 1<G.len e then O e else ∅
  refine ⟨B,S,W,R,⟨K.small,K.marks,K.contact,?_,?_,?_⟩,?_,?_,?_⟩
  · intro e
    by_cases E : 1<G.len e <;> simp [W,E,K.avoids]
  · intro e f N
    by_cases E : 1<G.len e <;> by_cases F : 1<G.len f <;> simp [W,E,F,K.separate e f N]
  · intro e
    by_cases E : 1<G.len e
    · simpa [W,E] using K.enough e
    · simp [W,E,G.gap_short (m:=m) _ e E]
  · intro i
    exact ⟨H i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,BS i⟩
  · intro j
    have L := layout_gaps G H R B BS
    have E := congrArg (fun data : List ℕ => data[(edgeAt G j).val]?) L
    have J : gap G C.tag x r j=G.gapLength m (G.specialSources B S) [] (edgeAt G j) := by
      simpa [gap,gapVal,List.getElem?_ofFn,(edgeAt G j).isLt] using E
    exact (Gap j).trans (congrArg Int.ofNat J)
  · intro e E
    simp [W,show ¬1<G.len e by omega]

theorem decode_legal (default : G.Home) {j : ℕ} {model : List ℤ}
    {D : Σ C : Choice h c (dim G), Payload C} (A : decode G m j model=some D) :
    ∃ t≤m, ∃ history, Legal G.Edge t history ∧ ∀ v, Burned G.Edge t history v := by
  obtain ⟨C,H⟩ := decode_valid G A
  obtain ⟨B,S,O,_,P,_,_,_⟩ := decoded_plan G default D.2 H (List.mem_of_getElem? C)
  exact G.geometric_form_legal default.loc B S O P

theorem legal_has_model (default : G.Home)
    (legal : ∃ t≤m, ∃ history, Legal G.Edge t history ∧ ∀ v, Burned G.Edge t history v) :
    ∃ j model D, decode G m j model=some D := by
  classical
  obtain ⟨B,S,K,F,A⟩ := (G.corridor_burning_thin_iff default.loc).mp legal
  let j := S.equivFin.symm
  let U : Fin S.card→G.Home := fun i => B (j i).val
  let t := fun i => homeTag G (U i)
  let x := fun i => homeCoord G (U i)
  let r := fun i => (j i).val.val
  have H : coordsValid G t x := fun i => (interpret_original G (U i)).choose
  have M : t∈thinLayouts G S.card := (mem_thinLayouts G t).mpr
    (fun i => interior_tag_mem G (U i) (K (j i).val))
  have X : strictCoord t x := fun i => interior_coord_pos G (U i) (K (j i).val)
  have Cn : cleanNat t x := by
    intro i a E
    change homeTag G (U i)=.inl a at E
    change homeCoord G (U i)=0
    cases I : U i with
    | mark => rfl
    | inside e k K => simp [I,homeTag] at E
  have BS0 (i : Fin S.card) : homeAt G H i=U i :=
    (interpret_original G (U i)).choose_spec
  have R : ∀ i, r i<m := fun i => (j i).val.isLt
  have I : Function.Injective r := fun a b E => j.injective (Subtype.ext (Fin.ext E))
  have BS (i : Fin S.card) : B (radiusAt R i)=homeAt G H i := (BS0 i).symm
  have RS : reserved R=S := by
    ext y
    simp only [reserved,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact (j i).property
    · intro Y
      refine ⟨S.equivFin ⟨y,Y⟩,?_⟩
      exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨y,Y⟩)
  have LG : layoutGood G t x r := (layout_good_iff G H R I F.1 B BS).mpr (RS.symm ▸ F)
  have AA := (gap_order_iff G t x r (reserved R)).mpr (by rwa [layout_thin_gaps G H R B BS,RS])
  have FF := (Corridors.affineFeasible_iff (reserved R) _).mpr AA
  obtain ⟨order,k,KP,xs,Op,AO⟩ := alloc_of_fit R I FF
  let C : Choice h c (dim G) := ⟨S.card,t,order,k⟩
  have CM : C∈choices G := (choices_spec G C).mpr ⟨F.1,M,Op,KP⟩
  obtain ⟨idx,J⟩ := List.mem_iff_getElem?.mp CM
  have Pos : Positions G m C.tag (fun i => x i) (fun i => r i) :=
    positions_cast G R I H X Cn
  obtain ⟨model,Hm⟩ := case_complete G (C:=C) Pos LG AO
  exact ⟨idx,model,⟨C,decodeCase G m C model⟩,by simp [decode,J,Hm]⟩

theorem corridor_matrix_iff (default : G.Home) :
    (∃ t≤m, ∃ history, Legal G.Edge t history ∧ ∀ v, Burned G.Edge t history v) ↔
    ∃ (j : ℕ) (model : List ℤ), ∃ A, (emit G m)[j]?=some A ∧ check A model=true := by
  constructor
  · intro H
    obtain ⟨j,model,D,E⟩ := legal_has_model G default H
    exact ⟨j,model,(decode_exists_iff G).mp ⟨D,E⟩⟩
  · rintro ⟨j,model,H⟩
    obtain ⟨D,E⟩ := (decode_exists_iff G).mpr H
    exact decode_legal G default E

theorem connected_matrix_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) (conn : A.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex≃V,
      0<h ∧ (∀ a b, C.Edge a b ↔ A.Adj (iso a) (iso b)) ∧
      (∀ ir : ∀ x, ¬C.Edge x x, dim C+(C.nativeMarkLeaves ir).card≤
        LeafBounds.maxLeaves A+(C.shortComponents-1)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal A.Adj t history ∧ ∀ v, Burned A.Adj t history v) ↔
        ∃ (j : ℕ) (model : List ℤ), ∃ F, (emit C m)[j]?=some F ∧ check F model=true := by
  obtain ⟨h,c,C,iso,N,_,_,_,K,E,_⟩ := LeafBounds.connected_thin_normal_form A conn
  refine ⟨h,c,C,iso,N,E,?_,?_⟩
  · intro ir
    simpa [dim,longIds_length] using K ir
  · intro m
    exact (burns_iff_equiv iso E m).symm.trans (corridor_matrix_iff C (.mark ⟨0,N⟩))

#print axioms decoded_plan
#print axioms legal_has_model
#print axioms connected_matrix_iff
end BurningVerified.Symbolic.Thin
