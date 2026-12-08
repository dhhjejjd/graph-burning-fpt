import ThinCorridor
import CompactSize

namespace BurningVerified.Symbolic
open Corridors
variable {h c m q : ℕ} (G : Corridors (Fin h) (Fin c))

def longIds : List (Fin c) := (List.finRange c).filter fun e => decide (1<G.len e)

theorem mem_longIds (e : Fin c) : e∈longIds G ↔ 1<G.len e := by
  simp [longIds]

theorem longIds_length : (longIds G).length=G.longCount := by
  classical
  have N : (longIds G).Nodup := (List.nodup_finRange c).filter _
  have F : (longIds G).toFinset = Finset.univ.filter (fun e => 1<G.len e) := by
    ext e
    simp [mem_longIds]
  calc
    (longIds G).length = (longIds G).toFinset.card := (List.toFinset_card_of_nodup N).symm
    _ = (Finset.univ.filter fun e => 1<G.len e).card := congrArg Finset.card F
    _ = G.longCount := by rw [Corridors.longCount,Fintype.card_subtype]

def thinTags : List (Tag h c) :=
  (List.finRange h).map Sum.inl ++ (longIds G).map Sum.inr

theorem thinTags_length : (thinTags G).length=h+G.longCount := by
  simp [thinTags,longIds_length]

def thinLayouts : (q : ℕ)→List (Fin q → Tag h c)
  | 0 => [Fin.elim0]
  | q+1 => (thinTags G).flatMap fun a => (thinLayouts q).map (fun f => Fin.cons a f)

theorem mem_thinLayouts (tag : Fin q → Tag h c) :
    tag∈thinLayouts G q ↔ ∀ i, tag i∈thinTags G := by
  induction q with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _
      refine List.mem_singleton.mpr ?_
      funext i
      exact Fin.elim0 i
  | succ q I =>
    simp only [thinLayouts,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨a,A,f,F,rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using A
      · simpa using (I f).mp F j
    · intro P
      exact ⟨tag 0,P 0,tag ∘ Fin.succ,(I _).mpr (fun j => P j.succ),Fin.cons_self_tail tag⟩

theorem thinLayouts_length (q : ℕ) : (thinLayouts G q).length=(h+G.longCount)^q := by
  induction q with
  | zero => rfl
  | succ q I =>
    simp only [thinLayouts]
    rw [flat_length_const _ _ _ (fun a _ => by simp only [List.length_map]; exact I)]
    rw [thinTags_length,pow_succ,Nat.mul_comm]

def strictCoord (tag : Fin q → Tag h c) (x : Fin q → ℕ) : Prop :=
  ∀ i e, tag i=.inr e → 0<x i

theorem interpret_interior (a : Tag h c) (x : ℕ)
    (H : ∀ e, a=.inr e → x<G.len e) (X : ∀ e, a=.inr e → 0<x) :
    G.InteriorHome (interpret G a x H) := by
  cases a with
  | inl z => trivial
  | inr e => exact X e rfl

theorem homeAt_interior {tag : Fin q→Tag h c} {x : Fin q→ℕ}
    (H : coordsValid G tag x) (X : strictCoord tag x) (i : Fin q) :
    G.InteriorHome (homeAt G H i) :=
  interpret_interior G (tag i) (x i) (H i) (X i)

theorem interior_tag_mem (home : G.Home) (P : G.InteriorHome home) :
    homeTag G home∈thinTags G := by
  cases home with
  | mark a => simp [homeTag,thinTags]
  | inside e x D =>
    have K : 0<x := P
    simp [homeTag,thinTags,mem_longIds,show 1<G.len e by omega]

theorem interior_coord_pos (home : G.Home) (P : G.InteriorHome home)
    (e : Fin c) (T : homeTag G home=.inr e) : 0<homeCoord G home := by
  cases home with
  | mark a => cases T
  | inside z x L => exact P

/-- Keep the full geometry for path lengths, but send only genuine
    interior demands to the packing interface. -/
theorem layout_thin_gaps {tag : Fin q → Tag h c} {x r : Fin q → ℕ}
    (H : coordsValid G tag x) (R : ∀ i, r i<m) (B : Fin m → G.Home)
    (Bspec : ∀ i, B (radiusAt R i)=homeAt G H i) :
    List.ofFn (fun j : Fin G.longCount =>
      (gapExpr G (layout tag) (G.longEquiv.symm j).val).eval (layoutVal x r))
       = G.thinDemands B (reserved R) := by
  have E := layout_gaps G H R B Bspec
  unfold Corridors.thinDemands
  congr 1
  funext j
  have P := congrArg (fun (l : List ℕ) => l[(G.longEquiv.symm j).val.val]?) E
  simpa [List.getElem?_ofFn,(G.longEquiv.symm j).val.isLt] using P

def ThinSymbolicFeasible (m : ℕ) : Prop :=
  ∃ q≤h, ∃ tag∈thinLayouts G q, ∃ x r : Fin q→ℕ,
    coordsValid G tag x ∧ strictCoord tag x ∧
    ∃ R : ∀ i, r i<m, Function.Injective r ∧ layoutGood G tag x r ∧
      Corridors.affineFeasible (reserved R) (List.ofFn fun j : Fin G.longCount =>
        (gapExpr G (layout tag) (G.longEquiv.symm j).val).eval (layoutVal x r))

theorem thin_symbolic_iff (default : G.Home) :
    ThinSymbolicFeasible G m ↔
    ∃ (B : Fin m → G.Home) (S : Finset (Fin m)), (∀ i, G.InteriorHome (B i)) ∧
      G.specialGood B S ∧ Corridors.affineFeasible S (G.thinDemands B S) := by
  classical
  constructor
  · rintro ⟨q,Q,tag,_,x,r,H,X,R,I,F,A⟩
    let B : Fin m→G.Home := fun j =>
      if E : ∃ i, radiusAt R i=j then homeAt G H (Classical.choose E)
      else G.homeOf default.loc
    have BS (i : Fin q) : B (radiusAt R i) = homeAt G H i := by
      have E : ∃ j, radiusAt R j=radiusAt R i := ⟨i,rfl⟩
      simp only [B,dif_pos E]
      exact congrArg _ (I (congrArg Fin.val (Classical.choose_spec E)))
    refine ⟨B,reserved R,?_,(layout_good_iff G H R I Q B BS).mp F,?_⟩
    · intro i
      unfold B
      split
      · exact homeAt_interior G H X _
      · exact G.homeOf_interior _
    · rwa [← layout_thin_gaps G H R B BS]
  · rintro ⟨B,S,K,F,A⟩
    let j := S.equivFin.symm
    let U : Fin S.card → G.Home := fun i => B (j i).val
    let tag := fun i => homeTag G (U i)
    let x := fun i => homeCoord G (U i)
    let r := fun i => (j i).val.val
    have H : coordsValid G tag x := fun i => (interpret_original G (U i)).choose
    have M : tag∈thinLayouts G S.card := (mem_thinLayouts G tag).mpr
      (fun i => interior_tag_mem G (U i) (K (j i).val))
    have X : strictCoord tag x := fun i => interior_coord_pos G (U i) (K (j i).val)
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
    refine ⟨S.card,F.1,tag,M,x,r,H,X,R,I,(layout_good_iff G H R I F.1 B BS).mpr ?_,?_⟩
    · rwa [RS]
    · rwa [layout_thin_gaps G H R B BS,RS]

theorem corridor_burning_thin_symbolic_iff (default : G.Home) :
    (∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v) ↔
    ThinSymbolicFeasible G m :=
  (G.corridor_burning_thin_iff default.loc).trans (thin_symbolic_iff G default).symm

#print axioms longIds_length
#print axioms thinLayouts_length
#print axioms layout_thin_gaps
#print axioms corridor_burning_thin_symbolic_iff
end BurningVerified.Symbolic
