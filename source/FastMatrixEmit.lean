import FastMatrixFee
set_option maxHeartbeats 2000000
namespace BurningVerified.Symbolic.FastMatrix
open Corridors CapacityList
variable {h c q m : ℕ}

def markZero (tag : Fin q→Tag h c) (x : Fin q→ℕ) (i : Fin q) : ℕ :=
  match tag i with | .inl _ => 0 | .inr _ => x i

def markRows {p : ℕ} (tag : Fin q→Tag h c) :
    List (Guard (BandVar q p)) :=
  (List.finRange q).flatMap fun i =>
    match tag i with | .inl _ => [(gx i,.lit 0)] | .inr _ => []

theorem markRows_zero {p : ℕ} (tag : Fin q→Tag h c) (x r : Fin q→ℕ)
    (z : Fin p→Fin 3→ℕ) : AndGuards (bandVal (markZero tag x) r z) (markRows tag) := by
  simp only [markRows,andFlat,List.mem_finRange,true_implies]
  intro i
  cases E : tag i <;> simp [E,markZero,AndGuards,Guard.holds,Linear.eval,gx,bandVal,layoutVal]

theorem normalize_v (G : Corridors (Fin h) (Fin c)) {tag : Fin q→Tag h c} {x}
    (V : coordsValid G tag x) : coordsValid G tag (markZero tag x) := by
  intro i e E
  simpa [markZero,E] using V i e E

theorem normalize_x {tag : Fin q→Tag h c} {x} (V : strictCoord tag x) :
    strictCoord tag (markZero tag x) := by
  intro i e E
  simpa [markZero,E] using V i e E

theorem route_norm (G : Corridors (Fin h) (Fin c)) (tag : Fin q→Tag h c)
    (x : Fin q→ℕ) (i : Fin q) (a : Fin h) (R : OfferRoute) (M : R∈routes G (tag i) a) :
    R.eval (markZero tag x i)=R.eval (x i) := by
  cases E : tag i with
  | inr e => simp [markZero,E]
  | inl b =>
    cases F : G.solved b a <;> simp [routes,E,F] at M
    subst R
    rfl

theorem offer_norm (G : Corridors (Fin h) (Fin c)) (tag : Fin q→Tag h c)
    (x r : Fin q→ℕ) : OfferLayoutGood G tag (markZero tag x) r ↔ OfferLayoutGood G tag x r := by
  unfold OfferLayoutGood
  constructor <;> rintro ⟨A,B⟩ <;> constructor
  · intro a
    obtain ⟨i,R,M,T⟩ := A a
    exact ⟨i,R,M,route_norm G tag x i a R M ▸ T⟩
  · intro i
    obtain ⟨a,R,M,T⟩ := B i
    exact ⟨a,R,M,route_norm G tag x i a R M ▸ T⟩
  · intro a
    obtain ⟨i,R,M,T⟩ := A a
    exact ⟨i,R,M,(route_norm G tag x i a R M).symm ▸ T⟩
  · intro i
    obtain ⟨a,R,M,T⟩ := B i
    exact ⟨a,R,M,(route_norm G tag x i a R M).symm ▸ T⟩

theorem side_norm (G : Corridors (Fin h) (Fin c)) (tag : Fin q→Tag h c) (x r : Fin q→ℕ)
    (e : Fin c) (side : Bool) (w : ℕ) :
    (∃ b∈layout tag, OneSide G b (layoutVal (markZero tag x) r) e side w) ↔
    (∃ b∈layout tag, OneSide G b (layoutVal x r) e side w) := by
  have W (P : BallExpr (ι:=Key q) (h:=h) (c:=c)→Prop) :
      (∃ b∈layout tag, P b) ↔ ∃ i, P ⟨tag i,.var (i,false),.var (i,true)⟩ := by
    constructor
    · rintro ⟨b,B,H⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp B
      exact ⟨i,H⟩
    · rintro ⟨i,H⟩
      exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,H⟩
  rw [W,W]
  apply exists_congr
  intro i
  have routes_eq :
      (∃ R∈routes G (tag i) (G.endMark e side), R.eval (markZero tag x i)+w≤r i) ↔
      (∃ R∈routes G (tag i) (G.endMark e side), R.eval (x i)+w≤r i) := by
    exact exists_congr (fun R => and_congr_right (fun M => by
      rw [route_norm G tag x i _ R M]))
  have sticks :
      (tag i=Sum.inr e ∧
        let y := (frontExpr G e side (.var (i,false))).eval (layoutVal (markZero tag x) r)
        y≤r i ∧ w≤y+r i) ↔
      (tag i=Sum.inr e ∧
        let y := (frontExpr G e side (.var (i,false))).eval (layoutVal x r)
        y≤r i ∧ w≤y+r i) := by
    apply and_congr_right
    intro E
    cases side <;> simp [frontExpr,Expr.eval,layoutVal,markZero,E]
  simp only [OneSide,Expr.eval,layoutVal,Bool.false_eq_true,if_false,if_true,routes_eq]
  exact and_congr_right (fun _ => or_congr Iff.rfl sticks)

theorem gap_norm (G : Corridors (Fin h) (Fin c)) (tag : Fin q→Tag h c) (x r : Fin q→ℕ)
    (e : Fin c) (d : ℕ) :
    GapOffer G (layout tag) (layoutVal (markZero tag x) r) e d ↔
    GapOffer G (layout tag) (layoutVal x r) e d := by
  simp only [GapOffer,side_norm]

/-- Matrix order uses executable original edge IDs. This equivalence is
    proof-only, and never supplies runtime labels or coefficients. -/
noncomputable def toAbstract (G : Corridors (Fin h) (Fin c)) :
    Fin (Thin.dim G) ≃ Fin G.longCount := (Thin.edgeEquiv G).trans G.longEquiv

theorem toAbstract_edge (G : Corridors (Fin h) (Fin c)) (j : Fin (Thin.dim G)) :
    (G.longEquiv.symm (toAbstract G j)).val=gapEdges G j := by
  simp [toAbstract]
  rfl

def geometry (G : Corridors (Fin h) (Fin c)) (tag : Fin q→Tag h c) :=
  chooseMenus (geometryMenus G tag (gapEdges G))

abbrev System (G : Corridors (Fin h) (Fin c)) := Σ q, List (Guard (BandVar q (Thin.dim G)))

def schedule (G : Corridors (Fin h) (Fin c)) (m : ℕ) : List (System G) :=
  (List.range (min h m+1)).flatMap fun q =>
    let fees := feeChoices m q (Thin.dim G)
    (thinLayouts G q).flatMap fun tag =>
      let offers := geometry G tag
      let base := baseRows G m tag ++ markRows tag
      (List.finRange q).permutations.flatMap fun order =>
        offers.flatMap fun A =>
          fees.map fun B =>
            ⟨q,base ++ orderRows order ++ A ++ B⟩

def satisfies {G : Corridors (Fin h) (Fin c)} (s : System G) : Prop :=
  ∃ v : BandVar s.1 (Thin.dim G)→ℤ, AndGuards v s.2

theorem schedule_exact (G : Corridors (Fin h) (Fin c)) (m : ℕ) :
    (∃ s∈schedule G m, satisfies s) ↔ BandSymbolicFeasible G m := by
  have reorder (f : Fin G.longCount→ℕ) :
      (List.ofFn (f ∘ toAbstract G)).Perm (List.ofFn f) := by
    let g (e : Fin c) : ℕ := if H : 1<G.len e then f (G.longEquiv ⟨e,H⟩) else 0
    have F : (fun j : Fin (Thin.dim G) => g (Thin.edgeAt G j))=f ∘ toAbstract G := by
      funext j
      simp only [g,dif_pos (Thin.edgeAt_long G j),Function.comp_apply,toAbstract]
      rfl
    have I : (fun j : Fin G.longCount => g (G.longEquiv.symm j).val)=f := by
      funext j
      simp only [g,dif_pos (G.longEquiv.symm j).property]
      have P : (⟨(G.longEquiv.symm j).val,(G.longEquiv.symm j).property⟩ : G.Long) =
          G.longEquiv.symm j := Subtype.eta _ _
      rw [P,Equiv.apply_symm_apply]
    simpa only [F,I] using Thin.ofFn_edge_perm G g
  simp only [schedule,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨n,N,tag,T,is,P,gs,C,hs,F,rfl⟩,v,W⟩
    change AndGuards v _ at W
    simp only [andAppend] at W
    obtain ⟨⟨⟨⟨B,Z⟩,O⟩,J⟩,D⟩ := W
    have E := base_nat G m tag v B
    let x := xNat v
    let r := rNat v
    let z := zNat v
    change bandVal x r z=v at E
    rw [← E] at B O J D
    obtain ⟨V,X,R,L,K⟩ := (base_exact G m tag x r z).mp B
    have I := order_inj r (List.mem_permutations.mp P) ((ordered_exact r x z is).mp O)
    have Q := (geom_compiler_exact G V (gapEdges G) (demand z)).mp
      ⟨z,fun _ => rfl,K,gs,C,J⟩
    have fit := (feeChoices_exact x r z R I).mp ⟨hs,F,D⟩
    let f (j : Fin G.longCount) := demand z ((toAbstract G).symm j)
    have eq (j : Fin (Thin.dim G)) : f (toAbstract G j)=demand z j := by simp [f]
    have RS (j : Fin G.longCount) :
        (G.longEquiv.symm j).val=gapEdges G ((toAbstract G).symm j) := by
      simpa using toAbstract_edge G ((toAbstract G).symm j)
    refine ⟨n,(Nat.le_of_lt_succ (List.mem_range.mp N)).trans (Nat.min_le_left _ _),tag,T,x,r,V,X,R,I,Q.1,f,
      fun j => (RS j).symm ▸ L ((toAbstract G).symm j),
      fun j => (RS j).symm ▸ Q.2 ((toAbstract G).symm j),
      (packingDP_exact _ _).mpr (fit.permute ?_)⟩
    simpa only [show f ∘ toAbstract G=demand z from funext eq] using reorder f
  · rintro ⟨n,N,tag,T,x,r,V,X,R,I,U,f,L,K,DP⟩
    let a := markZero tag x
    have A : coordsValid G tag a := normalize_v G V
    have Y : strictCoord tag a := normalize_x X
    let d := f ∘ toAbstract G
    obtain ⟨z,Z,W,gs,C,J⟩ := (geom_compiler_exact G A (gapEdges G) d).mpr
      ⟨(offer_norm G tag x r).mpr U,fun j => (gap_norm G tag x r _ _).mpr
        (toAbstract_edge G j ▸ K (toAbstract G j))⟩
    have Zf : demand z=d := funext Z
    have fit : Fit (reserved R) (List.ofFn (demand z)) := by
      rw [Zf]
      exact ((packingDP_exact _ _).mp DP).permute (reorder f).symm
    obtain ⟨hs,F,D⟩ := (feeChoices_exact a r z R I).mpr fit
    have NM : n≤m := by
      let f : Fin n→Fin m := fun i => ⟨r i,R i⟩
      have F : Function.Injective f := fun i j E => I (congrArg Fin.val E)
      simpa using Fintype.card_le_of_injective f F
    have MN := Nat.le_min.mpr ⟨N,NM⟩
    refine ⟨_,⟨n,List.mem_range.mpr (by omega),tag,T,ordered r,
      List.mem_permutations.mpr (ordered_perm r),gs,C,hs,F,rfl⟩,bandVal a r z,?_⟩
    change AndGuards (bandVal a r z) _
    simp only [andAppend]
    refine ⟨⟨⟨⟨(base_exact G m tag a r z).mpr ⟨A,Y,R,?_,W⟩,
      markRows_zero tag x r z⟩,(ordered_exact r a z _).mpr (ordered_sorted r I)⟩,J⟩,D⟩
    intro j
    rw [Z j,← toAbstract_edge]
    exact L (toAbstract G j)

end BurningVerified.Symbolic.FastMatrix
