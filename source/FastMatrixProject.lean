import FastMatrixProve
set_option maxHeartbeats 1800000

namespace BurningVerified.Symbolic.FastMatrix
open Corridors CapacityList HistoryIO FastRecovery
variable {h c q m : ℕ} (G : Corridors (Fin h) (Fin c))

structure Tagged where
  q : ℕ
  tag : Fin q→Tag h c
  guards : List (Guard (BandVar q (Thin.dim G)))

def Tagged.forget (C : Tagged G) : System G := ⟨C.q,C.guards⟩

def tagged (m : ℕ) : List (Tagged G) :=
  (List.range (min h m+1)).flatMap fun q =>
    let fees := feeChoices m q (Thin.dim G)
    (thinLayouts G q).flatMap fun tag =>
      let offers := geometry G tag
      let base := baseRows G m tag ++ markRows tag
      (List.finRange q).permutations.flatMap fun order =>
        offers.flatMap fun A =>
          fees.map fun B =>
            ⟨q,tag,base ++ orderRows order ++ A ++ B⟩

theorem forget_tagged (m : ℕ) :
    (tagged G m).map (Tagged.forget G)=schedule G m := by
  simp [tagged,schedule,List.map_flatMap,List.map_map,Function.comp_def,Tagged.forget]

theorem tagged_mem (m : ℕ) (C : Tagged G) :
    C∈tagged G m ↔ C.q≤ min h m ∧ C.tag∈thinLayouts G C.q ∧
      ∃ is, is.Perm (List.finRange C.q) ∧ ∃ gs∈geometry G C.tag,
      ∃ hs∈feeChoices m C.q (Thin.dim G),
      C.guards=baseRows G m C.tag ++ markRows C.tag ++ orderRows is ++ gs ++ hs := by
  constructor
  · simp only [tagged,List.mem_flatMap,List.mem_map]
    rintro ⟨n,N,t,T,is,P,gs,A,hs,B,rfl⟩
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp N),T,is,List.mem_permutations.mp P,gs,A,hs,B,rfl⟩
  · obtain ⟨n,t,ls⟩ := C
    simp only [tagged,List.mem_flatMap,List.mem_map]
    rintro ⟨N,T,is,P,gs,A,hs,B,F⟩
    change ls=_ at F
    exact ⟨n,List.mem_range.mpr (by omega),t,T,is,List.mem_permutations.mpr P,gs,A,hs,B,congrArg (fun w => (⟨n,t,w⟩ : Tagged G)) F.symm⟩

def numberedVal (C : Tagged G) (xs : List ℤ) : BandVar C.q (Thin.dim G)→ℤ :=
  expandCols (labels (compileSystem C.guards)) (modelVal xs)

theorem numberedVal_valid {C : Tagged G} {xs : List ℤ}
    (M : check (boxMatrix m (C.forget G)) xs=true) :
    AndGuards (numberedVal G C xs) C.guards := by
  have Y := ((Refute.check_addBox_iff _ _ _).mp M).1
  have H := ((check_iff _ _).mp Y).2
  exact (compileSystem_exact _ _).mp ((toNumbered_project _ _).mp H)

def homeFrom (tag : Tag h c) (x : ℕ) : Option G.Home :=
  match tag with
  | .inl a => some (.mark a)
  | .inr e => if H : x<G.len e then some (.inside e x H) else none

theorem homeFrom_exact {tag : Fin q→Tag h c} {x : Fin q→ℕ}
    (V : coordsValid G tag x) (i : Fin q) :
    homeFrom G (tag i) (x i)=some (homeAt G V i) := by
  unfold homeAt
  have W (t : Tag h c) (H : ∀ e, t=Sum.inr e → x i<G.len e) :
      homeFrom G t (x i)=some (interpret G t (x i) H) := by
    cases t with
    | inl a => rfl
    | inr e => simp [homeFrom,interpret,H e rfl]
  exact W _ _

def projectModel (C : Tagged G) (xs : List ℤ) : Option (List G.Source) :=
  let v := numberedVal G C xs
  (List.finRange C.q).mapM fun i =>
    (homeFrom G (C.tag i) (xNat v i)).map (fun a => ⟨rNat v i,a⟩)

theorem projectModel_eq (P : GraphInput) (C : Tagged P.net) (xs : List ℤ)
    (V : coordsValid P.net C.tag (xNat (numberedVal P.net C xs))) :
    projectModel P.net C xs=some (affineProjection P V (rNat (numberedVal P.net C xs))) := by
  unfold projectModel affineProjection
  rw [List.ofFn_eq_map]
  have H (ls : List (Fin C.q)) : (ls.mapM (fun i =>
      (homeFrom P.net (C.tag i) (xNat (numberedVal P.net C xs) i)).map
        (fun a => (⟨rNat (numberedVal P.net C xs) i,a⟩ : P.net.Source)))) =
      some (ls.map fun i => ⟨rNat (numberedVal P.net C xs) i,homeAt P.net V i⟩) := by
    induction ls with
    | nil => rfl
    | cons i is ih =>
      rw [List.mapM_cons,homeFrom_exact _ V,Option.map_some, ih]
      rfl
  exact H _

theorem exactGaps_indexed (P : GraphInput) (f : Fin P.c→ℕ) :
    amounts (tagDemand P.net f) = List.ofFn (fun j : Fin (Thin.dim P.net) =>
      f (gapEdges P.net j)) := by
  simp only [amounts,tagDemand,List.map_map]
  symm
  apply List.ext_getElem
  · simp [Thin.dim]
  · intro n H J
    simp [List.getElem_ofFn,gapEdges,Thin.edgeAt,Function.comp_def]; rfl

theorem model_plan (P : GraphInput) (C : Tagged P.net) (xs : List ℤ)
    (S : C∈tagged P.net P.m) (M : check (boxMatrix P.m (C.forget P.net)) xs=true) :
    ∃ ss W, projectModel P.net C xs=some ss ∧ prepareFast P ss=.ok W := by
  obtain ⟨Q,_,is,U,gs,K,hs,H,A⟩ := (tagged_mem P.net P.m C).mp S
  let v := numberedVal P.net C xs
  have V : AndGuards v C.guards := numberedVal_valid P.net M
  rw [A] at V
  simp only [andAppend] at V
  obtain ⟨⟨⟨⟨B,_⟩,O⟩,F⟩,D⟩ := V
  let x := xNat v
  let r := rNat v
  let z := zNat v
  have E : bandVal x r z=v := base_nat P.net P.m C.tag v B
  rw [← E] at B O F D
  obtain ⟨W,X,R,_,L⟩ := (base_exact P.net P.m C.tag x r z).mp B
  have I := order_inj r U ((ordered_exact r x z is).mp O)
  have Gm := (geom_compiler_exact P.net W (gapEdges P.net) (demand z)).mp
        ⟨z,fun _ => rfl,L,gs,K,F⟩
  let ss := affineProjection P W r
  refine ⟨ss,?_⟩
  have J : ∃ Y,prepareFast P ss=.ok Y := by
    apply prepareFast_returns P ss (affineProjection_ok P (Q.trans (Nat.min_le_left _ _)) W X R I
      ((offerLayoutGood_iff P.net ..).mp Gm.1))
    rw [affineProjection_reserved P W R, exactGaps_indexed]
    apply fit_pointwise _ (b:=demand z) (fun j => ?_) ((feeChoices_exact x r z R I).mp ⟨hs,H,D⟩)
    rw [affineProjection_gap P W R]
    exact (gap_offer_exact P.net ..).mp (Gm.2 j)
  obtain ⟨Y,J⟩ := J
  exact ⟨Y,projectModel_eq P C xs W,J⟩

#print axioms model_plan
end BurningVerified.Symbolic.FastMatrix
