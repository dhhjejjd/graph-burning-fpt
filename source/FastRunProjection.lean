import FastRunGeometry

namespace BurningVerified.FastRecovery
open BurningOrdinary.Batch Corridors HistoryIO Symbolic Symbolic.Thin BurningVerified.CapacityList
open Lean

variable (P : GraphInput)

def affineProjection {q : ℕ} {tag : Fin q→Tag P.h P.c} {x : Fin q→ℕ}
    (V : coordsValid P.net tag x) (r : Fin q→ℕ) : List P.net.Source :=
  List.ofFn fun i => ⟨r i,homeAt P.net V i⟩

theorem affineProjection_mem {q : ℕ} {tag : Fin q→Tag P.h P.c} {x : Fin q→ℕ}
    (V : coordsValid P.net tag x) (r : Fin q→ℕ) (s : P.net.Source) :
    s∈affineProjection P V r ↔ ∃ i,s=⟨r i,homeAt P.net V i⟩ := by
  exact List.mem_ofFn.trans (exists_congr (fun _ => eq_comm))

theorem affineProjection_gap {q : ℕ} {tag : Fin q→Tag P.h P.c} {x r : Fin q→ℕ}
    (V : coordsValid P.net tag x) (R : ∀ i,r i<P.m) (e : Fin P.c) :
    exactGaps (affineProjection P V r) e =
      (gapExpr P.net (layout tag) e).eval (layoutVal x r) := by
  let S := sources P.net (layout tag) (layoutVal x r) (layout_valid P.net V)
  have E (s) : s∈S ↔ s∈affineProjection P V r :=
    (mem_layout_sources P.net V s).trans (affineProjection_mem P V r s).symm
  have Q : ∀ s∈affineProjection P V r,s.r<P.m := by
    intro s W
    obtain ⟨i,rfl⟩ := (affineProjection_mem P V r s).mp W
    exact R i
  have F : ∀ s∈S,s.r<P.m := fun s W => Q s ((E s).mp W)
  rw [gapExpr_exact P.net _ _ (layout_valid P.net V) P.m F]
  exact (gap_respects_membership P.net E F Q e).symm

theorem affineProjection_reserved {q : ℕ} {tag : Fin q→Tag P.h P.c} {x r : Fin q→ℕ}
    (V : coordsValid P.net tag x) (R : ∀ i,r i<P.m) :
    projectionSet (affineProjection P V r)=reserved R := by
  ext v
  rw [projectionSet,mem_asFin]
  simp only [sourceHoles,List.mem_toFinset,List.mem_map,affineProjection_mem,
    reserved,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨s,⟨i,rfl⟩,E⟩
    exact ⟨i,Fin.ext E⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩

theorem affineProjection_ok {q : ℕ} {tag : Fin q→Tag P.h P.c} {x r : Fin q→ℕ}
    (Q : q≤P.h) (V : coordsValid P.net tag x) (X : strictCoord tag x)
    (R : ∀ i,r i<P.m) (I : Function.Injective r) (G : layoutGood P.net tag x r) :
    ProjectionOK P (affineProjection P V r) := by
  have E (i : Fin q) (a : Fin P.h) :
      0<(layoutScore P.net tag i a).eval (layoutVal x r) ↔
        Ball P.net.Edge (r i) (homeAt P.net V i).loc (.inl a) := by
    exact coverExpr_exact P.net _ _ _ _ (V i) a
  refine ⟨by simpa [affineProjection] using Q,?_,?_,?_,?_,?_⟩
  · intro s S
    obtain ⟨i,rfl⟩ := (affineProjection_mem P V r s).mp S
    exact R i
  · intro s S
    obtain ⟨i,rfl⟩ := (affineProjection_mem P V r s).mp S
    exact homeAt_interior P.net V X i
  · unfold affineProjection
    rw [List.map_ofFn,List.ofFn_eq_map]
    exact (List.nodup_finRange _).map I
  · intro s S
    obtain ⟨i,rfl⟩ := (affineProjection_mem P V r s).mp S
    obtain ⟨a,A⟩ := G.2 i
    exact ⟨a,(E i a).mp A⟩
  · intro a
    obtain ⟨i,M⟩ := G.1 a
    exact ⟨_,(affineProjection_mem P V r _).mpr ⟨i,rfl⟩,(E i a).mp M⟩

theorem exact_gaps_perm (f : Fin P.c→ℕ) :
    (amounts (tagDemand P.net f)).Perm
      (List.ofFn fun j : Fin P.net.longCount => f (P.net.longEquiv.symm j).val) := by
  have D : amounts (tagDemand P.net f) = List.ofFn (fun j : Fin (dim P.net) =>
      f (edgeAt P.net j)) := by
    simp only [amounts,tagDemand,List.map_map]
    symm
    apply List.ext_getElem
    · simp [dim]
    · intro n H J
      simp [List.getElem_ofFn,edgeAt,Function.comp_def]; rfl
  rw [D]
  exact ofFn_edge_perm P.net f

/-- Every accepted affine witness can be projected to actual special balls.
    Its model gaps may overestimate the literal uncovered intervals. -/
theorem prepareFast_from_affine {q : ℕ} {tag : Fin q→Tag P.h P.c} {x r : Fin q→ℕ}
    (Q : q≤P.h) (V : coordsValid P.net tag x) (X : strictCoord tag x)
    (R : ∀ i,r i<P.m) (I : Function.Injective r)
    (z : Fin P.net.longCount→Fin 3→ℕ)
    (rows : ∀ j, Guard.holds (bandVal x r z)
      (gapRow P.net (P.net.longEquiv.symm j).val j))
    (geo : ∃ gs ∈ chooseMenus (geometryMenus P.net tag
      (fun j : Fin P.net.longCount => (P.net.longEquiv.symm j).val)),
      AndGuards (bandVal x r z) gs)
    (pack : FastPackingBranch (m:=P.m) r (List.ofFn fun j => z j 2)) :
    ∃ W, prepareFast P (affineProjection P V r)=.ok W := by
  let ss := affineProjection P V r
  have E := (geom_compiler_exact P.net V _ (fun j => z j 2)).mp
    ⟨z,fun _ => rfl,rows,geo⟩
  have S := affineProjection_ok P Q V X R I ((offerLayoutGood_iff P.net ..).mp E.1)
  apply prepareFast_returns P ss S
  rw [affineProjection_reserved P V R]
  apply Fit.permute (exact_gaps_perm P (exactGaps ss)).symm
  refine fit_pointwise _ (fun j => ?_) ((fast_packing_exact R I _).mp pack)
  rw [affineProjection_gap P V R]
  exact (gap_offer_exact P.net ..).mp (E.2 j)

theorem prepareFast_iff_burns :
    (∃ ss W, prepareFast P ss=.ok W) ↔
      ∃ t≤P.m, ∃ history, Legal P.net.Edge t history ∧ ∀ v, Burned P.net.Edge t history v := by
  constructor
  · rintro ⟨ss,W,_⟩
    let seq := P.net.generateFrom P.m W.plan
    obtain ⟨T,L,B⟩ := (P.net.checkHistory_iff P.m seq).mp (P.net.generateFrom_ok _ _ W.covers)
    exact ⟨seq.length,T,_,L,B⟩
  · intro B
    obtain ⟨q,Q,tag,_,x,r,V,X,R,I,z,_,L,C,F⟩ := (fast_band_affine_iff P.net).mpr
      ((corridor_burning_band_affine_iff P.net (.mark P.mark0)).mp B)
    obtain ⟨W,S⟩ := prepareFast_from_affine P Q V X R I z L C F
    exact ⟨_,W,S⟩

#print axioms prepareFast_from_affine
#print axioms prepareFast_iff_burns
end BurningVerified.FastRecovery
