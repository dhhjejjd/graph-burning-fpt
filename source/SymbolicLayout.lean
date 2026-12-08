import SymbolicLayoutCore
import AffineGraphBridge

namespace BurningVerified.Symbolic
open Corridors
variable {h c m q : ℕ} (G : Corridors (Fin h) (Fin c))

theorem layout_good_iff {tag : Fin q → Tag h c} {x r : Fin q → ℕ}
    (H : coordsValid G tag x) (R : ∀ i, r i<m) (I : Function.Injective r)
    (Q : q≤h) (B : Fin m → G.Home) (Bspec : ∀ i, B (radiusAt R i) = homeAt G H i) :
    layoutGood G tag x r ↔ G.specialGood B (reserved R) := by
  have Score (i : Fin q) (a : Fin h) :
    0 < (layoutScore G tag i a).eval (layoutVal x r) ↔
      Ball G.Edge (r i) (B (radiusAt R i)).loc (.inl a) := by
    rw [Bspec i]
    exact coverExpr_exact G _ _ _ _ (H i) a
  have Mark (a : Fin h) : G.InBalls B (reserved R) (.inl a) ↔
      ∃ i, Ball G.Edge (r i) (B (radiusAt R i)).loc (.inl a) := by
    constructor
    · rintro ⟨_,I,Hit⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp I
      exact ⟨i,Hit⟩
    · rintro ⟨i,Hit⟩
      exact ⟨radiusAt R i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,Hit⟩
  have Contacts :
      (∀ s∈G.specialSources B (reserved R), ∃ a, Ball G.Edge s.r s.home.loc (.inl a)) ↔
      ∀ i, ∃ a, Ball G.Edge (r i) (B (radiusAt R i)).loc (.inl a) := by
    have M (i : Fin q) : radiusAt R i ∈ (reserved R).toList :=
      Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    constructor
    · intro T i
      exact T _ (List.mem_map_of_mem (M i))
    · intro T s S
      obtain ⟨j,J,rfl⟩ := List.mem_map.mp S
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp J)
      exact T i
  simp only [layoutGood,Score,specialGood,card_reserved R I,Q,true_and,Mark,Contacts]

def SymbolicFeasible (m : ℕ) : Prop :=
  ∃ q≤h, ∃ (tag : Fin q → Tag h c) (x r : Fin q → ℕ),
    coordsValid G tag x ∧ ∃ R : ∀ i, r i<m, Function.Injective r ∧
    layoutGood G tag x r ∧
    Corridors.affineFeasible (reserved R)
      (List.ofFn fun e => (gapExpr G (layout tag) e).eval (layoutVal x r))

theorem symbolic_feasible_iff (default : G.Home) :
    SymbolicFeasible G m ↔
    ∃ (B : Fin m → G.Home) (S : Finset (Fin m)),
      G.specialGood B S ∧ Corridors.affineFeasible S (G.demands B S) := by
  classical
  constructor
  · rintro ⟨q,Q,tag,x,r,H,R,I,F,A⟩
    let B : Fin m → G.Home := fun j =>
      if E : ∃ i, radiusAt R i = j then homeAt G H (Classical.choose E) else default
    have BS (i : Fin q) : B (radiusAt R i) = homeAt G H i := by
      have E : ∃ j, radiusAt R j = radiusAt R i := ⟨i,rfl⟩
      simp only [B,dif_pos E]
      exact congrArg _ (I (congrArg Fin.val (Classical.choose_spec E)))
    refine ⟨B,reserved R,(layout_good_iff G H R I Q B BS).mp F,?_⟩
    simpa only [← layout_gaps G H R B BS, demands] using A
  · rintro ⟨B,S,F,A⟩
    let j := S.equivFin.symm
    let U : Fin S.card → G.Home := fun i => B (j i).val
    let tag := fun i => homeTag G (U i)
    let x := fun i => homeCoord G (U i)
    let r := fun i => (j i).val.val
    have H : coordsValid G tag x := fun i => (interpret_original G (U i)).choose
    have BS0 (i : Fin S.card) : homeAt G H i = U i :=
      (interpret_original G (U i)).choose_spec
    have R : ∀ i, r i<m := fun i => (j i).val.isLt
    have I : Function.Injective r := fun a b E => j.injective (Subtype.ext (Fin.ext E))
    have BS (i : Fin S.card) : B (radiusAt R i) = homeAt G H i := (BS0 i).symm
    have RS : reserved R = S := by
      ext y
      simp only [reserved,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩
        exact (j i).property
      · intro Y
        refine ⟨S.equivFin ⟨y,Y⟩,?_⟩
        exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨y,Y⟩)
    refine ⟨S.card,F.1,tag,x,r,H,R,I,(layout_good_iff G H R I F.1 B BS).mpr ?_,?_⟩
    · rwa [RS]
    · rwa [layout_gaps G H R B BS,RS]

theorem corridor_burning_symbolic_iff (default : G.Home) :
    (∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v) ↔ SymbolicFeasible G m :=
  (G.corridor_burning_affine_iff default.loc).trans (symbolic_feasible_iff G default).symm

#print axioms layout_gaps
#print axioms symbolic_feasible_iff
#print axioms corridor_burning_symbolic_iff
end BurningVerified.Symbolic
