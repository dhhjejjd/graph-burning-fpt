import NormalForm

namespace BurningVerified.Corridors
variable {h c m : Nat} (G : Corridors (Fin h) (Fin c))

noncomputable def residualSet (B : Fin m → G.Home) (S : Finset (Fin m)) (e : Fin c) :
    Finset (Fin (G.len e-1)) := by
  classical
  exact Finset.univ.filter (fun x => ¬ G.InBalls B S (G.site e (x.val+1)))

noncomputable def directSet (B : Fin m → G.Home) (e : Fin c) (i : Fin m) :
    Finset (Fin (G.len e-1)) := by
  classical
  exact Finset.univ.filter (fun x => G.SameCorridorReach (B i) e (x.val+1) i.val)

theorem directSet_card (B : Fin m → G.Home) (e : Fin c) (i : Fin m) :
    (G.directSet B e i).card ≤ 2*i.val+1 := by
  classical
  cases E : B i with
  | mark a =>
    simp [directSet,SameCorridorReach,E]
  | inside f y Y =>
    by_cases J : f=e
    · subst f
      let S := G.directSet B e i
      have bounds (x : ↥S) : y-i.val≤x.val.val+1 ∧ x.val.val+1-(y-i.val)<2*i.val+1 := by
        have K := (Finset.mem_filter.mp x.prop).2
        simp only [SameCorridorReach,E,true_and] at K
        omega
      let inject (x : ↥S) : Fin (2*i.val+1) :=
        ⟨x.val.val+1-(y-i.val),(bounds x).2⟩
      have inj : Function.Injective inject := by
        intro x z eq
        have W := congrArg Fin.val eq
        change x.val.val+1-(y-i.val)=z.val.val+1-(y-i.val) at W
        have L := (bounds x).1
        have R := (bounds z).1
        exact Subtype.ext (Fin.ext (by omega))
      simpa [S] using Fintype.card_le_of_injective inject inj
    · simp [directSet,SameCorridorReach,E,J]

theorem residual_capacity (B : Fin m → G.Home) (cover : G.Covers B)
    (L : Fin h → Fin m) (leaders : G.MaxLeaders B L) (e : Fin c) :
    (G.residualSet B (specials L) e).card ≤
      ∑ i ∈ G.ordinary B (specials L) e, (2*i.val+1) := by
  classical
  have sub : G.residualSet B (specials L) e ⊆
      (G.ordinary B (specials L) e).biUnion (G.directSet B e) := by
    intro x H
    have N := (Finset.mem_filter.mp H).2
    have J := x.isLt
    obtain ⟨i,I,K⟩ := G.residual_direct leaders cover e (x.val+1) (by omega) N
    exact Finset.mem_biUnion.mpr ⟨i,I,Finset.mem_filter.mpr ⟨Finset.mem_univ _,K⟩⟩
  exact (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => G.directSet_card B e i)))

noncomputable def specialSources (B : Fin m → G.Home) (S : Finset (Fin m)) : List G.Source :=
  S.toList.map (fun i => ⟨i.val,B i⟩)

theorem specialSources_ready (B : Fin m → G.Home) (S : Finset (Fin m)) :
    ∀ s∈G.specialSources B S,s.r<m := by
  intro s H
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp H
  exact i.isLt

theorem specialSources_touch {B : Fin m → G.Home} {L : Fin h → Fin m}
    (leader : G.MaxLeaders B L) :
    ∀ s∈G.specialSources B (specials L),∃ a, Ball G.Edge s.r s.home.loc (.inl a) := by
  intro s H
  obtain ⟨i,I,rfl⟩ := List.mem_map.mp H
  exact G.special_touches leader (Finset.mem_toList.mp I)

theorem source_cover_iff (B : Fin m → G.Home) (S : Finset (Fin m)) (v : G.Vertex) :
    (∃ s∈G.specialSources B S, Ball G.Edge s.r s.home.loc v) ↔ G.InBalls B S v := by
  constructor
  · rintro ⟨s,H,V⟩
    obtain ⟨i,I,rfl⟩ := List.mem_map.mp H
    exact ⟨i,Finset.mem_toList.mp I,V⟩
  · rintro ⟨i,I,V⟩
    exact ⟨⟨i.val,B i⟩,List.mem_map_of_mem (Finset.mem_toList.mpr I),V⟩

theorem residual_mem_iff_gap (B : Fin m → G.Home) (L : Fin h → Fin m)
    (leader : G.MaxLeaders B L) (e : Fin c) (x : Fin (G.len e-1)) :
    x∈G.residualSet B (specials L) e ↔
      G.gapStart m (G.specialSources B (specials L)) [] e≤x.val+1 ∧
      x.val+1<G.gapStart m (G.specialSources B (specials L)) [] e+
              G.gapLength m (G.specialSources B (specials L)) [] e := by
  have E := G.uncovered_exact m (G.specialSources_ready B (specials L))
    (G.specialSources_touch leader) [] e (x.val+1)
  have X := x.isLt
  simpa [uncovered,residualSet,G.source_cover_iff B (specials L),show x.val+1<G.len e by omega]
    using E

/-- The interval length computed by the actual checker equals the finite
    cardinal used in the counting argument; no interval-size axiom. -/
theorem residual_card_gap (B : Fin m → G.Home) (L : Fin h → Fin m)
    (leader : G.MaxLeaders B L) (e : Fin c) :
    (G.residualSet B (specials L) e).card=G.gapLength m (G.specialSources B (specials L)) [] e := by
  classical
  let U := G.residualSet B (specials L) e
  let a := G.gapStart m (G.specialSources B (specials L)) [] e
  let n := G.gapLength m (G.specialSources B (specials L)) [] e
  have first : 0<a := Nat.succ_pos _
  have bound : n=0 ∨ a+n≤G.len e := by
    unfold a n gapStart gapLength
    omega
  let equiv : ↥U ≃ Fin n :=
    { toFun := fun x =>
        have H := (G.residual_mem_iff_gap B L leader e x.val).mp x.prop
        ⟨x.val.val+1-a,by change a≤x.val.val+1 ∧ x.val.val+1<a+n at H; omega⟩
      invFun := fun y =>
        have T : a+y.val-1<G.len e-1 := by have W := y.isLt; omega
        ⟨⟨a+y.val-1,T⟩,(G.residual_mem_iff_gap B L leader e _).mpr (by
          have W := y.isLt
          change a≤(a+y.val-1)+1 ∧ (a+y.val-1)+1<a+n
          omega)⟩
      left_inv := by
        intro x
        have H := (G.residual_mem_iff_gap B L leader e x.val).mp x.prop
        change a≤x.val.val+1 ∧ x.val.val+1<a+n at H
        apply Subtype.ext
        apply Fin.ext
        change a+(x.val.val+1-a)-1=x.val.val
        omega
      right_inv := by
        intro y
        apply Fin.ext
        change (a+y.val-1)+1-a=y.val
        omega }
  simpa [U,n] using Fintype.card_congr equiv

theorem exact_gap_fits (B : Fin m → G.Home) (cover : G.Covers B)
    (L : Fin h → Fin m) (leader : G.MaxLeaders B L) (e : Fin c) :
    G.gapLength m (G.specialSources B (specials L)) [] e≤
      ∑ i ∈ G.ordinary B (specials L) e, (2*i.val+1) := by
  rw [← G.residual_card_gap B L leader e]
  exact G.residual_capacity B cover L leader e

theorem legal_to_cover {t : Nat} (default : G.Vertex) {history : List (Nat×G.Vertex)}
    (bound : t≤m) (H : Legal G.Edge t history) (all : ∀ v, Burned G.Edge t history v) :
    ∃ B : Fin m → G.Home, G.Covers B := by
  obtain ⟨plan,P⟩ := cover_of_legal default bound H all
  refine ⟨fun i => G.homeOf (plan (m-i.val-1)),?_⟩
  intro v
  obtain ⟨i,I,W⟩ := P v
  let r : Fin m := ⟨m-i-1,by omega⟩
  refine ⟨r,?_⟩
  have Q : m-r.val-1=i := by dsimp [r]; omega
  change Ball G.Edge r.val (G.homeOf (plan (m-r.val-1))).loc v
  rw [G.loc_homeOf,Q]
  exact W

/-- From an arbitrary legal burn to the special-ball/ordinary-bin reduction.
    Mark coverage, true gap sizes and capacities are all conclusions. -/
theorem legal_has_normal_form {t : Nat} (default : G.Vertex) {history : List (Nat×G.Vertex)}
    (bound : t≤m) (H : Legal G.Edge t history) (all : ∀ v, Burned G.Edge t history v) :
    ∃ (B : Fin m → G.Home) (L : Fin h → Fin m),
      (specials L).card≤h ∧
      (∀ a, G.InBalls B (specials L) (.inl a)) ∧
      (∀ s∈G.specialSources B (specials L), ∃ a, Ball G.Edge s.r s.home.loc (.inl a)) ∧
      (∀ e, Disjoint (G.ordinary B (specials L) e) (specials L)) ∧
      (∀ e f, e≠f → Disjoint (G.ordinary B (specials L) e) (G.ordinary B (specials L) f)) ∧
      (∀ e, G.gapLength m (G.specialSources B (specials L)) [] e≤
        ∑ i ∈ G.ordinary B (specials L) e, (2*i.val+1)) := by
  obtain ⟨B,W⟩ := G.legal_to_cover default bound H all
  obtain ⟨L,leader⟩ := G.exists_leaders B W
  exact ⟨B,L,specials_size L,G.leaders_cover_marks leader,G.specialSources_touch leader,
    G.ordinary_avoids B (specials L),fun _ _ N => G.ordinary_separate B (specials L) N,
    G.exact_gap_fits B W L leader⟩

#print axioms residual_card_gap
#print axioms legal_has_normal_form
end BurningVerified.Corridors
