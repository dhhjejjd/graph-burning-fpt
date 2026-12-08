import DecodedGeometry

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c}

theorem choice_valid {C : Choice h c} (H : C∈choices h c) :
    C.q≤h ∧ C.order.Perm (List.finRange c) ∧ C.cut≤c := by
  simp only [choices,List.mem_flatMap,List.mem_map] at H
  obtain ⟨q,Q,tag,_,order,P,k,K,rfl⟩ := H
  exact ⟨by change q≤h; have := List.mem_range.mp Q; omega,List.mem_permutations.mp P,
    by change k≤c; have := List.mem_range.mp K; omega⟩

/-- A solution yields a geometric plan preserving the decoded special
    centers at their actual radii. Legalization is a later operation. -/
theorem payload_plan (default : G.Home) (D : Payload C) (H : D.valid G m)
    (HC : C∈choices h c) :
    ∃ (B : Fin m → G.Home) (S : Finset (Fin m)) (O : Fin c → Finset (Fin m))
      (R : ∀ i : Fin C.q, (D.r i).toNat < m),
      G.GeometricForm B S O ∧
      (∀ i, ∃ X : ∀ e, C.tag i = .inr e → (D.x i).toNat < G.len e,
        radiusAt R i ∈ S ∧ B (radiusAt R i)=interpret G (C.tag i) (D.x i).toNat X) ∧
      ∀ e, D.d e = (G.gapLength m (G.specialSources B S) [] e : ℤ) := by
  classical
  obtain ⟨Q,P,K⟩ := choice_valid HC
  obtain ⟨Vals,R,X,I,Gd,Gap⟩ := int_layout_to_nat G H.1
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  let g := gapVal G C.tag x r
  let ds := List.ofFn g
  let S := reserved R
  let B : Fin m → G.Home := fun j =>
    if E : ∃ i, radiusAt R i = j then homeAt G X (Classical.choose E) else default
  have BS (i : Fin C.q) : B (radiusAt R i) = homeAt G X i := by
    have E : ∃ j, radiusAt R j = radiusAt R i := ⟨i,rfl⟩
    simp only [B,dif_pos E]
    exact congrArg _ (I (congrArg Fin.val (Classical.choose_spec E)))
  have V : D.r = fun i => (r i:ℤ) := funext fun i => (Vals i).2.symm
  have Es : C.order.map D.d = (C.order.map g).map Int.ofNat := by
    rw [List.map_map]
    exact congrArg (fun F => C.order.map F) (funext Gap)
  obtain ⟨_,Sorted,Prof,Rows,NoDup,Budget⟩ := H
  have E : C.order.map g = orderedDemands ds := order_exact g P (pairwise_cast.mp (Es ▸ Sorted))
  have N : ds.length=c := List.length_ofFn
  have CR : S.card = C.q := card_reserved R I
  have Main : Fit S ds := by
    apply (affine_split_iff S ds).mpr
    refine ⟨C.cut,?_,D.slots,?_,?_,?_⟩
    · rw [N,CR]
      exact (profileZ_iff _ _ _ _).mp (by rwa [Es,E] at Prof)
    · rw [N,CR]
      exact (rowsZ_iff _ _ _).mp (by rwa [Es,E] at Rows)
    · rw [V] at NoDup
      exact (linear_special_iff R _).mp NoDup
    · rw [Es,E,V] at Budget
      rwa [← List.map_drop,sum_ofNat,← reserved_mass R I] at Budget
  have Geom : G.specialGood B S := (layout_good_iff G X R I Q B BS).mp Gd
  have Dem : ds = G.demands B S := layout_gaps G X R B BS
  have A := (Corridors.affineFeasible_iff S ds).mp Main
  rw [Dem] at A
  obtain ⟨O,H⟩ := (G.fixed_geometry_affine_iff B S).mpr ⟨Geom,A⟩
  refine ⟨B,S,O,R,H,?_,?_⟩
  · intro i
    exact ⟨X i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,BS i⟩
  · intro e
    have D0 : ds[e.val]? = (G.demands B S)[e.val]? :=
      congrArg (fun list : List ℕ => list[e.val]?) Dem
    have J : g e = G.gapLength m (G.specialSources B S) [] e := by
      simpa [ds,demands,List.getElem?_ofFn,e.isLt] using D0
    exact (Gap e).trans (congrArg Int.ofNat J)

theorem accepted_model_legal (default : G.Home) (j : ℕ) (xs : List ℤ)
    {D : Σ C : Choice h c, Payload C} (H : decode G m j xs=some D) :
    ∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v := by
  obtain ⟨Pos,V⟩ := decode_valid G m j xs H
  obtain ⟨B,S,O,_,Plan,_,_⟩ := payload_plan G default D.2 V (List.mem_of_getElem? Pos)
  exact G.geometric_form_legal default.loc B S O Plan

#print axioms payload_plan
#print axioms accepted_model_legal
end BurningVerified.Symbolic.Compact
