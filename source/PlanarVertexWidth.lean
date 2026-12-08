import ActualGaussMetric
import PlanarDegenerate
set_option maxHeartbeats 2500000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport

def verticesOf (base : List Row) : List Q2 := vertices (base.map rowData)

def spread (ys : List ℚ) : ℚ := ys.max?.getD 0-ys.min?.getD 0

def planarWidth (ps : List Q2) (a : Z2) : ℚ := spread (ps.map (linZQ a))

theorem spread_bounds (ys : List ℚ) (N : ys≠[]) :
    ∃ l∈ys,∃ u∈ys, (∀ y∈ys,l≤y ∧ y≤u) ∧ spread ys=u-l := by
  cases L : ys.min? with
  | none => exact (N (List.min?_eq_none_iff.mp L)).elim
  | some l =>
    cases U : ys.max? with
    | none => exact (N (List.max?_eq_none_iff.mp U)).elim
    | some u =>
      refine ⟨l,List.min?_mem L,u,List.max?_mem U,?_⟩
      exact ⟨fun y Y=>⟨(List.min?_eq_some_iff.mp L).2 y Y,(List.max?_eq_some_iff.mp U).2 y Y⟩,
        by simp [spread,L,U]⟩

theorem width_nonneg (ps : List Q2) (a : Z2) : 0≤planarWidth ps a := by
  by_cases E : ps=[]
  · simp [planarWidth,spread,E]
  · obtain ⟨l,L,u,U,H,G⟩ := spread_bounds (ps.map (linZQ a)) (by simpa using E)
    change 0≤spread _
    rw [G]
    exact sub_nonneg.mpr (H l L).2

theorem width_bounded_values (ps : List Q2) (a : Z2) (p q : Q2)
    (P : p∈ps) (Q : q∈ps) :
    |linZQ a p-linZQ a q|≤planarWidth ps a := by
  have N : ps≠[] := by intro E; simp [E] at P
  obtain ⟨l,L,u,U,H,G⟩ := spread_bounds (ps.map (linZQ a)) (by simpa using N)
  obtain ⟨Pl,Pu⟩ := H _ (List.mem_map.mpr ⟨p,P,rfl⟩)
  obtain ⟨Ql,Qu⟩ := H _ (List.mem_map.mpr ⟨q,Q,rfl⟩)
  change _≤spread _
  rw [G,abs_le]
  exact ⟨by linarith only [Pl,Qu],by linarith only [Pu,Ql]⟩

theorem width_attained (ps : List Q2) (N : ps≠[]) (a : Z2) :
    ∃ p∈ps,∃ q∈ps,planarWidth ps a=linZQ a q-linZQ a p := by
  obtain ⟨l,L,u,U,H,G⟩ := spread_bounds (ps.map (linZQ a)) (by simpa using N)
  obtain ⟨p,P,rfl⟩ := List.mem_map.mp L
  obtain ⟨q,Q,rfl⟩ := List.mem_map.mp U
  exact ⟨p,P,q,Q,G⟩

theorem all_vertex_sets_nonempty (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) (F : RationalFeasible base) : verticesOf base≠[] := by
  obtain ⟨v,V⟩ := F
  obtain ⟨p,P,_⟩ := vertex_dominates _ (bounded_points base W B) (v 0,v 1) (0,0) (fea_val base v W V)
  intro N
  change p∈verticesOf base at P
  simp [N] at P

theorem vertexWidth_band (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) (F : RationalFeasible base) (a : Z2) :
    ∃ l u, (normalBand base (vectorAt a)).lower=some l ∧
      (normalBand base (vectorAt a)).upper=some u ∧ l≤u ∧
      planarWidth (verticesOf base) a=u-l := by
  let c := vectorAt a
  let band := normalBand base c
  obtain ⟨l,u,L,U,T⟩ := normalBand_bounds c base W F B
  have E := normalBand_nonempty c base W F
  have reach (r : ℚ) (P : l≤r) (Q : r≤u) : ∃ v,System v base ∧ linZQ a (v 0,v 1)=r := by
    have J : band.Contains r := ⟨band.consistent E,by intro j J; cases Option.some.inj (L.symm.trans J); exact P,
      by intro j J; cases Option.some.inj (U.symm.trans J); exact Q⟩
    obtain ⟨v,V,R⟩ := (directionBand_exact ⟨2,base⟩ _ W (dense_scope c) r).mp J
    exact ⟨v,V,(lin_vectorAt a v).symm.trans R⟩
  obtain ⟨x,X,Xl⟩ := reach l le_rfl T
  obtain ⟨y,Y,Yu⟩ := reach u T le_rfl
  let d : Q2 := ((a.1:ℚ),(a.2:ℚ))
  have D (p : Q2) : dotQ d p=linZQ a p := rfl
  have DN (p : Q2) : dotQ (negateQ d) p= -linZQ a p := by unfold d dotQ negateQ linZQ; ring
  obtain ⟨p,P,E1⟩ := vertex_dominates _ (bounded_points base W B) (x 0,x 1) (negateQ d) (fea_val base x W X)
  obtain ⟨q,Q,E2⟩ := vertex_dominates _ (bounded_points base W B) (y 0,y 1) d (fea_val base y W Y)
  rw [DN,DN,Xl] at E1
  rw [D,D,Yu] at E2
  have Lower : u-l≤planarWidth (verticesOf base) a := by
    have G := (abs_le.mp (width_bounded_values _ a q p Q P)).2
    change linZQ a q-linZQ a p≤planarWidth (verticesOf base) a at G
    linarith only [E1,E2,G]
  have atBand (t : Q2) (H : t∈verticesOf base) : band.Contains (linZQ a t) := by
    have J := (input_point base W t).mp (vertex_admissible _ _ H)
    exact (directionBand_exact ⟨2,base⟩ _ W (dense_scope c) _).mpr
      ⟨pointVal t,J,by rw [lin_vectorAt]; rfl⟩
  obtain ⟨p',P',q',Q',A⟩ := width_attained _ (all_vertex_sets_nonempty base W B F) a
  have PL := (atBand p' P').2.1 l L
  have QU := (atBand q' Q').2.2 u U
  exact ⟨l,u,L,U,T,le_antisymm (by linarith only [A,PL,QU]) Lower⟩

#print axioms vertexWidth_band
end BurningVerified.Symbolic.Refute.Planar
