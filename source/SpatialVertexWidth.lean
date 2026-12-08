import SpatialTetra
import PlanarVertexWidth
import ReducedEstimates
set_option maxHeartbeats 3000000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

def spatialWidth (ps : List Q3) (a : Q3) : ℚ := Planar.spread (ps.map (dotQ a))

theorem spatialWidth_nonneg (ps : List Q3) (a : Q3) : 0≤spatialWidth ps a := by
  by_cases E : ps=[]
  · simp [spatialWidth,Planar.spread,E]
  · obtain ⟨l,L,u,U,H,E⟩ := Planar.spread_bounds (ps.map (dotQ a)) (by simpa using E)
    change 0≤Planar.spread _
    rw [E]
    exact sub_nonneg.mpr (H l L).2

theorem spatialWidth_difference (ps : List Q3) (a p q : Q3) (P : p∈ps) (Q : q∈ps) :
    |dotQ a p-dotQ a q|≤spatialWidth ps a := by
  have N : ps≠[] := by intro X; simp [X] at P
  obtain ⟨l,_,u,_,H,E⟩ := Planar.spread_bounds (ps.map (dotQ a)) (by simpa using N)
  obtain ⟨A,B⟩ := H _ (List.mem_map.mpr ⟨p,P,rfl⟩)
  obtain ⟨C,D⟩ := H _ (List.mem_map.mpr ⟨q,Q,rfl⟩)
  change _≤Planar.spread _
  rw [E,abs_le]
  exact ⟨by linarith only [A,D],by linarith only [B,C]⟩

theorem spatialWidth_attained (ps : List Q3) (a : Q3) (N : ps≠[]) :
    ∃ p∈ps,∃ q∈ps,spatialWidth ps a=dotQ a q-dotQ a p := by
  obtain ⟨l,L,u,U,H,E⟩ := Planar.spread_bounds (ps.map (dotQ a)) (by simpa using N)
  obtain ⟨p,P,rfl⟩ := List.mem_map.mp L
  obtain ⟨q,Q,rfl⟩ := List.mem_map.mp U
  exact ⟨p,P,q,Q,E⟩

theorem spatialWidth_band (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base) (a : Fin 3→ℤ) :
    ∃ l u, (normalBand base a).lower=some l ∧ (normalBand base a).upper=some u ∧ l≤u ∧
      spatialWidth (vertices (base.map rowData)) (castQ a)=u-l := by
  let band := normalBand base a
  let rs := base.map rowData
  let ps := vertices rs
  obtain ⟨l,u,L,U,J⟩ := normalBand_bounds a base W F B
  have Emp := normalBand_nonempty a base W F
  have exactBand z : band.Contains z ↔ ∃ v,System v base ∧ lin v (denseTerms a)=z := by
    change (directionBand ⟨3,base⟩ _).Contains z ↔ _
    exact directionBand_exact ⟨3,base⟩ _ W (dense_scope a) z
  have reach (z : ℚ) (A : l≤z) (C : z≤u) : ∃ v,System v base ∧ lin v (denseTerms a)=z := by
    apply (exactBand z).mp
    change band.lower=some l at L
    change band.upper=some u at U
    change band.empty=false at Emp
    simp [RationalBand.Contains,band.consistent Emp,L,U,A,C]
  obtain ⟨x,X,Ex⟩ := reach u J le_rfl
  obtain ⟨y,Y,Ey⟩ := reach l le_rfl J
  have Bd := bounded_points base W B
  obtain ⟨p,P,E⟩ := vertex_dominates rs Bd (pack x) (castQ a) ((pack_exact base W x).mpr X)
  obtain ⟨q,Q,G⟩ := vertex_dominates rs Bd (pack y) (negateQ (castQ a)) ((pack_exact base W y).mpr Y)
  rw [lin_castQ] at Ex Ey
  rw [neg_dot_left,neg_dot_left] at G
  have I := (abs_le.mp (spatialWidth_difference ps (castQ a) p q P Q)).2
  have Lower : u-l≤spatialWidth ps (castQ a) := by
    linarith only [E,G,Ex,Ey,I]
  have N : ps≠[] := fun Z=>by change p∈ps at P; simp [Z] at P
  obtain ⟨v,V,w,W',S⟩ := spatialWidth_attained ps (castQ a) N
  have inBand (z : Q3) (Z : z∈ps) : band.Contains (dotQ (castQ a) z) := by
    have V : Feas (base.map rowData) (pack (pointVal z)) := (pack_pointVal z).symm ▸ vertex_admissible _ _ Z
    refine (exactBand _).mpr ⟨pointVal z,(pack_exact base W _).mp V,?_⟩
    rw [lin_castQ,pack_pointVal]
  have VL := (inBand v V).2.1 l L
  have WU := (inBand w W').2.2 u U
  have Upper : spatialWidth ps (castQ a)≤u-l := by
    linarith only [S,VL,WU]
  exact ⟨l,u,L,U,J,le_antisymm Upper Lower⟩

def sqQ3 (a : Q3) : ℚ := a.1^2+a.2.1^2+a.2.2^2

theorem tet_inner_bound (ps : List Q3) (a : Q3) (H : 0<(bestTet ps).score) :
    sqQ3 (transposeT (bestTet ps) a)≤3*(spatialWidth ps a)^2 := by
  let T := bestTet ps
  obtain ⟨A,B,C,D⟩ := bestTet_vertices ps H
  change (dotQ a T.first)^2+(dotQ a T.second)^2+(dotQ a T.third)^2≤_
  unfold Tet.first Tet.second Tet.third
  simp only [dot_sub]
  exact ReducedScan.simplexSq3 _ _ _ _
    (spatialWidth_difference ps a _ _ B A) (spatialWidth_difference ps a _ _ C A)
    (spatialWidth_difference ps a _ _ D A)

theorem tet_outer_bound (rs : List QRow) (B : QBound rs) (a : Q3) (H : 0<(bestTet (vertices rs)).score) :
    (spatialWidth (vertices rs) a)^2≤12*sqQ3 (transposeT (bestTet (vertices rs)) a) := by
  let ps := vertices rs
  let T := bestTet ps
  let c := transposeT T a
  have D : T.det≠0 := abs_pos.mp H
  have N : ps≠[] := fun E=>by
    have J := (bestTet_vertices ps H).1
    simp [E] at J
  obtain ⟨p,P,q,Q,S⟩ := spatialWidth_attained ps a N
  have aux (x : Q3) (X : x∈ps) : |dotQ a x-dotQ a T.p₀|≤|c.1|+|c.2.1|+|c.2.2| := by
    obtain ⟨X1,X2,X3⟩ := bestTet_encloses rs B x (vertex_admissible _ _ X) H
    have M := dot_unit_box c (tetCoords T x) X1 X2 X3
    rw [tet_objective T x a D,add_sub_cancel_left]
    exact M
  have U := (abs_le.mp (aux p P)).1
  have V := (abs_le.mp (aux q Q)).2
  have E : spatialWidth ps a≤2*(|c.1|+|c.2.1|+|c.2.2|) := by linarith only [S,U,V]
  exact ReducedScan.boxSq3 _ _ _ _ (spatialWidth_nonneg ps a) E

#print axioms spatialWidth_band
#print axioms tet_inner_bound
#print axioms tet_outer_bound
end BurningVerified.Symbolic.Refute.Spatial
