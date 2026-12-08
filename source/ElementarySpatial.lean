import TetraRounding
import PreferNative3
set_option maxHeartbeats 4000000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport ReducedScan _root_.BurningVerified.Symbolic.Refute.Lattice

def elementaryFrom (base : List Row) (U : Basis3) : Option Planar.Answer :=
  let T := bestTet (vertices (base.map rowData))
  let m := (measuredGram T U).metric
  if scopeCheck 3 base && decide (0<T.score) && basisCheck U && metricCheck3 m then
    if 2575≤16*m.g₁ then
      some (.inl (tripleList (roundedModel3 T U)))
    else solveSpatial (primitiveNormal (vector3 U.u)) 44 base
  else none

theorem elementaryFrom_checked (base : List Row) (U : Basis3) (r : Planar.Answer)
    (H : elementaryFrom base U=some r) :
    SliceOkay ⟨3,base⟩ 1322 2643 r := by
  unfold elementaryFrom at H
  dsimp only at H
  split at H
  · rename_i G
    simp only [Bool.and_eq_true,decide_eq_true_eq,basisCheck_spec,metricCheck3_spec] at G
    obtain ⟨⟨⟨S,P⟩,V⟩,R⟩ := G
    split at H
    · rename_i K
      have J := Option.some.inj H
      rw [← J]
      exact tetra_rounding_model base ((scoped_exact _ _).mp S) U V _ rfl P R K
    · exact solveSpatial_checked _ 44 base r H
  · contradiction

theorem primitiveFirst_short44 (base : List Row) (U : Basis3)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩)
    (V : U.Unimodular) (P : 0<(bestTet (vertices (base.map rowData))).score)
    (K : (16:ℚ)*(measuredGram (bestTet (vertices (base.map rowData))) U).metric.g₁<2575) :
    divisor (primitiveNormal (vector3 U.u))=1 ∧ HasShort base (primitiveNormal (vector3 U.u)) 44 := by
  let rs := base.map rowData
  let ps := vertices rs
  let T := bestTet ps
  let a := vector3 U.u
  let c := primitiveNormal a
  let w := spatialWidth ps (castQ a)
  have A : U.u≠(0,0,0) := by
    have G := (basis3_nonzero_iff U V (1,0,0)).mpr (by decide)
    simpa [Basis3.linear,zsum3] using G
  have N : ∃ i,a i≠0 := (castQ_nz _).mp (by
    change castQ (vector3 U.u)≠_
    rw [cast_vector3]
    exact fun Q=>A (rat3_zero_reflect U.u Q))
  have J : w^2≤12*(measuredGram T U).metric.g₁ := by
    change (spatialWidth ps (castQ (vector3 U.u)))^2≤12*sqQ3 (transposeT T (rat3 U.u))
    rw [cast_vector3]
    exact tet_outer_bound rs (bounded_points base W B) _ P
  have Small : w<44 := by
    by_contra! F
    have Q := square_le_of_abs 44 w (by norm_num; exact F)
    change (16:ℚ)*(measuredGram T U).metric.g₁<2575 at K
    linarith only [Q,J,K]
  have S : spatialWidth ps (castQ c)<44 := (normal_width_le ps a N).trans_lt Small
  have V' := bestTet_vertices ps P
  have F : RationalFeasible base := by
    let y := T.p₀
    have F1 : Feas rs y := vertex_admissible _ _ V'.1
    have F2 : Feas rs (pack (pointVal y)) := (pack_pointVal y).symm ▸ F1
    exact ⟨pointVal y,(pack_exact base W _).mp F2⟩
  exact ⟨primitiveNormal_primitive _ N,(width_hasShort_iff base W B F c 44).mp (by simpa using S)⟩

/-- This branch needs a checked reduced basis, not either external
    sharp flatness theorem. Greater energy gives an actual integer model;
    smaller energy gives a short exact slicing direction. -/
theorem elementaryFrom_total (base : List Row) (U : Basis3)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩)
    (V : U.Unimodular) (P : 0<(bestTet (vertices (base.map rowData))).score)
    (R : (measuredGram (bestTet (vertices (base.map rowData))) U).metric.Reduced) :
    ∃ r,elementaryFrom base U=some r ∧ SliceOkay ⟨3,base⟩ 1322 2643 r := by
  let T := bestTet (vertices (base.map rowData))
  let m := (measuredGram T U).metric
  have Test : (scopeCheck 3 base && decide (0<T.score) && basisCheck U && metricCheck3 m) = true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq,basisCheck_spec,metricCheck3_spec]
    exact ⟨⟨⟨(scoped_exact _ _).mpr W,P⟩,V⟩,R⟩
  by_cases G : 2575≤16*m.g₁
  · let r : Planar.Answer := .inl (tripleList (roundedModel3 T U))
    have E : elementaryFrom base U=some r := by unfold elementaryFrom; dsimp only; rw [if_pos Test,if_pos G]
    exact ⟨r,E,elementaryFrom_checked base U r E⟩
  · let a := primitiveNormal (vector3 U.u)
    obtain ⟨A,l,u,L,U',J,K⟩ := primitiveFirst_short44 base U W B V P (lt_of_not_ge G)
    have F : (normalBand base a).finiteLevels=some (ceilR l,u.floor) :=
      ((normalBand base a).finiteLevels_spec _ _).mpr ⟨l,u,L,U',rfl,rfl⟩
    obtain ⟨r,Q,_⟩ := solveSpatial_total a 44 base W A B (.inr ⟨_,_,F,levels_lt_width l u J 44 K⟩)
    have E : elementaryFrom base U=some r := by
      unfold elementaryFrom
      dsimp only
      rw [if_pos Test,if_neg G]
      exact Q
    exact ⟨r,E,elementaryFrom_checked base U r E⟩

def elementaryAuto (fuel : ℕ) (base : List Row) : Option Planar.Answer :=
  if scopeCheck 3 base then
    match completeProducer ⟨3,base⟩ with
    | some p => some (.inr p)
    | none => do
      let U ← lllPropose (bestTet (vertices (base.map rowData))) fuel false identity3
      elementaryFrom base U
  else none

theorem elementaryAuto_checked (fuel : ℕ) (base : List Row) (r : Planar.Answer)
    (H : elementaryAuto fuel base=some r) :
    SliceOkay ⟨3,base⟩ 1322 2643 r := by
  unfold elementaryAuto at H
  split at H
  · rename_i Sc
    have W := (scoped_exact _ _).mp Sc
    cases E : completeProducer ⟨3,base⟩ with
    | some p =>
      have J : Sum.inr p=r := by simpa [E] using H
      subst r
      have V := completeProducer_sound _ W p E
      obtain ⟨u,rfl⟩ := producer_is_close _ _ E
      exact ⟨V,rfl,by simp [proofShape,Shape.leaves],by simp [proofShape,Shape.nodes]⟩
    | none =>
      rw [E] at H
      obtain ⟨U,_,D⟩ := Option.bind_eq_some_iff.mp H
      exact elementaryFrom_checked base U r D
  · contradiction

#print axioms elementaryAuto_checked
#print axioms elementaryFrom_total
#print axioms elementaryFrom_checked
end BurningVerified.Symbolic.Refute.Spatial
