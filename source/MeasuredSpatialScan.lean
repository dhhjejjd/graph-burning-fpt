import RationalGram3
set_option maxHeartbeats 3800000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport ReducedScan

def measuredGram (T : Tet) (U : Basis3) : Gram3 :=
    exactGram3 (transposeT T (rat3 U.u)) (transposeT T (rat3 U.v)) (transposeT T (rat3 U.w))

def metricCheck3 (m : Metric3) : Bool :=
  decide (0<m.g₁ ∧ m.g₁/2≤m.g₂ ∧ m.g₁/4≤m.g₃ ∧ |m.m₁₂|≤1/2 ∧ |m.m₁₃|≤1/2 ∧ |m.m₂₃|≤1/2)

theorem metricCheck3_spec (m : Metric3) : metricCheck3 m=true ↔ m.Reduced := by
  simp [metricCheck3,Metric3.Reduced]

def basisCheck (U : Basis3) : Bool := decide (U.det=1 ∨ U.det= -1)

theorem basisCheck_spec (U : Basis3) : basisCheck U=true ↔ U.Unimodular := by
  simp [basisCheck,Basis3.Unimodular]

def measuredWidth (ps : List Q3) (U : Basis3) (z : Z3) : ℚ :=
  spatialWidth ps (rat3 (U.linear z))

def measuredPick (ps : List Q3) (U : Basis3) : Z3 :=
  U.linear (pick3Cached (measuredWidth ps U))

def basisRead (U : Basis3) (x : Q3) : Q3 :=
  (dotQ (rat3 U.u) x,dotQ (rat3 U.v) x,dotQ (rat3 U.w) x)

theorem eval_basisRead (U : Basis3) (z : Z3) (x : Q3) :
    dotQ (rat3 z) (basisRead U x)=dotQ (rat3 (U.linear z)) x := by
  unfold Basis3.linear
  rw [rat_zsum3]
  unfold basisRead qsum3 dotQ
  simp only [rat3]
  ring

theorem measuredWidth_pull (ps : List Q3) (U : Basis3) (z : Z3) :
    spatialWidth (ps.map (basisRead U)) (rat3 z)=measuredWidth ps U z := by
  unfold measuredWidth spatialWidth
  simp only [List.map_map,Function.comp_def,eval_basisRead]

/-- Compute transformed points once, before comparing any direction.
    This cancels large shear coefficients outside the inner loop. -/
def measuredPickPacked (ps : List Q3) (U : Basis3) : Z3 :=
  let ts := ps.map (basisRead U)
  U.linear (pick3Cached (fun z=>spatialWidth ts (rat3 z)))

theorem measuredPickPacked_eq (ps : List Q3) (U : Basis3) :
    measuredPickPacked ps U=measuredPick ps U := by
  unfold measuredPickPacked measuredPick
  simp only [measuredWidth_pull]

def tryMeasured3 (base : List Row) (U : Basis3) : Option Z3 :=
  let ps := vertices (base.map rowData)
  let T := bestTet ps
  if decide (0<T.score) && basisCheck U && metricCheck3 (measuredGram T U).metric then
    some (measuredPickPacked ps U)
  else none

theorem measured_energy (T : Tet) (U : Basis3) (R : (measuredGram T U).metric.Reduced) (z : Z3) :
    (measuredGram T U).metric.energy z.1 z.2.1 z.2.2=sqQ3 (transposeT T (rat3 (U.linear z))) := by
  unfold Basis3.linear
  rw [rat_zsum3,trilinear_transpose]
  exact gram_energy _ _ _ R z

theorem measuredPick_exact (base : List Row) (U : Basis3)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩)
    (V : U.Unimodular)
    (H : 0<(bestTet (vertices (base.map rowData))).score)
    (R : (measuredGram (bestTet (vertices (base.map rowData))) U).metric.Reduced) :
    let ps := vertices (base.map rowData)
    let a := measuredPick ps U
    a≠(0,0,0) ∧ ∀ b : Z3,b≠(0,0,0) → spatialWidth ps (rat3 a)≤spatialWidth ps (rat3 b) := by
  let rs := base.map rowData
  let ps := vertices rs
  let T := bestTet ps
  let w := measuredWidth ps U
  let m := (measuredGram T U).metric
  have In (z : Z3) : m.energy z.1 z.2.1 z.2.2≤3*(w z)^2 := by
    change (measuredGram T U).metric.energy z.1 z.2.1 z.2.2≤_
    rw [measured_energy T U R]
    exact tet_inner_bound ps _ H
  have Out : (w (1,0,0))^2≤12*m.g₁ := by
    have K : U.linear (1,0,0)=U.u := by simp [Basis3.linear,zsum3]
    change (spatialWidth ps (rat3 (U.linear (1,0,0))))^2≤12*sqQ3 (transposeT T (rat3 U.u))
    rw [K]
    exact tet_outer_bound rs (bounded_points base W B) _ H
  have NN (z : Z3) : 0≤w z := spatialWidth_nonneg _ _
  obtain ⟨N,C⟩ := pick3_exact m R w NN In Out
  rw [← pick3Cached_eq] at N C
  refine ⟨(basis3_nonzero_iff U V _).mpr N,?_⟩
  intro b B
  let z := U.coord b
  have J : U.linear z=b := basis3_surjective U V b
  have K : z≠(0,0,0) := (basis3_nonzero_iff U V _).mp (J.symm ▸ B)
  have L := C z K
  change spatialWidth ps (rat3 (measuredPick ps U))≤spatialWidth ps (rat3 (U.linear z)) at L
  rw [J] at L
  exact L

theorem tryMeasured3_exact (base : List Row) (U : Basis3)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩) (a : Z3)
    (Q : tryMeasured3 base U=some a) :
    let ps := vertices (base.map rowData)
    a≠(0,0,0) ∧ ∀ b : Z3,b≠(0,0,0) → spatialWidth ps (rat3 a)≤spatialWidth ps (rat3 b) := by
  unfold tryMeasured3 at Q
  dsimp only at Q
  split at Q
  · rename_i R
    simp only [Bool.and_eq_true,decide_eq_true_eq,basisCheck_spec,metricCheck3_spec] at R
    have X := Option.some.inj Q
    rw [← X,measuredPickPacked_eq]
    exact measuredPick_exact base U W B R.1.2 R.1.1 R.2
  · contradiction

#print axioms tryMeasured3_exact
end BurningVerified.Symbolic.Refute.Spatial
