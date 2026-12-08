import LLLTotal3
import FastSharp
set_option maxHeartbeats 3800000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport ReducedScan _root_.BurningVerified.Symbolic.Refute.Lattice

theorem nativeProposes (base : List Row)
    (H : 0<(bestTet (vertices (base.map rowData))).score) :
    ∃ z,tryNative3 (recommendedFuel base) base=some z := by
  let ps := vertices (base.map rowData)
  let T := bestTet ps
  obtain ⟨U,E,V,R⟩ := recommendedFuel_suffices base H
  change lllPropose T (recommendedFuel base) false identity3=some U at E
  have C : (decide (0<T.score) && basisCheck U && metricCheck3 (measuredGram T U).metric) = true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq,basisCheck_spec,metricCheck3_spec]
    exact ⟨⟨H,V⟩,R⟩
  refine ⟨measuredPickPacked ps U,?_⟩
  unfold tryNative3
  dsimp only
  rw [if_pos H]
  rw [show lllPropose (bestTet (vertices (base.map rowData))) (recommendedFuel base) false identity3=some U from E]
  change tryMeasured3 base U=some (measuredPickPacked ps U)
  unfold tryMeasured3
  dsimp only
  rw [if_pos C]

def nativeMinimum3 (base : List Row) : Option (Fin 3→ℤ) :=
  let T := bestTet (vertices (base.map rowData))
  if T.score=0 then affineDirection base
  else (tryNative3 (recommendedFuel base) base).map fun z=>primitiveNormal (vector3 z)

def WidthMinimum (base : List Row) (a : Fin 3→ℤ) : Prop :=
  let ps := vertices (base.map rowData)
  divisor a=1 ∧ ∀ b : Fin 3→ℤ,(∃ i,b i≠0) →
    spatialWidth ps (castQ a)≤spatialWidth ps (castQ b)

theorem nativeMinimum3_exact (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (a : Fin 3→ℤ) (H : nativeMinimum3 base=some a) :
    WidthMinimum base a := by
  unfold nativeMinimum3 at H
  dsimp only at H
  split at H
  · obtain ⟨P,Z⟩ := affineDirection_sound base a H
    refine ⟨P,fun b _=>?_⟩
    rw [Z]
    exact spatialWidth_nonneg _ _
  · obtain ⟨z,Z,E⟩ := Option.map_eq_some_iff.mp H
    rw [← E]
    exact nativeNormalized_exact _ base W B z Z

theorem nativeMinimum3_total (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) :
    ∃ a,nativeMinimum3 base=some a ∧ WidthMinimum base a := by
  let T := bestTet (vertices (base.map rowData))
  by_cases P : T.score=0
  · obtain ⟨a,A⟩ := affineDirection_total base P
    have E : nativeMinimum3 base=some a := by simpa [nativeMinimum3,show (bestTet (vertices (base.map rowData))).score=0 from P] using A
    exact ⟨a,E,nativeMinimum3_exact base W B a E⟩
  · have H : 0<T.score := lt_of_le_of_ne (abs_nonneg T.det) (fun Q=>P Q.symm)
    obtain ⟨z,Z⟩ := nativeProposes base H
    have E : nativeMinimum3 base=some (primitiveNormal (vector3 z)) := by
      simp [nativeMinimum3,show (bestTet (vertices (base.map rowData))).score≠0 from P,Z]
    exact ⟨_,E,nativeMinimum3_exact base W B _ E⟩

def solveCertified67 (base : List Row) : Option Proof :=
  solveFast67 (recommendedFuel base) base

theorem solveCertified67_checked (base : List Row) (p : Proof) (H : solveCertified67 base=some p) :
    SliceOkay ⟨3,base⟩ 34 67 (.inr p) :=
  solveFast67_checked _ _ _ H

theorem solveCertified67_total (C : AllPlaneShort) (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩)
    (N : ¬∃ xs,Symbolic.check ⟨3,base⟩ xs=true)
    (Short : RationalFeasible base → ∃ a : Fin 3→ℤ,divisor a=1 ∧ HasShort base a 4) :
    ∃ p,solveCertified67 base=some p ∧ SliceOkay ⟨3,base⟩ 34 67 (.inr p) :=
  solveFast67_total _ C base W B N Short

#print axioms nativeMinimum3_total
#print axioms solveCertified67_total
end BurningVerified.Symbolic.Refute.Spatial
