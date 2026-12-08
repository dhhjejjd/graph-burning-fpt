import ThinOriginal
import ThinLeafNative

namespace BurningVerified.ThinAudit
open Corridors Symbolic

def singleEdge : Corridors (Fin 2) (Fin 1) :=
  ⟨fun _ => 0,fun _ => 1,fun _ => 1,fun _ => by decide⟩

/-- An old syntactically interior tag at coordinate zero can denote a marker.
    It must be normalized, not counted as a new placement option. -/
example : (Home.inside (G:=singleEdge) 0 0 (by decide)).loc =
    (Home.mark (G:=singleEdge) 0).loc := by
  exact singleEdge.site_zero 0

example : thinTags singleEdge = [Sum.inl 0,Sum.inl 1] := by decide
example : (thinLayouts singleEdge 2).length=4 := by decide

/-- Short corridors must stay in the metric. Removing the unique length-one
    edge loses a radius-one reachability fact between the two markers. -/
theorem short_metric :
    Ball singleEdge.Edge 1 (.inl 0) (.inl 1) ∧
    ¬Ball (fun (_ _ : singleEdge.Vertex) => False) 1 (.inl 0) (.inl 1) := by
  constructor
  · use 1
    refine ⟨le_rfl,?_⟩
    have step : singleEdge.Edge (singleEdge.site 0 0) (singleEdge.site 0 1) :=
      .fwd 0 0 (by decide)
    rw [singleEdge.site_zero 0,show singleEdge.site 0 1=Sum.inl 1 from singleEdge.site_end 0] at step
    exact Walk.step step (Walk.nil _)
  · rintro ⟨_,_,W⟩
    generalize es : (Sum.inl 1 : singleEdge.Vertex) = v at W
    cases W with
    | nil => cases es
    | step H _ => exact H

#print axioms short_metric
end BurningVerified.ThinAudit
