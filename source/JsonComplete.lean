import SemanticComplete
import ReplayJson

namespace BurningVerified.ReplayJson
open Corridors

structure ValidLayout (P : Problem) : Prop where
  ready : ∀ s∈P.ss,s.r<P.m
  order : (graphOf P.es).ByRadius ((graphOf P.es).records P.ss P.blocks)
  touches : ∀ s∈P.ss, ∃ a, Ball (graphOf P.es).Edge s.r s.home.loc (.inl a)
  marks : ∀ v, ∃ s∈P.ss, Ball (graphOf P.es).Edge s.r s.home.loc (.inl v)
  layout : ∀ e, ∃ start n,
    (graphOf P.es).tileFormat P.m e
      ((P.blocks.attach.filter (fun q => q.val.e==e)).map Subtype.val) start n ∧
    ∀ x, (start≤x ∧ x<start+n) ↔ (graphOf P.es).uncovered P.ss e x

theorem parsed_real_gap_accepted (text : String) (P : Problem)
    (E : (Lean.Json.parse text >>= parseProblem)=.ok P) (H : ValidLayout P) :
    acceptsText text=true := by
  unfold acceptsText
  rw [E]
  exact (graphOf P.es).verify_from_real_gap P.m P.ss P.blocks
    H.ready H.order H.touches H.marks H.layout

#print axioms parsed_real_gap_accepted
end BurningVerified.ReplayJson
