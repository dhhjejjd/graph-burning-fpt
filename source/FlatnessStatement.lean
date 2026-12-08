import RealBridge
set_option maxHeartbeats 5500000
namespace BurningVerified.Symbolic.Refute.Transport

/-- Direct mathematical input from the classical flatness theorem: two
    parallel supporting bounds in an integer direction. This is a Prop,
    not an axiom or a computational oracle. -/
def ClassicalQuadraticFlatness : Prop :=
  ∃ C : ℝ, ∀ d : ℕ,0<d → ∀ K : Set (RVec d),IsCompact K → Convex ℝ K →
    (interior K).Nonempty → (∀ z : Fin d→ℤ,(fun j=>(z j:ℝ))∉K) →
      ∃ a : Fin d→ℤ,(∃ j,a j≠0) ∧ ∃ l u : ℝ,
        (∀ x∈K,l≤realDot a x ∧ realDot a x≤u) ∧ u-l≤C*(d:ℝ)^2

theorem realFlatness_of_classical (F : ClassicalQuadraticFlatness) :
    ∃ c : ℕ, RealQuadraticFlatness c := by
  obtain ⟨C,K⟩ := F
  obtain ⟨c,Cc⟩ := exists_nat_ge C
  refine ⟨c,fun d D P Comp Conv I L=>?_⟩
  obtain ⟨a,N,l,u,B,H⟩ := K d D P Comp Conv I L
  refine ⟨a,N,fun x X y Y=>?_⟩
  obtain ⟨A,Bx⟩ := B x X
  obtain ⟨Q,R⟩ := B y Y
  have J : |realDot a x-realDot a y|≤u-l := abs_le.mpr
    ⟨by linarith only [A,R],by linarith only [Bx,Q]⟩
  have T : C*(d:ℝ)^2≤(c:ℝ)*(d:ℝ)^2 := mul_le_mul_of_nonneg_right Cc (sq_nonneg _)
  exact J.trans (H.trans (by simpa using T))

theorem uniformFlatness_of_classical (F : ClassicalQuadraticFlatness) :
    ∃ c : ℕ, UniformFlatness c := (realFlatness_of_classical F).imp rational_flatness_of_real

#print axioms uniformFlatness_of_classical
end BurningVerified.Symbolic.Refute.Transport

namespace BurningVerified.LeafBounds
open SimpleGraph Symbolic Symbolic.FastMatrix Symbolic.Refute Symbolic.Refute.Transport

theorem graph_burn_certified_bits_of_classical {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (conn : G.Connected) (F : ClassicalQuadraticFlatness) :
    ∃ c : ℕ, ∃ h p, ∃ C : Corridors (Fin h) (Fin p), ∃ iso : C.Vertex ≃ V,
      (∀ u v,C.Edge u v ↔ G.Adj (iso u) (iso v)) ∧
      ∀ m, (¬∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
        ∃ ps,refute C m ps=true ∧ proofBatchBits ps≤scheduleBudget (21*maxLeaves G+2)*
           uniformBatchBudget c (63*maxLeaves G+3) (matrices C m) := by
  obtain ⟨c,C⟩ := uniformFlatness_of_classical F
  exact ⟨c,graph_burn_certified_bit_budget G conn c C⟩

#print axioms graph_burn_certified_bits_of_classical
end BurningVerified.LeafBounds
