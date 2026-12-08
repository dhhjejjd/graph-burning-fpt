import TightHull
set_option maxHeartbeats 1700000
namespace BurningVerified.Symbolic.Refute.Fourier

/-- A geometric version of the tight-row theorem: every such x is on the
    affine line through two feasible rational points. This also proves
    equality with the actual affine hull, independent of how equations
    for that hull are represented. -/
theorem tightHull_line (base : List Row) (F : RationalFeasible base) (x : ℕ→ℚ) :
    TightHull base x ↔
      ∃ p q : ℕ→ℚ,∃ t : ℚ,System p base ∧ System q base ∧ x=blend p q t := by
  constructor
  · intro T
    obtain ⟨p,P,S⟩ := strict_point base F
    obtain ⟨δ,D,K⟩ := step_targets base base p x (fun _ R=>R) P S T
    refine ⟨p,blend p x δ,δ⁻¹,P,K δ D.le le_rfl,?_⟩
    funext i
    unfold blend
    symm
    calc
      _ = (1-δ⁻¹*δ)*p i+δ⁻¹*δ*x i := by ring
      _ = x i := by rw [inv_mul_cancel₀ D.ne']; ring
  · rintro ⟨p,q,t,P,Q,rfl⟩ r R T
    rw [lin_blend,T p P,T q Q]
    ring

#print axioms tightHull_line
end BurningVerified.Symbolic.Refute.Fourier
