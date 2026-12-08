import AffineGraphBridge
import LeafBoundary

namespace BurningVerified

/-- Parameter-bounded logical reduction from the original graph, with
    affine allocation constraints once the numerical geometry is fixed.
    The outer variables B and S are not yet compiled as integer geometry. -/
theorem connected_affine_normal_form {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (conn : G.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ h≤LeafBounds.markBound (LeafBounds.maxLeaves G) ∧
      2*c≤LeafBounds.portBound (LeafBounds.maxLeaves G) ∧
      (∀ a b, C.Edge a b ↔ G.Adj (iso a) (iso b)) ∧
      ∀ m,
        (∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
        ∃ (B : Fin m → C.Home) (S : Finset (Fin m)),
          C.specialGood B S ∧ Corridors.affineFeasible S (C.demands B S) := by
  classical
  obtain ⟨h,c,C,iso,pos,hb,cb,edges,_⟩ := LeafBounds.bounded_corridor_connected G conn
  obtain ⟨a⟩ := conn.nonempty
  exact ⟨h,c,C,iso,pos,hb,cb,edges,fun m =>
    (burns_iff_equiv iso edges m).symm.trans (C.corridor_burning_affine_iff (iso.symm a))⟩

#print axioms connected_affine_normal_form
end BurningVerified
