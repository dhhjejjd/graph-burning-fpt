import ThinLeafNative
import ThinLayout

namespace BurningVerified.LeafBounds

open SimpleGraph
noncomputable section

theorem leaves_graphIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (I : G ≃g H) : leaves G=leaves H := by
  classical
  have D (v : V) : G.degree v=H.degree (I v) := by
    rw [← card_neighborSet_eq_degree,← card_neighborSet_eq_degree]
    exact Fintype.card_congr (I.mapNeighborSet v)
  have M : (leafVertices G).map I.toEquiv.toEmbedding=leafVertices H := by
    ext w
    obtain ⟨v,rfl⟩ := I.toEquiv.surjective w
    simp only [Finset.mem_map,leafVertices,Finset.mem_filter,Finset.mem_univ,true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨u,U,E⟩
      have F : u=v := I.toEquiv.injective E
      exact (D v).symm.trans (F ▸ U)
    · intro E
      exact ⟨v,(D v).trans E,rfl⟩
  unfold leaves
  rw [← M,Finset.card_map]

theorem maxLeaves_graphIso_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (I : G ≃g H) : maxLeaves G≤maxLeaves H := by
  apply maxLeaves_min G
  intro T TG B
  have R : G.map I.toEquiv = H := by
    ext a b
    obtain ⟨u,rfl⟩ := I.toEquiv.surjective a
    obtain ⟨v,rfl⟩ := I.toEquiv.surjective b
    exact ((Iso.map I.toEquiv G).map_rel_iff).trans I.map_rel_iff.symm
  have K : T.map I.toEquiv≤H :=
    (map_monotone I.toEquiv TG).trans (le_of_eq R)
  have C := (Iso.map I.toEquiv T).isTree_iff.mp B
  rw [leaves_graphIso (Iso.map I.toEquiv T)]
  exact maxLeaves_upper H _ K C

theorem maxLeaves_graphIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (I : G ≃g H) : maxLeaves G=maxLeaves H :=
  le_antisymm (maxLeaves_graphIso_le I) (maxLeaves_graphIso_le I.symm)

open Symbolic in
/-- The phase with genuine interior coordinates and the original graph
    have the same decision answer. The leaf bound applies to the demand
    list, not to the number of marked adjacency edges. -/
theorem connected_thin_normal_form {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) (conn : A.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ h≤markBound (maxLeaves A) ∧ 2*c≤portBound (maxLeaves A) ∧
      C.shortComponents≤h ∧
      (∀ ir : ∀ x, ¬C.Edge x x,
        C.longCount+(C.nativeMarkLeaves ir).card≤maxLeaves A+(C.shortComponents-1)) ∧
      (∀ a b, C.Edge a b ↔ A.Adj (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ ss, Legal A.Adj t ss ∧ ∀ v, Burned A.Adj t ss v) ↔
        ThinSymbolicFeasible C m := by
  obtain ⟨h,c,C,iso,H,M,P,E,_⟩ := bounded_corridor_connected A conn
  have ir : ∀ x, ¬C.Edge x x := fun x e => ((E x x).mp e).ne rfl
  let I : C.fullGraph ir ≃g A := ⟨iso,(E _ _).symm⟩
  have S : C.shortComponents≤h := C.shortComponents_le
  have B : ∀ j : ∀ x, ¬C.Edge x x,
      C.longCount+(C.nativeMarkLeaves j).card≤maxLeaves A+(C.shortComponents-1) := by
    intro j
    let J : C.fullGraph j ≃g A := I
    have G := C.longCount_native_shortComponents j (J.connected_iff.mpr conn)
    rwa [maxLeaves_graphIso J] at G
  exact ⟨h,c,C,iso,H,M,P,S,B,E,fun _ => (burns_iff_equiv iso E _).symm.trans
    (corridor_burning_thin_symbolic_iff C (.mark ⟨0,H⟩))⟩

#print axioms maxLeaves_graphIso
#print axioms connected_thin_normal_form
end
end BurningVerified.LeafBounds
