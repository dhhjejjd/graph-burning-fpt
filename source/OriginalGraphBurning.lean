import ComponentMarks
import CapacityEncoding

namespace BurningVerified

theorem empty_graph_burns {V : Type*} [IsEmpty V] (E : V → V → Prop) (m : ℕ) :
    ∃ t≤m, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v :=
  ⟨0,Nat.zero_le _,[],Legal.empty,fun v => isEmptyElim v⟩

/-- The finite-indexed arithmetic ownership normal form is exact for a
    nonempty finite connected simple graph, with the corridor model
    constructed rather than assumed. It works for every round bound on
    the same expansion. -/
theorem original_graph_normal_form {V : Type*} [Fintype V]
    (E : V → V → Prop) (sym : Std.Symm E) (ir : ∀ v, ¬E v v)
    (anchor : V) (conn : ∀ v, ∃ n, Walk E v anchor n) :
    ∃ h c, ∃ G : Corridors (Fin h) (Fin c), ∃ iso : G.Vertex ≃ V,
      0<h ∧ (∀ u v, G.Edge u v ↔ E (iso u) (iso v)) ∧
      ∀ m,
        (∃ t≤m, ∃ history, Legal E t history ∧ ∀ v, Burned E t history v) ↔
        ∃ (B : Fin m → G.Home) (S : Finset (Fin m)) (owner : Fin m → Option (Fin c)),
          G.DirectForm B S owner := by
  classical
  obtain ⟨h,c,G,iso,hh,edges⟩ := DartCorridors.finite_corridor_iso E sym ir anchor conn
  refine ⟨h,c,G,iso,hh,edges,?_⟩
  intro m
  exact (burns_iff_equiv iso edges m).symm.trans (G.direct_form_iff (iso.symm anchor))

theorem connected_graph_normal_form {V : Type*} [Fintype V] [Nonempty V]
    (E : V → V → Prop) (sym : Std.Symm E) (ir : ∀ v, ¬E v v)
    (conn : ∀ u v, ∃ n, Walk E u v n) :
    ∃ h c, ∃ G : Corridors (Fin h) (Fin c), ∃ iso : G.Vertex ≃ V,
      0<h ∧ (∀ u v, G.Edge u v ↔ E (iso u) (iso v)) ∧
      ∀ m,
        (∃ t≤m, ∃ history, Legal E t history ∧ ∀ v, Burned E t history v) ↔
        ∃ (B : Fin m → G.Home) (S : Finset (Fin m)) (owner : Fin m → Option (Fin c)),
          G.DirectForm B S owner := by
  obtain ⟨anchor⟩ := ‹Nonempty V›
  exact original_graph_normal_form E sym ir anchor (fun a => conn a anchor)

/-- Every nonempty finite simple graph, even if disconnected. A marker
    is added only to components consisting exclusively of degree-two vertices. -/
theorem arbitrary_graph_normal_form {V : Type*} [Fintype V] [Nonempty V]
    (E : V → V → Prop) (sym : Std.Symm E) (ir : ∀ v, ¬E v v) :
    ∃ h c, ∃ G : Corridors (Fin h) (Fin c), ∃ iso : G.Vertex ≃ V,
      0<h ∧ (∀ u v, G.Edge u v ↔ E (iso u) (iso v)) ∧
      ∀ m,
        (∃ t≤m, ∃ history, Legal E t history ∧ ∀ v, Burned E t history v) ↔
        ∃ (B : Fin m → G.Home) (S : Finset (Fin m)) (owner : Fin m → Option (Fin c)),
          G.DirectForm B S owner := by
  classical
  obtain ⟨anchor⟩ := ‹Nonempty V›
  let M := DartCorridors.componentMarking E
  obtain ⟨h,c,G,iso,hh,edges⟩ := DartCorridors.finite_corridor_iso_marking M sym ir anchor
    (DartCorridors.componentMarking_covers E)
  refine ⟨h,c,G,iso,hh,edges,?_⟩
  intro m
  exact (burns_iff_equiv iso edges m).symm.trans (G.direct_form_iff (iso.symm anchor))

#print axioms arbitrary_graph_normal_form
#print axioms empty_graph_burns
#print axioms original_graph_normal_form
#print axioms connected_graph_normal_form
end BurningVerified
