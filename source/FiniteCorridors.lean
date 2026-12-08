import BurnTransport

namespace BurningVerified.Corridors

variable {M C M' C' : Type*} (G : Corridors M C)
variable (em : M' ≃ M) (ec : C' ≃ C)

def reindex : Corridors M' C' where
  left c := em.symm (G.left (ec c))
  right c := em.symm (G.right (ec c))
  len c := G.len (ec c)
  pos c := G.pos (ec c)

def reindexVertex : (G.reindex em ec).Vertex ≃ G.Vertex :=
  Equiv.sumCongr em (Equiv.sigmaCongr ec (fun _ => Equiv.refl _))

theorem reindex_site (c : C') (t : ℕ) :
    G.reindexVertex em ec ((G.reindex em ec).site c t) = G.site (ec c) t := by
  unfold site
  change (G.reindexVertex em ec) (if hz : t=0 then _ else if h : t < G.len (ec c) then _ else _) = _
  by_cases hz : t=0
  · simp only [hz,dif_pos,reindexVertex,reindex]
    change Sum.inl (em (em.symm (G.left (ec c)))) = _
    rw [em.apply_symm_apply]
  · by_cases h : t < G.len (ec c)
    · simp [hz,h,reindexVertex,reindex]
      rfl
    · simp [hz,h,reindexVertex,reindex]
      change Sum.inl (em (em.symm (G.right (ec c)))) = _
      rw [em.apply_symm_apply]

theorem reindex_edge (u v : (G.reindex em ec).Vertex) :
    (G.reindex em ec).Edge u v ↔ G.Edge (G.reindexVertex em ec u) (G.reindexVertex em ec v) := by
  constructor
  · intro H
    cases H with
    | fwd c i h =>
      rw [G.reindex_site em ec,G.reindex_site em ec]
      exact Edge.fwd _ _ h
    | bwd c i h =>
      rw [G.reindex_site em ec,G.reindex_site em ec]
      exact Edge.bwd _ _ h
  · intro H
    generalize U : G.reindexVertex em ec u=x at H
    generalize V : G.reindexVertex em ec v=y at H
    cases H with
    | fwd c i h =>
      let z := ec.symm c
      have A : u=(G.reindex em ec).site z i := by
        apply (G.reindexVertex em ec).injective
        rw [U,G.reindex_site em ec]
        simp [z]
      have B : v=(G.reindex em ec).site z (i+1) := by
        apply (G.reindexVertex em ec).injective
        rw [V,G.reindex_site em ec]
        simp [z]
      rw [A,B]
      exact Edge.fwd _ _ (by simpa [reindex,z] using h)
    | bwd c i h =>
      let z := ec.symm c
      have A : u=(G.reindex em ec).site z (i+1) := by
        apply (G.reindexVertex em ec).injective
        rw [U,G.reindex_site em ec]
        simp [z]
      have B : v=(G.reindex em ec).site z i := by
        apply (G.reindexVertex em ec).injective
        rw [V,G.reindex_site em ec]
        simp [z]
      rw [A,B]
      exact Edge.bwd _ _ (by simpa [reindex,z] using h)

end BurningVerified.Corridors

namespace BurningVerified.DartCorridors

/-- Directly supply the Fin-indexed structure expected by the solver. -/
theorem finite_corridor_iso_marking {V : Type*} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} [DecidableRel E] (M : Marking E) (sym : Std.Symm E)
    (ir : ∀ v, ¬E v v) (anchor : V) (cover : M.CoversComponents) :
    ∃ h c, ∃ G : Corridors (Fin h) (Fin c), ∃ iso : G.Vertex ≃ V,
      0 < h ∧ ∀ u v, G.Edge u v ↔ E (iso u) (iso v) := by
  classical
  let G := M.collapsed sym
  letI : Fintype M.Marker := Fintype.ofFinite _
  letI : Fintype (M.Chain sym) := Fintype.ofFinite _
  let em := (Fintype.equivFin M.Marker).symm
  let ec := (Fintype.equivFin (M.Chain sym)).symm
  let old := M.vertexEquiv sym ir cover
  have ⟨a,ma,_⟩ := cover anchor
  have P : 0 < Fintype.card M.Marker := Fintype.card_pos_iff.mpr ⟨⟨a,ma⟩⟩
  refine ⟨_,_,G.reindex em ec,(G.reindexVertex em ec).trans old,P,?_⟩
  intro a b
  exact (G.reindex_edge em ec a b).trans (M.adjacency_iff sym ir cover _ _)

theorem finite_corridor_iso {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] (sym : Std.Symm E) (ir : ∀ v, ¬E v v)
    (anchor : V) (conn : ∀ v, ∃ n, Walk E v anchor n) :
    ∃ h c, ∃ G : Corridors (Fin h) (Fin c), ∃ iso : G.Vertex ≃ V,
      0 < h ∧ ∀ u v, G.Edge u v ↔ E (iso u) (iso v) :=
  finite_corridor_iso_marking (canonical E anchor) sym ir anchor
    (fun v => ⟨anchor,anchor_mem E anchor,conn v⟩)

#print axioms finite_corridor_iso
end BurningVerified.DartCorridors
