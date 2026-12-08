import CollapseIso

namespace BurningVerified

section
variable {V W : Type*} {E : V → V → Prop} {F : W → W → Prop}

theorem Walk.mapVertices (f : V → W)
    (maps : ∀ u v, E u v → F (f u) (f v))
    {u v : V} {n : ℕ} (p : Walk E u v n) : Walk F (f u) (f v) n := by
  induction p with
  | nil => exact .nil _
  | step e _ ih => exact .step (maps _ _ e) ih

theorem walk_iff_equiv (e : V ≃ W)
    (edges : ∀ u v, E u v ↔ F (e u) (e v)) (u v : V) (n : ℕ) :
    Walk E u v n ↔ Walk F (e u) (e v) n := by
  constructor
  · exact Walk.mapVertices e (fun a b => (edges a b).mp)
  · intro p
    have H := p.mapVertices e.symm (fun a b h => (edges (e.symm a) (e.symm b)).mpr (by simpa using h))
    simpa using H

theorem ball_iff_equiv (e : V ≃ W)
    (edges : ∀ u v, E u v ↔ F (e u) (e v)) (u v : V) (n : ℕ) :
    Ball E n u v ↔ Ball F n (e u) (e v) := by
  unfold Ball
  simp only [walk_iff_equiv e edges]

def mapHistory (e : V → W) (h : List (ℕ×V)) : List (ℕ×W) :=
  h.map (fun c => (c.1,e c.2))

theorem burned_iff_equiv (e : V ≃ W)
    (edges : ∀ u v, E u v ↔ F (e u) (e v)) (h : List (ℕ×V)) (t : ℕ) (v : V) :
    Burned E t h v ↔ Burned F t (mapHistory e h) (e v) := by
  constructor
  · rintro ⟨c,hc,reach⟩
    exact ⟨(c.1,e c.2),List.mem_map.mpr ⟨c,hc,rfl⟩,(ball_iff_equiv e edges _ _ _).mp reach⟩
  · rintro ⟨c,hc,reach⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact ⟨b,hb,(ball_iff_equiv e edges _ _ _).mpr reach⟩

theorem legal_map (e : V ≃ W)
    (edges : ∀ u v, E u v ↔ F (e u) (e v)) {h : List (ℕ×V)} {t : ℕ}
    (legal : Legal E t h) : Legal F t (mapHistory e h) := by
  induction legal with
  | empty => exact .empty
  | add _ fresh ih =>
    apply Legal.add ih
    exact fun b => fresh ((burned_iff_equiv e edges _ _ _).mpr b)

theorem legal_iff_equiv (e : V ≃ W)
    (edges : ∀ u v, E u v ↔ F (e u) (e v)) (h : List (ℕ×V)) (t : ℕ) :
    Legal E t h ↔ Legal F t (mapHistory e h) := by
  constructor
  · exact legal_map e edges
  · intro hF
    have he : ∀ a b, F a b ↔ E (e.symm a) (e.symm b) :=
      fun a b => by simpa using (edges (e.symm a) (e.symm b)).symm
    have H := legal_map e.symm he hF
    simpa [mapHistory,List.map_map,Function.comp_def] using H

theorem burns_map (e : V ≃ W) (edges : ∀ u v, E u v ↔ F (e u) (e v))
    (m : ℕ) (H : ∃ t≤m, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v) :
    ∃ t≤m, ∃ h, Legal F t h ∧ ∀ v, Burned F t h v := by
  obtain ⟨t,T,h,L,B⟩ := H
  refine ⟨t,T,mapHistory e h,legal_map e edges L,?_⟩
  intro w
  have Z := (burned_iff_equiv e edges h t (e.symm w)).mp (B (e.symm w))
  simpa using Z

/-- Transport an actual legal schedule, not just ball covering. The same
    round bound works in either representation. -/
theorem burns_iff_equiv (e : V ≃ W)
    (edges : ∀ u v, E u v ↔ F (e u) (e v)) (m : ℕ) :
    (∃ t≤m, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v) ↔
    (∃ t≤m, ∃ h, Legal F t h ∧ ∀ v, Burned F t h v) :=
  ⟨burns_map e edges m,burns_map e.symm
    (fun a b => by simpa using (edges (e.symm a) (e.symm b)).symm) m⟩

end

namespace DartCorridors

theorem canonical_burning_iff {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] (sym : Std.Symm E) (ir : ∀ v, ¬E v v)
    (anchor : V) (conn : ∀ v, ∃ n, Walk E v anchor n) (m : ℕ) :
    let G := (canonical E anchor).collapsed sym
    (∃ t≤m, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v) ↔
      (∃ t≤m, ∃ h, Legal G.Edge t h ∧ ∀ v, Burned G.Edge t h v) := by
  obtain ⟨iso,edges⟩ := Marking.canonical_collapse E sym ir anchor conn
  exact (burns_iff_equiv iso edges m).symm

#print axioms burns_iff_equiv
#print axioms canonical_burning_iff

end DartCorridors
end BurningVerified
