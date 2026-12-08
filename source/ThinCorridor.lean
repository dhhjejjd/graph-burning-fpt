import SymbolicLayout

namespace BurningVerified.Corridors
open CapacityList
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c))

/-- Retain the short edges for distances; remove them only from allocation. -/
abbrev Long := {e : Fin c // 1<G.len e}

noncomputable def longCount : ℕ := Fintype.card G.Long
noncomputable def longEquiv : G.Long ≃ Fin G.longCount := Fintype.equivFin _

def InteriorHome (H : G.Home) : Prop :=
  match H with
  | .mark _ => True
  | .inside _ x _ => 0<x

theorem homeOf_interior (v : G.Vertex) : G.InteriorHome (G.homeOf v) := by
  rcases v with a|⟨e,x⟩ <;> simp [homeOf,InteriorHome]

theorem canonical_cover (B : Fin m → G.Home) (C : G.Covers B) :
    G.Covers (fun i => G.homeOf (B i).loc) := by
  intro v
  obtain ⟨i,I⟩ := C v
  exact ⟨i,by simpa only [G.loc_homeOf] using I⟩

theorem gap_short (ss : List G.Source) (e : Fin c) (D : ¬1<G.len e) :
    G.gapLength m ss [] e=0 := by
  have E : G.len e-1=0 := by omega
  simp [gapLength,E]

noncomputable def thinDemands (B : Fin m → G.Home) (S : Finset (Fin m)) : List ℕ :=
  List.ofFn fun j : Fin G.longCount => G.gapLength m (G.specialSources B S) [] (G.longEquiv.symm j).val

theorem thinDemands_length (B : Fin m → G.Home) (S : Finset (Fin m)) :
    (G.thinDemands B S).length=G.longCount := List.length_ofFn

theorem thin_fits_iff (B : Fin m → G.Home) (S : Finset (Fin m)) :
    Fit S (G.thinDemands B S) ↔ ∃ O : Fin c→RSet m,
      (∀ e, Disjoint (O e) S) ∧
      (∀ e f, e≠f → Disjoint (O e) (O f)) ∧
      ∀ e, G.gapLength m (G.specialSources B S) [] e ≤ mass (O e) := by
  classical
  rw [thinDemands,indexed_fit_iff]
  constructor
  · rintro ⟨W,A,D,C⟩
    let O (e : Fin c) : RSet m := if E : 1<G.len e then W (G.longEquiv ⟨e,E⟩) else ∅
    refine ⟨O,?_,?_,?_⟩
    · intro e
      unfold O
      split <;> simp [A]
    · intro e f N
      by_cases E : 1<G.len e <;> by_cases F : 1<G.len f
      · have P : G.longEquiv ⟨e,E⟩ ≠ G.longEquiv ⟨f,F⟩ :=
          fun Q => N (congrArg Subtype.val (G.longEquiv.injective Q))
        simpa [O,E,F] using D _ _ P
      · simp [O,E,F]
      · simp [O,E,F]
      · simp [O,E,F]
    · intro e
      by_cases E : 1<G.len e
      · simpa [O,E] using C (G.longEquiv ⟨e,E⟩)
      · simp [O,E,G.gap_short (m:=m) _ e E]
  · rintro ⟨O,A,D,C⟩
    refine ⟨fun j => O (G.longEquiv.symm j).val, fun _ => A _, ?_,fun _ => C _⟩
    intro i j N
    exact D _ _ (fun E => N (G.longEquiv.symm.injective (Subtype.ext E)))

theorem fixed_geometry_thin_iff (B : Fin m → G.Home) (S : Finset (Fin m)) :
    (∃ O, G.GeometricForm B S O) ↔
    G.specialGood B S ∧ affineFeasible S (G.thinDemands B S) := by
  rw [← affineFeasible_iff,G.thin_fits_iff]
  constructor
  · rintro ⟨O,F⟩
    exact ⟨⟨F.small,F.marks,F.contact⟩,O,F.avoids,F.separate,F.enough⟩
  · rintro ⟨⟨N,A,Ball⟩,O,U,W,E⟩
    exact ⟨O,⟨N,A,Ball,U,W,E⟩⟩

/-- Normalization is performed before taking the marker leaders. Merely
    disallowing all corridor tags of length one would reject some old
    representations (coordinate zero denotes a marker). -/
theorem corridor_burning_thin_iff (default : G.Vertex) :
    (∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v) ↔
    ∃ (B : Fin m → G.Home) (S : Finset (Fin m)),
      (∀ i, G.InteriorHome (B i)) ∧
      G.specialGood B S ∧ affineFeasible S (G.thinDemands B S) := by
  constructor
  · rintro ⟨t,T,ss,H,A⟩
    obtain ⟨B,C⟩ := G.legal_to_cover default T H A
    let D : Fin m→G.Home := fun i => G.homeOf (B i).loc
    have W : G.Covers D := G.canonical_cover B C
    obtain ⟨L,P⟩ := G.exists_leaders D W
    refine ⟨D,specials L,fun i => G.homeOf_interior _,(G.fixed_geometry_thin_iff D _).mp ?_⟩
    exact ⟨G.ordinary D (specials L),⟨specials_size L,G.leaders_cover_marks P,
      G.specialSources_touch P,G.ordinary_avoids D _,fun _ _ N => G.ordinary_separate D _ N,
      G.exact_gap_fits D W L P⟩⟩
  · rintro ⟨B,S,_,H⟩
    obtain ⟨O,F⟩ := (G.fixed_geometry_thin_iff B S).mpr H
    exact G.geometric_form_legal default B S O F

#print axioms gap_short
#print axioms thin_fits_iff
#print axioms fixed_geometry_thin_iff
#print axioms corridor_burning_thin_iff
end BurningVerified.Corridors
