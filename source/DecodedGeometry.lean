import ModelDecode

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c}

/-- The interpretation preserves the centers and radii of the actual
    selected column vector, not merely some re-solved witness. -/
theorem payload_geometry (D : Payload C) (H : D.valid G m) :
    ∃ homes : Fin C.q → G.Home, ∃ ss : List G.Source,
      (∀ i, ∃ P : ∀ e, C.tag i = .inr e → (D.x i).toNat < G.len e,
        homes i = interpret G (C.tag i) (D.x i).toNat P) ∧
      (∀ s, s∈ss ↔ ∃ i, s = ⟨(D.r i).toNat,homes i⟩) ∧
      (∀ s∈ss, s.r<m) ∧
      (∀ a, ∃ s∈ss, Ball G.Edge s.r s.home.loc (.inl a)) ∧
      (∀ s∈ss, ∃ a, Ball G.Edge s.r s.home.loc (.inl a)) ∧
      (∀ e, D.d e = (G.gapLength m ss [] e:ℤ)) := by
  obtain ⟨_,R,HX,_,Cover,Gap⟩ := int_layout_to_nat G H.1
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  let L := layout C.tag
  let ss := sources G L (layoutVal x r) (layout_valid G HX)
  have Members (s : G.Source) : s∈ss ↔ ∃ i, s = ⟨r i,homeAt G HX i⟩ :=
    mem_layout_sources G HX s
  have Ready (s : G.Source) (S : s∈ss) : s.r<m := by
    obtain ⟨i,rfl⟩ := (Members s).mp S
    exact R i
  have Score (i : Fin C.q) (a : Fin h) :
      0 < (layoutScore G C.tag i a).eval (layoutVal x r) ↔
        Ball G.Edge (r i) (homeAt G HX i).loc (.inl a) :=
    coverExpr_exact G (layoutVal x r) (C.tag i) (.var (i,false)) (.var (i,true)) (HX i) a
  refine ⟨homeAt G HX,ss,fun i => ⟨HX i,rfl⟩,Members,Ready,?_,?_,?_⟩
  · intro a
    obtain ⟨i,I⟩ := Cover.1 a
    let s : G.Source := ⟨r i,homeAt G HX i⟩
    exact ⟨s,(Members s).mpr ⟨i,rfl⟩,(Score i a).mp I⟩
  · intro s S
    obtain ⟨i,rfl⟩ := (Members s).mp S
    obtain ⟨a,A⟩ := Cover.2 i
    exact ⟨a,(Score i a).mp A⟩
  · intro e
    calc
      D.d e = (gapVal G C.tag x r e:ℤ) := Gap e
      _ = (G.gapLength m ss [] e:ℤ) :=
        congrArg Int.ofNat (gapExpr_exact G L (layoutVal x r) (layout_valid G HX) m Ready e)

#print axioms payload_geometry
end BurningVerified.Symbolic.Compact
