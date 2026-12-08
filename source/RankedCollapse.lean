import CollapseIso

namespace BurningVerified.DartCorridors.Marking
open Function
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : V → V → Prop} [DecidableRel E]
variable (M : Marking E) (sym : Std.Symm E)

variable (r : M.StartDart → ℕ)

def ordered_Keeps (a : M.StartDart) : Prop := r a < r (M.opposite sym a)

abbrev ordered_Chain := {a : M.StartDart // M.ordered_Keeps sym r a}

theorem ordered_opposite_keeps (rinj : Injective r) (a : M.StartDart) (h : ¬M.ordered_Keeps sym r a) (ir : ∀ v, ¬E v v) :
    M.ordered_Keeps sym r (M.opposite sym a) := by
  have ne : r (M.opposite sym a) ≠ r a := fun eq =>
    M.opposite_ne sym ir a (rinj eq)
  unfold ordered_Keeps at h ⊢
  rw [M.opposite_opposite sym]
  omega

theorem ordered_never_both_kept (a : M.StartDart) (ha : M.ordered_Keeps sym r a)
    (hb : M.ordered_Keeps sym r (M.opposite sym a)) : False := by
  unfold ordered_Keeps at ha hb
  rw [M.opposite_opposite sym] at hb
  omega

/-- Compress the two orientations to one corridor. The representation
    retains endpoint loops and multiple corridors having the same endpoints. -/
noncomputable def ordered_collapsed : Corridors M.Marker (M.ordered_Chain sym r) where
  left e := ⟨e.val.val.src,e.val.property⟩
  right e := ⟨(M.dartAt sym e.val (M.len sym e.val)).src, M.hitAt_end sym e.val⟩
  len e := M.len sym e.val
  pos e := M.len_pos sym e.val

noncomputable def ordered_project : (M.ordered_collapsed sym r).Vertex → V
  | .inl v => v.val
  | .inr ⟨e,i⟩ => (M.dartAt sym e.val (i.val+1)).src

theorem ordered_project_site (e : M.ordered_Chain sym r) (i : ℕ) (b : i ≤ M.len sym e.val) :
    M.ordered_project sym r ((M.ordered_collapsed sym r).site e i) = (M.dartAt sym e.val i).src := by
  by_cases i0 : i=0
  · subst i
    rw [Corridors.site_zero,dartAt_zero]
    rfl
  by_cases h : i < M.len sym e.val
  · have H : i-1+1=i := by omega
    let t : Fin ((M.ordered_collapsed sym r).len e-1) := ⟨i-1,by change i-1 < M.len sym e.val-1; omega⟩
    have q : t.val+1=i := H
    rw [← q,Corridors.site_inner]
    rfl
  · have q : i=(M.ordered_collapsed sym r).len e := by change i=M.len sym e.val; omega
    rw [q,Corridors.site_end]
    rfl

theorem ordered_inner_unmarked (e : M.ordered_Chain sym r) (i : Fin ((M.ordered_collapsed sym r).len e - 1)) :
    M.ordered_project sym r (.inr ⟨e,i⟩) ∉ M.marked := by
  have I := i.isLt
  change i.val < M.len sym e.val-1 at I
  exact M.unmarkedAt sym e.val _ (by omega) (by omega)

theorem ordered_project_injective : Injective (M.ordered_project sym r) := by
  rintro (a | ⟨a,i⟩) (b | ⟨b,j⟩) eq
  · exact congrArg Sum.inl (Subtype.ext eq)
  · exact False.elim (M.ordered_inner_unmarked sym r b j (eq ▸ a.property))
  · exact False.elim (M.ordered_inner_unmarked sym r a i (eq.symm ▸ b.property))
  · have I := i.isLt
    have J := j.isLt
    change i.val < M.len sym a.val-1 at I
    change j.val < M.len sym b.val-1 at J
    have tag := M.shared_interior sym (a:=a.val) (b:=b.val) (i:=i.val+1) (j:=j.val+1)
      (by omega) (by omega) (by omega) (by omega) eq
    rcases tag with ⟨ab,ij⟩ | ⟨ab,_⟩
    · have ab' : a=b := Subtype.ext ab
      subst b
      have k : i=j := Fin.ext (by omega)
      subst j
      rfl
    · exact False.elim (M.ordered_never_both_kept sym r a.val a.property (ab.symm ▸ b.property))

theorem ordered_project_surjective (rinj : Injective r) (ir : ∀ v, ¬E v v) (cover : M.CoversComponents) : Surjective (M.ordered_project sym r) := by
  classical
  intro v
  by_cases H : v ∈ M.marked
  · exact ⟨.inl ⟨v,H⟩,rfl⟩
  · have deg := M.outside_degree v H
    obtain ⟨u,U⟩ := Finset.card_pos.mp (by omega : 0 < (neighbors E v).card)
    let orig := Dart.mk v u ((mem_neighbors E).mp U)
    obtain ⟨⟨a,i⟩,A⟩ := (M.dartEquivCovered sym cover).surjective orig
    change M.dartAt sym a i.val=orig at A
    have S : (M.dartAt sym a i.val).src=v := by rw [A]; rfl
    have I := i.isLt
    have p := M.marked_src_if_zero sym a i.val (by rwa [S])
    by_cases keep : M.ordered_Keeps sym r a
    · exact ⟨(M.ordered_collapsed sym r).site ⟨a,keep⟩ i.val,
        (M.ordered_project_site sym r ⟨a,keep⟩ i.val (Nat.le_of_lt I)).trans S⟩
    · let b : M.ordered_Chain sym r := ⟨M.opposite sym a,M.ordered_opposite_keeps sym r rinj a keep ir⟩
      have R : M.len sym a-i.val ≤ M.len sym b.val := by
        change _ ≤ M.len sym (M.opposite sym a)
        rw [M.opposite_len sym]; omega
      exact ⟨(M.ordered_collapsed sym r).site b (M.len sym a-i.val), (M.ordered_project_site sym r b _ R).trans
        ((M.opposite_vertex sym a _ p I).trans S)⟩

noncomputable def ordered_vertexEquiv (rinj : Injective r) (ir : ∀ v, ¬E v v) (cover : M.CoversComponents) : (M.ordered_collapsed sym r).Vertex ≃ V :=
  Equiv.ofBijective _ ⟨M.ordered_project_injective sym r, M.ordered_project_surjective sym r rinj ir cover⟩

theorem ordered_originalEdge {u v : (M.ordered_collapsed sym r).Vertex} (h : (M.ordered_collapsed sym r).Edge u v) :
    E (M.ordered_project sym r u) (M.ordered_project sym r v) := by
  cases h with
  | fwd e t h =>
    rw [M.ordered_project_site sym r e t (by exact Nat.le_of_lt h),M.ordered_project_site sym r e (t+1) h,
      M.dartAt_src_next sym]
    exact (M.dartAt sym e.val t).adjacent
  | bwd e t h =>
    rw [M.ordered_project_site sym r e t (by exact Nat.le_of_lt h),M.ordered_project_site sym r e (t+1) h,
      M.dartAt_src_next sym]
    exact sym.symm _ _ (M.dartAt sym e.val t).adjacent

theorem ordered_lifts_dart (rinj : Injective r) (ir : ∀ v, ¬E v v) (cover : M.CoversComponents) (d : Dart E) :
    ∃ u v : (M.ordered_collapsed sym r).Vertex, (M.ordered_collapsed sym r).Edge u v ∧
      M.ordered_project sym r u=d.src ∧ M.ordered_project sym r v=d.dst := by
  classical
  obtain ⟨⟨a,i⟩,A⟩ := (M.dartEquivCovered sym cover).surjective d
  change M.dartAt sym a i.val=d at A
  have I := i.isLt
  by_cases keep : M.ordered_Keeps sym r a
  · let e : M.ordered_Chain sym r := ⟨a,keep⟩
    refine ⟨(M.ordered_collapsed sym r).site e i.val,(M.ordered_collapsed sym r).site e (i.val+1),
      Corridors.Edge.fwd _ _ I, ?_,?_⟩
    · rw [M.ordered_project_site sym r e _ I.le]
      exact congrArg Dart.src A
    · rw [M.ordered_project_site sym r e _ I,M.dartAt_src_next sym]
      exact congrArg Dart.dst A
  · let j := M.len sym a-1-i.val
    have J : j < M.len sym a := by omega
    let e : M.ordered_Chain sym r := ⟨M.opposite sym a,M.ordered_opposite_keeps sym r rinj a keep ir⟩
    have J' : j < M.len sym e.val := by change _ < M.len sym (M.opposite sym a); rwa [M.opposite_len sym]
    have rev := M.at_opposite sym a j J
    have k : M.len sym a-1-j=i.val := by dsimp [j]; omega
    rw [k,A] at rev
    refine ⟨(M.ordered_collapsed sym r).site e (j+1),(M.ordered_collapsed sym r).site e j,
      Corridors.Edge.bwd _ _ J', ?_,?_⟩
    · rw [M.ordered_project_site sym r e _ J',M.dartAt_src_next sym]
      exact congrArg Dart.dst rev
    · rw [M.ordered_project_site sym r e _ J'.le]
      exact congrArg Dart.src rev

theorem ordered_adjacency_iff (rinj : Injective r) (ir : ∀ v, ¬E v v) (cover : M.CoversComponents) (u v : (M.ordered_collapsed sym r).Vertex) :
    (M.ordered_collapsed sym r).Edge u v ↔ E (M.ordered_project sym r u) (M.ordered_project sym r v) := by
  constructor
  · exact M.ordered_originalEdge sym r
  · intro h
    let d := Dart.mk (M.ordered_project sym r u) (M.ordered_project sym r v) h
    obtain ⟨x,y,P,l,right⟩ := M.ordered_lifts_dart sym r rinj ir cover d
    have U : x=u := M.ordered_project_injective sym r l
    have V' : y=v := M.ordered_project_injective sym r right
    simpa [U,V'] using P


#print axioms ordered_adjacency_iff
end BurningVerified.DartCorridors.Marking
