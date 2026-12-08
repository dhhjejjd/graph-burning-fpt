import OrientedCorridors
import CorridorRecovery
import Mathlib.Data.Fintype.EquivFin

namespace BurningVerified.DartCorridors.Marking
open Function
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : V → V → Prop} [DecidableRel E]
variable (M : Marking E) (sym : Std.Symm E)

noncomputable def rank (a : M.StartDart) : ℕ :=
  (Fintype.equivFin M.StartDart a).val

theorem rank_inj : Injective M.rank := by
  intro a b h
  apply (Fintype.equivFin M.StartDart).injective
  exact Fin.ext h

def Keeps (a : M.StartDart) : Prop := M.rank a < M.rank (M.opposite sym a)

abbrev Chain := {a : M.StartDart // M.Keeps sym a}
abbrev Marker := {v : V // v ∈ M.marked}

theorem opposite_keeps (a : M.StartDart) (h : ¬M.Keeps sym a) (ir : ∀ v, ¬E v v) :
    M.Keeps sym (M.opposite sym a) := by
  have ne : M.rank (M.opposite sym a) ≠ M.rank a := fun eq =>
    M.opposite_ne sym ir a (M.rank_inj eq)
  unfold Keeps at h ⊢
  rw [M.opposite_opposite sym]
  omega

theorem never_both_kept (a : M.StartDart) (ha : M.Keeps sym a)
    (hb : M.Keeps sym (M.opposite sym a)) : False := by
  unfold Keeps at ha hb
  rw [M.opposite_opposite sym] at hb
  omega

/-- Compress the two orientations to one corridor. The representation
    retains endpoint loops and multiple corridors having the same endpoints. -/
noncomputable def collapsed : Corridors M.Marker (M.Chain sym) where
  left e := ⟨e.val.val.src,e.val.property⟩
  right e := ⟨(M.dartAt sym e.val (M.len sym e.val)).src, M.hitAt_end sym e.val⟩
  len e := M.len sym e.val
  pos e := M.len_pos sym e.val

noncomputable def project : (M.collapsed sym).Vertex → V
  | .inl v => v.val
  | .inr ⟨e,i⟩ => (M.dartAt sym e.val (i.val+1)).src

theorem project_site (e : M.Chain sym) (i : ℕ) (b : i ≤ M.len sym e.val) :
    M.project sym ((M.collapsed sym).site e i) = (M.dartAt sym e.val i).src := by
  by_cases i0 : i=0
  · subst i
    rw [Corridors.site_zero,dartAt_zero]
    rfl
  by_cases h : i < M.len sym e.val
  · have H : i-1+1=i := by omega
    let t : Fin ((M.collapsed sym).len e-1) := ⟨i-1,by change i-1 < M.len sym e.val-1; omega⟩
    have q : t.val+1=i := H
    rw [← q,Corridors.site_inner]
    rfl
  · have q : i=(M.collapsed sym).len e := by change i=M.len sym e.val; omega
    rw [q,Corridors.site_end]
    rfl

theorem inner_unmarked (e : M.Chain sym) (i : Fin ((M.collapsed sym).len e - 1)) :
    M.project sym (.inr ⟨e,i⟩) ∉ M.marked := by
  have I := i.isLt
  change i.val < M.len sym e.val-1 at I
  exact M.unmarkedAt sym e.val _ (by omega) (by omega)

theorem project_injective : Injective (M.project sym) := by
  rintro (a | ⟨a,i⟩) (b | ⟨b,j⟩) eq
  · exact congrArg Sum.inl (Subtype.ext eq)
  · exact False.elim (M.inner_unmarked sym b j (eq ▸ a.property))
  · exact False.elim (M.inner_unmarked sym a i (eq.symm ▸ b.property))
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
    · exact False.elim (M.never_both_kept sym a.val a.property (ab.symm ▸ b.property))

theorem marked_src_if_zero (a : M.StartDart) (i : ℕ)
    (h : (M.dartAt sym a i).src ∉ M.marked) : 0 < i := by
  by_contra! r
  have p : i=0 := by omega
  exact h (by simpa [p] using a.property)

theorem opposite_vertex (a : M.StartDart) (i : ℕ) (hi0 : 0 < i) (hi1 : i < M.len sym a) :
    (M.dartAt sym (M.opposite sym a) (M.len sym a-i)).src = (M.dartAt sym a i).src := by
  rw [M.at_opposite sym a _ (by omega),Dart.rev_src,← M.dartAt_src_next sym]
  congr 2
  omega

theorem project_surjective (ir : ∀ v, ¬E v v) (cover : M.CoversComponents) : Surjective (M.project sym) := by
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
    by_cases keep : M.Keeps sym a
    · exact ⟨(M.collapsed sym).site ⟨a,keep⟩ i.val,
        (M.project_site sym ⟨a,keep⟩ i.val (Nat.le_of_lt I)).trans S⟩
    · let b : M.Chain sym := ⟨M.opposite sym a,M.opposite_keeps sym a keep ir⟩
      have R : M.len sym a-i.val ≤ M.len sym b.val := by
        change _ ≤ M.len sym (M.opposite sym a)
        rw [M.opposite_len sym]; omega
      exact ⟨(M.collapsed sym).site b (M.len sym a-i.val), (M.project_site sym b _ R).trans
        ((M.opposite_vertex sym a _ p I).trans S)⟩

noncomputable def vertexEquiv (ir : ∀ v, ¬E v v) (cover : M.CoversComponents) : (M.collapsed sym).Vertex ≃ V :=
  Equiv.ofBijective _ ⟨M.project_injective sym, M.project_surjective sym ir cover⟩

theorem originalEdge {u v : (M.collapsed sym).Vertex} (h : (M.collapsed sym).Edge u v) :
    E (M.project sym u) (M.project sym v) := by
  cases h with
  | fwd e t h =>
    rw [M.project_site sym e t (by exact Nat.le_of_lt h),M.project_site sym e (t+1) h,
      M.dartAt_src_next sym]
    exact (M.dartAt sym e.val t).adjacent
  | bwd e t h =>
    rw [M.project_site sym e t (by exact Nat.le_of_lt h),M.project_site sym e (t+1) h,
      M.dartAt_src_next sym]
    exact sym.symm _ _ (M.dartAt sym e.val t).adjacent

theorem lifts_dart (ir : ∀ v, ¬E v v) (cover : M.CoversComponents) (d : Dart E) :
    ∃ u v : (M.collapsed sym).Vertex, (M.collapsed sym).Edge u v ∧
      M.project sym u=d.src ∧ M.project sym v=d.dst := by
  classical
  obtain ⟨⟨a,i⟩,A⟩ := (M.dartEquivCovered sym cover).surjective d
  change M.dartAt sym a i.val=d at A
  have I := i.isLt
  by_cases keep : M.Keeps sym a
  · let e : M.Chain sym := ⟨a,keep⟩
    refine ⟨(M.collapsed sym).site e i.val,(M.collapsed sym).site e (i.val+1),
      Corridors.Edge.fwd _ _ I, ?_,?_⟩
    · rw [M.project_site sym e _ I.le]
      exact congrArg Dart.src A
    · rw [M.project_site sym e _ I,M.dartAt_src_next sym]
      exact congrArg Dart.dst A
  · let j := M.len sym a-1-i.val
    have J : j < M.len sym a := by omega
    let e : M.Chain sym := ⟨M.opposite sym a,M.opposite_keeps sym a keep ir⟩
    have J' : j < M.len sym e.val := by change _ < M.len sym (M.opposite sym a); rwa [M.opposite_len sym]
    have rev := M.at_opposite sym a j J
    have k : M.len sym a-1-j=i.val := by dsimp [j]; omega
    rw [k,A] at rev
    refine ⟨(M.collapsed sym).site e (j+1),(M.collapsed sym).site e j,
      Corridors.Edge.bwd _ _ J', ?_,?_⟩
    · rw [M.project_site sym e _ J',M.dartAt_src_next sym]
      exact congrArg Dart.dst rev
    · rw [M.project_site sym e _ J'.le]
      exact congrArg Dart.src rev

theorem adjacency_iff (ir : ∀ v, ¬E v v) (cover : M.CoversComponents) (u v : (M.collapsed sym).Vertex) :
    (M.collapsed sym).Edge u v ↔ E (M.project sym u) (M.project sym v) := by
  constructor
  · exact M.originalEdge sym
  · intro h
    let d := Dart.mk (M.project sym u) (M.project sym v) h
    obtain ⟨x,y,P,l,r⟩ := M.lifts_dart sym ir cover d
    have U : x=u := M.project_injective sym l
    have V' : y=v := M.project_injective sym r
    simpa [U,V'] using P

/-- Every finite connected simple graph with a specified vertex admits the
    exact corridor expansion used by the earlier verified solver. -/
theorem canonical_collapse (E : V → V → Prop) [DecidableRel E] (sym : Std.Symm E)
    (ir : ∀ v, ¬E v v) (anchor : V) (conn : ∀ v, ∃ n, Walk E v anchor n) :
    let M := canonical E anchor
    ∃ iso : (M.collapsed sym).Vertex ≃ V,
      ∀ u v, (M.collapsed sym).Edge u v ↔ E (iso u) (iso v) := by
  let M := canonical E anchor
  have ma : anchor ∈ M.marked := anchor_mem E anchor
  have cov : M.CoversComponents := fun v => ⟨anchor,ma,conn v⟩
  exact ⟨M.vertexEquiv sym ir cov,M.adjacency_iff sym ir cov⟩

#print axioms project_injective
#print axioms adjacency_iff
#print axioms canonical_collapse
end BurningVerified.DartCorridors.Marking
