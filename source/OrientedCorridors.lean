import DartSections
import DartCorridors

namespace BurningVerified.DartCorridors.Marking
open Function
open scoped Function
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : V → V → Prop} [DecidableRel E]
variable (M : Marking E) (sym : Std.Symm E)

abbrev StartDart := {a : Dart E // a.src ∈ M.marked}

noncomputable def len (a : M.StartDart) : ℕ :=
  DartCycle.span (M.advance sym) (M.advance_injective sym) (fun a => a.src ∈ M.marked) a

noncomputable def dartAt (a : M.StartDart) (i : ℕ) : Dart E :=
  (M.advance sym)^[i] a.val

@[simp] theorem dartAt_zero (a : M.StartDart) : M.dartAt sym a 0 = a.val := rfl

@[simp] theorem dartAt_next (a : M.StartDart) (i : ℕ) :
    M.dartAt sym a (i+1) = M.advance sym (M.dartAt sym a i) :=
  Function.iterate_succ_apply' _ _ _

theorem dartAt_src_next (a : M.StartDart) (i : ℕ) :
    (M.dartAt sym a (i+1)).src = (M.dartAt sym a i).dst := by simp

theorem len_pos (a : M.StartDart) : 0 < M.len sym a :=
  DartCycle.span_pos (M.advance sym) (M.advance_injective sym) _ a

theorem hitAt_end (a : M.StartDart) : (M.dartAt sym a (M.len sym a)).src ∈ M.marked :=
  DartCycle.span_hits (M.advance sym) (M.advance_injective sym) _ a

theorem unmarkedAt (a : M.StartDart) (i : ℕ) (pos : 0 < i) (before : i < M.len sym a) :
    (M.dartAt sym a i).src ∉ M.marked :=
  DartCycle.no_marker_between (M.advance sym) (M.advance_injective sym) _ a i pos before

abbrev Places := Σ a : M.StartDart, Fin (M.len sym a)

theorem dartPlace_inj :
    Injective (fun z : M.Places sym => M.dartAt sym z.1 z.2.val) :=
  DartCycle.readSlot_injective (M.advance sym) (M.advance_injective sym) (fun a => a.src ∈ M.marked)

theorem same_dartAt {a b : M.StartDart} {i j : ℕ} (hi : i < M.len sym a) (hj : j < M.len sym b)
    (same : M.dartAt sym a i = M.dartAt sym b j) : a=b ∧ i=j := by
  have eq : (⟨a,⟨i,hi⟩⟩ : M.Places sym) = ⟨b,⟨j,hj⟩⟩ := M.dartPlace_inj sym same
  exact ⟨congrArg Sigma.fst eq,congrArg (fun z : M.Places sym => z.2.val) eq⟩

/-- This bijection enumerates all original directed edges exactly once,
    including when a corridor's two marker endpoints coincide. -/
noncomputable def dartEquivCovered (cover : M.CoversComponents) : M.Places sym ≃ Dart E :=
  DartCycle.orbit_sections (M.advance sym) (M.advance_injective sym)
    (fun a => a.src ∈ M.marked) (M.hits_of_covered sym cover)

noncomputable def dartEquiv (anchor : V) (marked : anchor ∈ M.marked)
    (conn : ∀ v, ∃ n, Walk E v anchor n) : M.Places sym ≃ Dart E :=
  M.dartEquivCovered sym (fun v => ⟨anchor,marked,conn v⟩)


theorem next_reverse_at_mark (a : M.StartDart) :
    M.advance sym (a.val.rev sym) = a.val := by
  simp [advance,M.turn_marked a.val a.property]

/-- The opposite orientation starts at the reversal of the last actual
    dart, not at the artificial U-turn past the last marker. -/
noncomputable def opposite (a : M.StartDart) : M.StartDart :=
  ⟨(M.dartAt sym a (M.len sym a-1)).rev sym, by
    rw [Dart.rev_src,← M.dartAt_src_next sym]
    have e : M.len sym a-1+1=M.len sym a := by have h := M.len_pos sym a; omega
    rw [e]
    exact M.hitAt_end sym a⟩

theorem at_opposite (a : M.StartDart) (i : ℕ) (h : i < M.len sym a) :
    M.dartAt sym (M.opposite sym a) i = (M.dartAt sym a (M.len sym a-1-i)).rev sym := by
  have S := M.unwind sym (M.dartAt sym a (M.len sym a-1-i)) i
  unfold dartAt at S
  rw [← Function.iterate_add_apply,show i+(M.len sym a-1-i)=M.len sym a-1 by omega] at S
  exact S

theorem opposite_len (a : M.StartDart) : M.len sym (M.opposite sym a) = M.len sym a := by
  have P := M.len_pos sym a
  apply DartCycle.span_unique
  · exact P
  · change (M.dartAt sym (M.opposite sym a) (M.len sym a)).src ∈ M.marked
    have q : M.len sym a - 1 + 1 = M.len sym a := by omega
    have S := M.at_opposite sym a (M.len sym a-1) (by omega)
    rw [Nat.sub_self,dartAt_zero] at S
    rw [← q,dartAt_next,S,M.next_reverse_at_mark sym]
    exact a.property
  · intro i ip ib
    change (M.dartAt sym (M.opposite sym a) i).src ∉ M.marked
    rw [M.at_opposite sym a i ib,Dart.rev_src,← M.dartAt_src_next sym]
    exact M.unmarkedAt sym a _ (by omega) (by omega)

@[simp] theorem opposite_opposite (a : M.StartDart) :
    M.opposite sym (M.opposite sym a) = a := by
  apply Subtype.ext
  change (M.dartAt sym (M.opposite sym a) (M.len sym (M.opposite sym a)-1)).rev sym = _
  rw [M.opposite_len sym,M.at_opposite sym a _ (by have h := M.len_pos sym a; omega),
    Nat.sub_self,dartAt_zero,Dart.rev_rev]

theorem opposite_ne (irreflexive : ∀ v, ¬E v v) (a : M.StartDart) :
    M.opposite sym a ≠ a := by
  intro eq
  let n := M.len sym a
  have P : 0 < n := M.len_pos sym a
  by_cases par : n%2=1
  · let i := (n-1)/2
    have I : i < n := by dsimp [i]; omega
    have j : n-1-i=i := by dsimp [i]; omega
    have H := M.at_opposite sym a i I
    rw [eq,show M.len sym a=n from rfl,j] at H
    have S := congrArg Dart.src H
    have Q := (M.dartAt sym a i).adjacent
    rw [Dart.rev_src] at S
    exact irreflexive _ (by rw [← S] at Q; exact Q)
  · let i := n/2
    have I : i < n := by dsimp [i]; omega
    have I0 : 0 < i := by dsimp [i]; omega
    have j : n-1-i=i-1 := by dsimp [i]; omega
    have q : i-1+1=i := by omega
    have H := M.at_opposite sym a i I
    rw [eq,show M.len sym a=n from rfl,j] at H
    have W := M.unmarkedAt sym a i I0 I
    have W' : (M.dartAt sym a (i-1)).dst ∉ M.marked := by
      rwa [← M.dartAt_src_next sym,q]
    have Two := M.advance_nonbacktracking sym (M.dartAt sym a (i-1)) W'
    rw [← M.dartAt_next sym,q] at Two
    exact Two (by rw [H,Dart.rev_dst])

/-- An unmarked shared vertex can only be the same indexed interior
    point, or that same point read in the opposite orientation. -/
theorem shared_interior {a b : M.StartDart} {i j : ℕ}
    (i0 : 0 < i) (i1 : i < M.len sym a) (_j0 : 0 < j) (j1 : j < M.len sym b)
    (srcEq : (M.dartAt sym a i).src = (M.dartAt sym b j).src) :
    (a=b ∧ i=j) ∨ (M.opposite sym a=b ∧ M.len sym a-i=j) := by
  let x := M.dartAt sym a i
  let y := M.dartAt sym b j
  by_cases dstEq : x.dst=y.dst
  · exact Or.inl (M.same_dartAt sym i1 j1 (Dart.ext srcEq dstEq))
  · have h : x.src ∉ M.marked := M.unmarkedAt sym a i i0 i1
    have Turn : M.turn x = y := by
      simpa [turn,h] using M.other_unique x y h srcEq.symm (fun H => dstEq H.symm)
    have q : i-1+1=i := by omega
    have Tx : M.turn x=(M.dartAt sym a (i-1)).rev sym := by
      change M.turn (M.dartAt sym a i) = _
      rw [← q,dartAt_next,advance,turn_turn]
      simp
    have bnd : M.len sym a-i < M.len sym (M.opposite sym a) := by
      rw [M.opposite_len sym]; omega
    have same := M.at_opposite sym a (M.len sym a-i) (by omega)
    rw [show M.len sym a-1-(M.len sym a-i)=i-1 by omega,← Tx,Turn] at same
    exact Or.inr (M.same_dartAt sym bnd j1 same)

#print axioms dartEquiv
#print axioms opposite_ne
#print axioms shared_interior
end BurningVerified.DartCorridors.Marking
