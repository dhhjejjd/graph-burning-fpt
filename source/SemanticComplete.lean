import ReplayComplete

namespace BurningVerified.Corridors
variable {h c : Nat} (G : Corridors (Fin h) (Fin c))

def uncovered (ss : List (G.Source)) (e : Fin c) (x : Nat) : Prop :=
  0<x ∧ x<G.len e ∧ ¬ ∃ s∈ss, Ball G.Edge s.r s.home.loc (G.site e x)

def gapStart (m : Nat) (ss : List G.Source) (blocks : List (Chunk (Fin c))) (e : Fin c) : Nat :=
  (G.span G.solved m ss blocks e false).w+1

def gapLength (m : Nat) (ss : List G.Source) (blocks : List (Chunk (Fin c))) (e : Fin c) : Nat :=
  G.len e-1-(G.span G.solved m ss blocks e false).w-(G.span G.solved m ss blocks e true).w

theorem uncovered_exact (m : Nat) {ss : List G.Source} (ready : ∀ s∈ss,s.r<m)
    (touch : ∀ s∈ss, ∃ a, Ball G.Edge s.r s.home.loc (.inl a))
    (blocks : List (Chunk (Fin c))) (e : Fin c) (x : Nat) :
    G.uncovered ss e x ↔
      G.gapStart m ss blocks e≤x ∧
      x<G.gapStart m ss blocks e+G.gapLength m ss blocks e := by
  constructor
  · rintro ⟨P,X,N⟩
    exact (G.exact_gap_interval m ready touch blocks e X P).mp N
  · intro W
    unfold gapStart gapLength at W
    have P : 0<x := by omega
    have X : x<G.len e := by omega
    exact ⟨P,X,(G.exact_gap_interval m ready touch blocks e X P).mpr W⟩

theorem intervals_same {a n b k : Nat}
    (same : ∀ x, (a≤x ∧ x<a+n) ↔ (b≤x ∧ x<b+k)) :
    (n=0 ∧ k=0) ∨ (a=b ∧ n=k) := by
  by_cases N : n=0
  · have K : k=0 := by
      by_contra! K
      have H := (same b).mpr ⟨le_rfl,by omega⟩
      omega
    exact Or.inl ⟨N,K⟩
  · have L := (same a).mp ⟨le_rfl,by omega⟩
    have R := (same b).mpr ⟨le_rfl,by omega⟩
    have E := (same (a+n-1)).mp (by omega)
    have F := (same (b+k-1)).mpr (by omega)
    exact Or.inr ⟨by omega,by omega⟩

theorem zero_format_nil {m : Nat} {e : Fin c} {rows : List (Chunk (Fin c))} {s : Nat}
    (H : G.tileFormat m e rows s 0) : rows=[] := by
  cases rows with
  | nil => rfl
  | cons row tail =>
    rcases row with ⟨f,a,b,v,form⟩
    simp only [tileFormat] at H
    obtain ⟨_,_,A,_,B⟩ := H
    cases form with
    | none =>
      obtain ⟨_,C,_⟩ := B
      have E : b+1-a=(b-a)+1 := by omega
      rw [E,runWidth_add] at C
      omega
    | some d =>
      obtain ⟨_,C,_,_,D,_⟩ := B
      omega

/-- Semantic completeness for this certificate format. The external tiling
    may describe the real uncovered interval with its own start/count; if
    the interval is empty even its nominal start may differ. -/
theorem verify_from_real_gap (m : Nat) (ss : List G.Source) (blocks : List (Chunk (Fin c)))
    (ready : ∀ s∈ss,s.r<m) (order : G.ByRadius (G.records ss blocks))
    (touch : ∀ s∈ss, ∃ v, Ball G.Edge s.r s.home.loc (.inl v))
    (marks : ∀ v, ∃ s∈ss, Ball G.Edge s.r s.home.loc (.inl v))
    (layout : ∀ e, ∃ start n,
      G.tileFormat m e ((blocks.attach.filter (fun q => q.val.e==e)).map Subtype.val) start n ∧
      ∀ x, (start≤x ∧ x<start+n) ↔ G.uncovered ss e x) :
    (ReplayInput.verify G m ss blocks).isSome=true := by
  apply G.verify_complete m ss blocks ready order marks
  intro e
  obtain ⟨start,n,T,H⟩ := layout e
  have Same (x : Nat) : (start≤x ∧ x<start+n) ↔
      G.gapStart m ss blocks e≤x ∧
      x<G.gapStart m ss blocks e+G.gapLength m ss blocks e :=
    (H x).trans (G.uncovered_exact m ready touch blocks e x)
  change G.tileFormat m e ((blocks.attach.filter (fun q => q.val.e==e)).map Subtype.val)
    (G.gapStart m ss blocks e) (G.gapLength m ss blocks e)
  rcases intervals_same Same with ⟨N,K⟩ | ⟨S,N⟩
  · rw [N] at T
    rw [G.zero_format_nil T,K]
    rfl
  · rwa [← S,← N]

#print axioms verify_from_real_gap
end BurningVerified.Corridors
