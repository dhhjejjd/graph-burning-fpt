import ExactSpan

namespace BurningVerified.Corridors
variable {h c : Nat} (G : Corridors (Fin h) (Fin c))

def touchesByPosition (s : G.Source) : Prop :=
  match s.home with
  | .mark _ => True
  | .inside e x _ => x≤s.r ∨ G.len e-x≤s.r

theorem touches_iff (s : G.Source) :
    (∃ a, Ball G.Edge s.r s.home.loc (.inl a)) ↔ G.touchesByPosition s := by
  rcases s with ⟨r,home⟩
  cases home with
  | mark a =>
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨a,Ball.self _ _ _⟩
  | inside e x X =>
    constructor
    · intro H
      exact G.home_touch ⟨r,Home.inside e x X⟩ H rfl
    · change (x≤r ∨ G.len e-x≤r) → _
      rintro (L|R)
      · refine ⟨G.left e,x,L,?_⟩
        simpa [Home.loc] using (G.along e 0 x (by simpa using X.le)).reverse G.edgeSymm
      · refine ⟨G.right e,G.len e-x,R,?_⟩
        have E : x+(G.len e-x)=G.len e := by omega
        simpa [E,Home.loc] using G.along e x (G.len e-x) (by omega)

#print axioms touches_iff

namespace Example

def cycle : Corridors (Fin 1) (Fin 1) :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 8,fun _ => by decide⟩

def floating : cycle.Source := ⟨1,Home.inside 0 4 (by decide)⟩

theorem floating_no_touch :
    ¬∃ a, Ball cycle.Edge floating.r floating.home.loc (.inl a) := by
  intro H
  have F := (cycle.touches_iff floating).mp H
  change (4:Nat)≤1 ∨ (8:Nat)-4≤1 at F
  omega

theorem floating_width_zero (side : Bool) :
    (cycle.span cycle.solved 2 [floating] [] 0 side).w=0 := by
  by_contra! D
  have R : ∀ s∈[floating], s.r<2 := by
    intro s S
    simp only [List.mem_singleton] at S
    subst s
    decide
  have Q := (cycle.span_positive_iff 2 R [] 0 side 1 (by decide)).mp (by omega : 1≤_)
  obtain ⟨s,S,H⟩ := Q
  simp only [List.mem_singleton] at S
  subst s
  rcases H with E|B
  · have K := cycle.endWidth_iff floating 0 side (x:=1) (by decide) (by decide)
    obtain ⟨p,P,U⟩ := K.mp E
    exact floating_no_touch ⟨cycle.endMark 0 side,p.cost,by omega,cycle.toMark_sound p.proof⟩
  · have E : ¬(True ∧ (4:Nat)≤1) := by decide
    cases side <;> change 1≤(if True ∧ 4≤1 then min 7 (4+1) else 0) at B
    all_goals rw [if_neg E] at B; omega

theorem floating_interior_is_covered :
    ∃ s∈[floating], Ball cycle.Edge s.r s.home.loc (cycle.site 0 4) :=
  ⟨floating,by simp,Ball.self _ _ _⟩

#print axioms floating_no_touch
#print axioms floating_width_zero

end Example
end BurningVerified.Corridors
