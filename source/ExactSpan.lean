import PointDistance

namespace BurningVerified.Corridors
variable {h c : Nat} (G : Corridors (Fin h) (Fin c))

def width {m : Nat} {L : List G.Record} {e : Fin c} {side : Bool}
    (o : Option (G.Span m L e side)) : Nat :=
  match o with
  | none => 0
  | some p => p.w

def endWidth (s : G.Source) (e : Fin c) (side : Bool) : Nat :=
  match s.home.access G.solved (G.endMark e side) with
  | none => 0
  | some d => min (G.len e-1) (s.r-d.cost)

def front (e : Fin c) (side : Bool) (x : Nat) : Nat :=
  if side then G.len e-x else x

def directWidth (s : G.Source) (e : Fin c) (side : Bool) : Nat :=
  match s.home with
  | .mark _ => 0
  | .inside f x _ =>
    if f=e ∧ G.front e side x≤s.r then min (G.len e-1) (G.front e side x+s.r)
    else 0

theorem endWidth_eq {m : Nat} {L : List G.Record} (s : G.Source) (H : s.toRecord∈L)
    (R : s.r<m) (e : Fin c) (side : Bool) :
    G.width (G.viaEnd G.solved m L s H e side) = G.endWidth s e side := by
  cases E : s.home.access G.solved (G.endMark e side) with
  | none => simp [viaEnd,endWidth,width,E]
  | some a =>
    by_cases P : a.cost≤s.r
    · simp [viaEnd,endWidth,width,E,R,P]
    · simp [viaEnd,endWidth,width,E,R,P,Nat.sub_eq_zero_of_le (by omega : s.r≤a.cost)]

theorem directWidth_eq {m : Nat} {L : List G.Record} (s : G.Source) (H : s.toRecord∈L)
    (R : s.r<m) (e : Fin c) (side : Bool) :
    G.width (G.viaDirect m L s H e side) = G.directWidth s e side := by
  rcases s with ⟨r,home⟩
  cases home with
  | mark => rfl
  | inside f x X =>
    by_cases E : f=e
    · subst f
      change r<m at R
      by_cases P : (if side then G.len e-x else x)≤r
      · have Q : r<m ∧ (if side then G.len e-x else x)≤r := ⟨R,P⟩
        simp only [viaDirect,directWidth,front,dif_pos True.intro,true_and,
          dif_pos Q,if_pos P,width]
      · have Q : ¬(r<m ∧ (if side then G.len e-x else x)≤r) := fun H => P H.2
        simp only [viaDirect,directWidth,front,dif_pos True.intro,true_and,
          dif_neg Q,if_neg P,width]
    · simp [viaDirect,directWidth,width,E]

theorem maxFold {α : Type} (w : α → Nat) (xs : List α) (base : Nat) (k : Nat) :
    k≤xs.foldl (fun a x => max a (w x)) base ↔ k≤base ∨ ∃ x∈xs, k≤w x := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    have E : k≤max base (w x) ↔ k≤base ∨ k≤w x := by omega
    simp only [E,List.mem_cons,exists_eq_or_imp,or_assoc]

/-- Arithmetic unfolding of the executable span: each candidate, with either
    kind of evidence, contributes its numeric width to a maximum. -/
theorem span_fold (m : Nat) {ss : List (G.Source)} (ready : ∀ s∈ss,s.r<m)
    (blocks : List (Chunk (Fin c))) (e : Fin c) (side : Bool) :
    (G.span G.solved m ss blocks e side).w =
      ss.foldl (fun n s => max n (max (G.endWidth s e side) (G.directWidth s e side))) 0 := by
  let f := G.spanStep G.solved m ss blocks e side
  let g := fun n (s : G.Source) => max n (max (G.endWidth s e side) (G.directWidth s e side))
  have pick (a : G.Span m (G.records ss blocks) e side)
      (opt : Option (G.Span m (G.records ss blocks) e side)) :
      (G.chooseSpan a opt).w = max a.w (G.width opt) := by
    cases opt with
    | none => simp [chooseSpan,width]
    | some b => by_cases H : a.w≤b.w <;> simp [chooseSpan,width,H] <;> omega
  have stepEq (b : G.Span m (G.records ss blocks) e side) (s : {s // s∈ss}) :
      (f b s).w=g b.w s.val := by
    simp only [f,spanStep,pick,g]
    rw [G.endWidth_eq _ _ (ready s.val s.prop),G.directWidth_eq _ _ (ready s.val s.prop)]
    exact Nat.max_assoc _ _ _
  have foldEq (xs : List {s // s∈ss}) (base : G.Span m (G.records ss blocks) e side) :
      (xs.foldl f base).w=(xs.map Subtype.val).foldl g base.w := by
    induction xs generalizing base with
    | nil => rfl
    | cons s xs ih => simp only [List.foldl_cons,List.map_cons,ih,stepEq]
  change (ss.attach.foldl f ⟨0,RawSide.zero⟩).w=_
  rw [foldEq]
  change ss.attach.unattach.foldl g 0=ss.foldl g 0
  rw [List.unattach_attach]

theorem span_positive_iff (m : Nat) {ss : List (G.Source)} (ready : ∀ s∈ss,s.r<m)
    (blocks : List (Chunk (Fin c))) (e : Fin c) (side : Bool) (x : Nat) (X : 0<x) :
    x≤(G.span G.solved m ss blocks e side).w ↔
      ∃ s∈ss, x≤G.endWidth s e side ∨ x≤G.directWidth s e side := by
  rw [G.span_fold m ready blocks e side,maxFold]
  have EE (a b : Nat) : x≤max a b ↔ x≤a ∨ x≤b := by omega
  simp [show ¬x≤0 by omega, EE]

theorem endWidth_iff (s : G.Source) (e : Fin c) (side : Bool) {x : Nat}
    (pos : 0<x) (inside : x<G.len e) :
    x≤G.endWidth s e side ↔ G.EndpointReach s.home (G.endMark e side) x s.r := by
  unfold endWidth EndpointReach
  cases E : s.home.access G.solved (G.endMark e side) with
  | none => simp; omega
  | some p => simp; omega

theorem home_touch (s : G.Source) (H : ∃ v, Ball G.Edge s.r s.home.loc (.inl v))
    {e : Fin c} {y : Nat} {Y : y<G.len e} (E : s.home=Home.inside e y Y) :
    y≤s.r ∨ G.len e-y≤s.r := by
  rcases s with ⟨r,home⟩
  change home=Home.inside e y Y at E
  subst home
  change y≤r ∨ G.len e-y≤r
  obtain ⟨v,W⟩ := H
  obtain ⟨p,P,K⟩ := (G.computed_shortest (Home.inside e y Y) v r).mp W
  simp only [Home.access] at P
  rcases better_origin _ P with A|B
  · cases R : G.solved (G.left e) v with
    | none => simp [R] at A
    | some q =>
      simp [R] at A
      subst p
      change y+q.len≤r at K
      exact Or.inl (by omega)
  · cases R : G.solved (G.right e) v with
    | none => simp [R] at B
    | some q =>
      simp [R] at B
      subst p
      change G.len e-y+q.len≤r at K
      exact Or.inr (by omega)

theorem oriented_front (e : Fin c) (side : Bool) (y : Nat) (Y : y≤G.len e) :
    G.oriented e side (G.front e side y)=G.site e y := by
  cases side
  · rfl
  · change G.site e (G.len e-(G.len e-y))=G.site e y
    congr 1
    omega

theorem width_covered (s : G.Source) (e : Fin c) (side : Bool) {x : Nat}
    (pos : 0<x) (H : x<G.len e)
    (W : x≤G.endWidth s e side ∨ x≤G.directWidth s e side) :
    Ball G.Edge s.r s.home.loc (G.oriented e side x) := by
  rcases W with E|D
  · obtain ⟨p,P,Q⟩ := (G.endWidth_iff s e side pos H).mp E
    have route := G.oriented_forward e side H.le
    rw [G.orientedZero] at route
    exact ⟨p.cost+x,Q,(G.toMark_sound p.proof).join route⟩
  · rcases s with ⟨r,home⟩
    cases home with
    | mark a => simp [directWidth] at D; omega
    | inside f y Y =>
      by_cases E : f=e
      · subst f
        by_cases P : G.front e side y≤r
        · simp [directWidth,P] at D
          change Ball G.Edge r (G.site e y) (G.oriented e side x)
          rw [← G.oriented_front e side y Y.le]
          apply G.orientedBall e side
          · cases side <;> simp [front] <;> omega
          · exact H.le
          · omega
          · omega
        · simp [directWidth,P] at D; omega
      · simp [directWidth,E] at D; omega

/-- If all special balls touch a marker, their union on a corridor is
    exactly two end intervals. No convexity or no-shortcut hypothesis. -/
theorem exact_span_coverage (m : Nat) {ss : List (G.Source)} (ready : ∀ s∈ss,s.r<m)
    (touch : ∀ s∈ss, ∃ a, Ball G.Edge s.r s.home.loc (.inl a))
    (blocks : List (Chunk (Fin c))) (e : Fin c) {x : Nat} (X : x<G.len e) (P : 0<x) :
    (∃ s∈ss, Ball G.Edge s.r s.home.loc (G.site e x)) ↔
      x≤(G.span G.solved m ss blocks e false).w ∨
      G.len e-x≤(G.span G.solved m ss blocks e true).w := by
  have PE : 0<G.len e-x := by omega
  have XE : G.len e-x<G.len e := by omega
  rw [G.span_positive_iff m ready blocks e false x P,
      G.span_positive_iff m ready blocks e true (G.len e-x) PE]
  constructor
  · rintro ⟨s,H,W⟩
    rcases (G.expanded_three_cases s.home e x s.r X).mp W with A|B|D
    · exact Or.inl ⟨s,H,Or.inl ((G.endWidth_iff s e false P X).mpr A)⟩
    · exact Or.inr ⟨s,H,Or.inl ((G.endWidth_iff s e true PE XE).mpr B)⟩
    · cases E : s.home with
      | mark a => simp [SameCorridorReach,E] at D
      | inside f y Y =>
        simp only [SameCorridorReach,E] at D
        obtain ⟨rfl,D⟩ := D
        rcases G.home_touch s (touch s H) E with TY|TY
        · refine Or.inl ⟨s,H,Or.inr ?_⟩
          have TY' : G.front f false y≤s.r := TY
          rw [directWidth,E]
          simp only [true_and,if_pos TY']
          change x≤min (G.len f-1) (y+s.r)
          omega
        · refine Or.inr ⟨s,H,Or.inr ?_⟩
          have TY' : G.front f true y≤s.r := TY
          rw [directWidth,E]
          simp only [true_and,if_pos TY']
          change G.len f-x≤min (G.len f-1) (G.len f-y+s.r)
          omega
  · rintro (⟨s,H,W⟩ | ⟨s,H,W⟩)
    · exact ⟨s,H,G.width_covered s e false P X W⟩
    · refine ⟨s,H,?_⟩
      have V := G.width_covered s e true PE XE W
      have E : G.oriented e true (G.len e-x)=G.site e x := by
        change G.site e (G.len e-(G.len e-x))=G.site e x
        congr 1
        omega
      rwa [E] at V

theorem exact_gap (m : Nat) {ss : List (G.Source)} (ready : ∀ s∈ss,s.r<m)
    (touch : ∀ s∈ss, ∃ a, Ball G.Edge s.r s.home.loc (.inl a))
    (blocks : List (Chunk (Fin c))) (e : Fin c) {x : Nat} (X : x<G.len e) (P : 0<x) :
    (¬ ∃ s∈ss, Ball G.Edge s.r s.home.loc (G.site e x)) ↔
      (G.span G.solved m ss blocks e false).w < x ∧
      x < G.len e-(G.span G.solved m ss blocks e true).w := by
  rw [G.exact_span_coverage m ready touch blocks e X P]
  omega

theorem exact_gap_interval (m : Nat) {ss : List (G.Source)} (ready : ∀ s∈ss,s.r<m)
    (touch : ∀ s∈ss, ∃ a, Ball G.Edge s.r s.home.loc (.inl a))
    (blocks : List (Chunk (Fin c))) (e : Fin c) {x : Nat} (X : x<G.len e) (P : 0<x) :
    (¬ ∃ s∈ss, Ball G.Edge s.r s.home.loc (G.site e x)) ↔
      let l := (G.span G.solved m ss blocks e false).w
      let r := (G.span G.solved m ss blocks e true).w
      l+1≤x ∧ x<l+1+(G.len e-1-l-r) := by
  rw [G.exact_gap m ready touch blocks e X P]
  omega

#print axioms exact_gap_interval
#print axioms exact_gap
#print axioms span_fold
end BurningVerified.Corridors
