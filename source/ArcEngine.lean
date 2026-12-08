import HistoryCheck

namespace BurningVerified.HistoryEngine
universe u
variable {V : Type u} [DecidableEq V]

def arcBool (arcs : List (V×V)) (x y : V) : Bool :=
  arcs.any fun a => decide (a.1=x ∧ a.2=y ∨ a.1=y ∧ a.2=x)

def neighbors (arcs : List (V×V)) (ash : List V) : List V :=
  arcs.flatMap fun (a,b) =>
    (if a∈ash then [b] else []) ++ (if b∈ash then [a] else [])

theorem neighbors_iff (arcs : List (V×V)) (ash : List V) (v : V) :
    v∈neighbors arcs ash ↔ ∃ u∈ash, arcBool arcs u v=true := by
  have I (a b : V) : v∈(if a∈ash then [b] else []) ↔ a∈ash ∧ b=v := by
    by_cases H : a∈ash <;> simp [H,eq_comm]
  simp only [neighbors,List.mem_flatMap,arcBool,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,A,B⟩
    change v∈(if a∈ash then [b] else []) ++ (if b∈ash then [a] else []) at B
    rcases List.mem_append.mp B with B|B
    · obtain ⟨F,rfl⟩ := (I a b).mp B
      exact ⟨a,F,(a,b),A,Or.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨F,rfl⟩ := (I b a).mp B
      exact ⟨b,F,(a,b),A,Or.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨u,U,⟨a,b⟩,A,Z⟩
    refine ⟨(a,b),A,List.mem_append.mpr ?_⟩
    rcases Z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ((I a b).mpr ⟨U,rfl⟩)
    · exact Or.inr ((I b a).mpr ⟨U,rfl⟩)

def waveArcs (vertices : List V) (arcs : List (V×V)) (ash : List V) (c : V) : List V :=
  let n := neighbors arcs ash
  vertices.filter fun v => (c == v) || ash.contains v || n.contains v

theorem waveArcs_eq (vertices : List V) (arcs : List (V×V)) (ash : List V) (c : V) :
    waveArcs vertices arcs ash c = wave vertices (arcBool arcs) ash c := by
  dsimp only [waveArcs,wave]
  apply congrArg (fun p : V → Bool => vertices.filter p)
  funext v
  apply Bool.eq_iff_iff.mpr
  simp [Bool.or_eq_true,List.any_eq_true,neighbors_iff]

def advanceArcs (vertices : List V) (arcs : List (V×V)) (f : Frame V) (v : V) : Frame V :=
  ⟨f.t+1,(f.t,v)::f.past,waveArcs vertices arcs f.ash v⟩

theorem advanceArcs_eq (vertices : List V) (arcs : List (V×V)) (f : Frame V) (v : V) :
    advanceArcs vertices arcs f v = advance vertices (arcBool arcs) f v := by
  simp [advanceArcs,advance,waveArcs_eq]

def legalizeArcs (vertices : List V) (arcs : List (V×V)) (plan : ℕ → V) :
    ℕ → Frame V → Frame V
  | 0,f => f
  | n+1,f =>
    match pick vertices f.ash (plan f.t) with
    | none => f
    | some c => legalizeArcs vertices arcs plan n (advanceArcs vertices arcs f c)

theorem legalizeArcs_eq (vertices : List V) (arcs : List (V×V)) (plan : ℕ → V) (n : ℕ) (f : Frame V) :
    legalizeArcs vertices arcs plan n f = legalize vertices (arcBool arcs) plan n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [legalizeArcs,legalize]
    cases pick vertices f.ash (plan f.t) <;> simp [advanceArcs_eq,ih]

def replayArcs (vertices : List V) (arcs : List (V×V)) : Frame V → List V → Option (Frame V)
  | f,[] => some f
  | f,c::cs => if f.ash.contains c then none else replayArcs vertices arcs (advanceArcs vertices arcs f c) cs

theorem replayArcs_eq (vertices : List V) (arcs : List (V×V)) (f : Frame V) (seq : List V) :
    replayArcs vertices arcs f seq = replay vertices (arcBool arcs) f seq := by
  induction seq generalizing f with
  | nil => rfl
  | cons c cs ih =>
    simp only [replayArcs,replay,advanceArcs_eq,ih]

def checkArcs (vertices : List V) (arcs : List (V×V)) (m : ℕ) (seq : List V) : Bool :=
  if seq.length≤m then
    match replayArcs vertices arcs start seq with
    | none => false
    | some g => vertices.all g.ash.contains
  else false

theorem checkArcs_eq (vertices : List V) (arcs : List (V×V)) (m : ℕ) (seq : List V) :
    checkArcs vertices arcs m seq = check vertices (arcBool arcs) m seq := by
  simp only [checkArcs,check,replayArcs_eq]
  rfl

#print axioms legalizeArcs_eq
#print axioms checkArcs_eq
end BurningVerified.HistoryEngine
