import BurningSemantics
import Mathlib.Data.List.Nodup

namespace BurningVerified.HistoryEngine
universe u
variable {V : Type u} [DecidableEq V]

/-- History is newest first, like the reference relation, but ash is
    updated by a genuine adjacency wave. -/
structure Frame (V : Type u) where
  t : ℕ
  past : List (ℕ × V)
  ash : List V

def start : Frame V := ⟨0,[],[]⟩

def wave (vertices : List V) (edge : V → V → Bool) (ash : List V) (c : V) : List V :=
  vertices.filter fun v => (c == v) || ash.contains v || ash.any (fun u => edge u v)

def advance (vertices : List V) (edge : V → V → Bool) (f : Frame V) (v : V) : Frame V :=
  ⟨f.t+1,(f.t,v)::f.past,wave vertices edge f.ash v⟩

def consistent (E : V → V → Prop) (f : Frame V) : Prop :=
  Legal E f.t f.past ∧ ∀ v, v ∈ f.ash ↔ Burned E f.t f.past v

theorem consistent_start (E : V → V → Prop) : consistent E (start : Frame V) :=
  ⟨Legal.empty,by intro v; simp [start,Burned]⟩

theorem wave_exact (vertices : List V) (coverVertices : ∀ v, v∈vertices)
    (edge : V → V → Bool) {E : V → V → Prop} (Edge : ∀ a b, edge a b=true ↔ E a b)
    (ash : List V) (c v : V) :
    v ∈ wave vertices edge ash c ↔ c=v ∨ v∈ash ∨ ∃ u∈ash, E u v := by
  simp [wave,coverVertices v,Bool.or_eq_true,List.any_eq_true,Edge,or_assoc]

theorem advance_ok (vertices : List V) (coverVertices : ∀ v, v∈vertices)
    (edge : V → V → Bool) {E : V → V → Prop} (Edge : ∀ a b, edge a b=true ↔ E a b)
    (f : Frame V) (c : V) (H : consistent E f) (Fresh : c∉f.ash) :
    consistent E (advance vertices edge f c) := by
  refine ⟨Legal.add H.1 (fun B => Fresh ((H.2 c).mpr B)),?_⟩
  intro v
  change v∈wave vertices edge f.ash c ↔ Burned E (f.t+1) ((f.t,c)::f.past) v
  rw [wave_exact vertices coverVertices edge Edge,round_spreads H.1]
  simp only [H.2]

def pick (vertices : List V) (ash : List V) (p : V) : Option V :=
  if ash.contains p then vertices.find? (fun v => !(ash.contains v)) else some p

theorem pick_some {vertices : List V} {ash : List V} {p c : V}
    (H : pick vertices ash p = some c) :
    c∉ash ∧ (c=p ∨ p∈ash) := by
  by_cases P : p∈ash
  · have E : ash.contains p = true := List.contains_iff_mem.mpr P
    simp only [pick,E,if_true] at H
    have C := List.find?_some H
    simp at C
    exact ⟨C,Or.inr P⟩
  · have E : ash.contains p = false := by simp [P]
    simp only [pick,E,Bool.false_eq_true,if_false,Option.some.injEq] at H
    exact ⟨H ▸ P,Or.inl H.symm⟩

theorem pick_none {vertices : List V} {ash : List V} {p : V}
    (full : ∀ v, v∈vertices) (H : pick vertices ash p = none) : ∀ v, v∈ash := by
  unfold pick at H
  split at H
  · intro v
    have E := List.find?_eq_none.mp H v (full v)
    simpa using E
  · contradiction

/-- No full-horizon array: fuel is a decreasing natural, and execution
    stops as soon as it cannot find a fresh vertex. -/
def legalize (vertices : List V) (edge : V → V → Bool) (plan : ℕ → V) :
    ℕ → Frame V → Frame V
  | 0, f => f
  | n+1, f =>
    match pick vertices f.ash (plan f.t) with
    | none => f
    | some c => legalize vertices edge plan n (advance vertices edge f c)

def coversBudget (E : V → V → Prop) (m : ℕ) (plan : ℕ → V) : Prop :=
  ∀ v, ∃ i<m, Ball E (m-i-1) (plan i) v

def coveredPrefix (E : V → V → Prop) (m : ℕ) (plan : ℕ → V) (f : Frame V) : Prop :=
  ∀ i<f.t, ∀ v, Ball E (m-i-1) (plan i) v → Burned E m f.past v

theorem advance_prefix {E : V → V → Prop} {m : ℕ} {plan : ℕ → V}
    {f : Frame V} {c : V} (vertices : List V) (edge : V → V → Bool)
    (H : consistent E f) (I : coveredPrefix E m plan f)
    (T : f.t<m) (Choose : c=plan f.t ∨ plan f.t∈f.ash) :
    coveredPrefix E m plan (advance vertices edge f c) := by
  intro i I0 v W
  change i<f.t+1 at I0
  by_cases K : i<f.t
  · exact (I i K v W).extend
  · have Eq : i=f.t := by omega
    subst i
    rcases Choose with rfl|B
    · exact ⟨(f.t,plan f.t),by simp [advance],W⟩
    · exact (replaceAlreadyBurned T H.1 ((H.2 _).mp B) W).extend

theorem legalize_ok (vertices : List V) (full : ∀ v, v∈vertices)
    (edge : V → V → Bool) {E : V → V → Prop} (Edge : ∀ a b, edge a b=true ↔ E a b)
    (plan : ℕ → V) (m : ℕ) (C : coversBudget E m plan) (fuel : ℕ) (f : Frame V)
    (T : f.t+fuel=m) (H : consistent E f) (I : coveredPrefix E m plan f) :
    let g := legalize vertices edge plan fuel f
    g.t≤m ∧ consistent E g ∧ ∀ v, Burned E g.t g.past v := by
  induction fuel generalizing f with
  | zero =>
    simp only [legalize]
    have A : f.t=m := by omega
    refine ⟨by omega,H,fun v => ?_⟩
    obtain ⟨i,J,W⟩ := C v
    simpa only [A] using I i (by omega) v W
  | succ n ih =>
    simp only [legalize]
    cases F : pick vertices f.ash (plan f.t) with
    | none =>
      change f.t≤m ∧ consistent E f ∧ _
      exact ⟨by omega,H,fun v => (H.2 v).mp (pick_none full F v)⟩
    | some c =>
      obtain ⟨Fresh,Choice⟩ := pick_some F
      exact ih (advance vertices edge f c) (by simp only [advance]; omega)
        (advance_ok vertices full edge Edge f c H Fresh)
        (advance_prefix vertices edge H I (by omega) Choice)

def run (vertices : List V) (edge : V → V → Bool) (m : ℕ) (plan : ℕ → V) : Frame V :=
  legalize vertices edge plan m start

theorem run_ok (vertices : List V) (full : ∀ v, v∈vertices)
    (edge : V → V → Bool) {E : V → V → Prop} (Edge : ∀ a b, edge a b=true ↔ E a b)
    (m : ℕ) (plan : ℕ → V) (C : coversBudget E m plan) :
    let g := run vertices edge m plan
    g.t≤m ∧ Legal E g.t g.past ∧ ∀ v, Burned E g.t g.past v := by
  have R := legalize_ok vertices full edge Edge plan m C m start (by simp [start])
    (consistent_start E) (by simp [coveredPrefix,start])
  exact ⟨R.1,R.2.1.1,R.2.2⟩

def schedule (f : Frame V) : List V := f.past.reverse.map Prod.snd

theorem legal_length {E : V → V → Prop} {n : ℕ} {h : List (ℕ×V)} (H : Legal E n h) :
    h.length=n := by induction H <;> simp [*]

theorem legal_nodup {E : V → V → Prop} {n : ℕ} {h : List (ℕ×V)} (H : Legal E n h) :
    (h.map Prod.snd).Nodup := by
  induction H with
  | empty => simp
  | @add n h v H Fresh ih =>
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro V
    obtain ⟨a,A,B⟩ := List.mem_map.mp V
    exact Fresh ⟨a,A,B ▸ Ball.self _ _ _⟩

theorem legal_length_le {E : V → V → Prop} {n : ℕ} {h : List (ℕ×V)}
    (H : Legal E n h) (vertices : List V) (full : ∀ v,v∈vertices) : n≤vertices.length := by
  have S : h.map Prod.snd ⊆ vertices := fun {_} _ => full _
  have L := (legal_nodup H).length_le_of_subset S
  rwa [List.length_map,legal_length H] at L

#print axioms run_ok
#print axioms legal_length_le
end BurningVerified.HistoryEngine
