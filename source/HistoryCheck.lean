import HistoryEngine

namespace BurningVerified.HistoryEngine
universe u
variable {V : Type u} [DecidableEq V]

def stamp (t : ℕ) (old : List (ℕ × V)) : List V → List (ℕ × V)
  | [] => old
  | v::vs => stamp (t+1) ((t,v)::old) vs

theorem stamp_append (t : ℕ) (old : List (ℕ×V)) (xs ys : List V) :
    stamp t old (xs++ys) = stamp (t+xs.length) (stamp t old xs) ys := by
  induction xs generalizing t old with
  | nil => simp [stamp]
  | cons a xs ih =>
    simp only [List.cons_append,stamp,List.length_cons]
    rw [ih,show t+1+xs.length=t+(xs.length+1) by omega]

theorem schedule_stamp {E : V → V → Prop} {t : ℕ} {h : List (ℕ×V)} (H : Legal E t h) :
    stamp 0 [] (h.reverse.map Prod.snd) = h := by
  induction H with
  | empty => rfl
  | @add t h v H Fresh ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,Prod.snd]
    rw [stamp_append,ih]
    simp [List.length_map,legal_length H,stamp]

theorem stamp_prefix {E : V → V → Prop} (seq : List V) (t : ℕ) (h : List (ℕ×V))
    (H : Legal E (t+seq.length) (stamp t h seq)) : Legal E t h := by
  induction seq generalizing t h with
  | nil => exact H
  | cons v vs ih =>
    have L : Legal E (t+1) ((t,v)::h) := ih (t+1) ((t,v)::h) (by
      simpa only [stamp,List.length_cons,show t+1+vs.length=t+(vs.length+1) by omega] using H)
    cases L
    assumption

def replay (vertices : List V) (edge : V → V → Bool) : Frame V → List V → Option (Frame V)
  | f, [] => some f
  | f, c::cs =>
    if f.ash.contains c then none else replay vertices edge (advance vertices edge f c) cs

theorem replay_sound (vertices : List V) (full : ∀ v, v∈vertices)
    (edge : V → V → Bool) {E : V → V → Prop} (Edge : ∀ a b, edge a b=true ↔ E a b)
    (f : Frame V) (seq : List V) (g : Frame V) (H : consistent E f)
    (R : replay vertices edge f seq=some g) :
    consistent E g ∧ g.t=f.t+seq.length ∧ g.past=stamp f.t f.past seq := by
  induction seq generalizing f with
  | nil =>
    change some f=some g at R
    cases R
    exact ⟨H,by simp,rfl⟩
  | cons c cs ih =>
    by_cases C : c∈f.ash
    · rw [replay,if_pos (List.contains_iff_mem.mpr C)] at R
      contradiction
    · have F := advance_ok vertices full edge Edge f c H C
      have R' : replay vertices edge (advance vertices edge f c) cs=some g := by
        simpa [replay,List.contains_eq_mem,C] using R
      obtain ⟨I,T,P⟩ := ih (advance vertices edge f c) F R'
      exact ⟨I,by simp [advance] at T ⊢; omega,P⟩

theorem replay_complete (vertices : List V) (full : ∀ v, v∈vertices)
    (edge : V → V → Bool) {E : V → V → Prop} (Edge : ∀ a b, edge a b=true ↔ E a b)
    (f : Frame V) (seq : List V) (H : consistent E f)
    (L : Legal E (f.t+seq.length) (stamp f.t f.past seq)) :
    ∃ g, replay vertices edge f seq=some g := by
  induction seq generalizing f with
  | nil => exact ⟨f,rfl⟩
  | cons c cs ih =>
    have L' : Legal E ((f.t+1)+cs.length) (stamp (f.t+1) ((f.t,c)::f.past) cs) := by
      simpa only [stamp,List.length_cons,show f.t+1+cs.length=f.t+(cs.length+1) by omega] using L
    have Step := stamp_prefix cs (f.t+1) ((f.t,c)::f.past) L'
    have Fresh : ¬Burned E f.t f.past c := by cases Step; assumption
    have N : c∉f.ash := fun B => Fresh ((H.2 _).mp B)
    have F := advance_ok vertices full edge Edge f c H N
    obtain ⟨g,G⟩ := ih (advance vertices edge f c) F L'
    exact ⟨g,by simpa [replay,List.contains_eq_mem,N] using G⟩

def check (vertices : List V) (edge : V → V → Bool) (m : ℕ) (seq : List V) : Bool :=
  if seq.length≤m then
    match replay vertices edge start seq with
    | none => false
    | some g => vertices.all g.ash.contains
  else false

theorem check_iff (vertices : List V) (full : ∀ v, v∈vertices)
    (edge : V → V → Bool) {E : V → V → Prop} (Edge : ∀ a b, edge a b=true ↔ E a b)
    (m : ℕ) (seq : List V) :
    check vertices edge m seq=true ↔
      seq.length≤m ∧ Legal E seq.length (stamp 0 [] seq) ∧
        ∀ v, Burned E seq.length (stamp 0 [] seq) v := by
  constructor
  · intro H
    unfold check at H
    split at H
    · rename_i M
      split at H
      · contradiction
      · rename_i g R
        obtain ⟨G,T,P⟩ := replay_sound vertices full edge Edge start seq g (consistent_start E) R
        simp only [start,Nat.zero_add] at T P
        refine ⟨M,by rw [← T,← P]; exact G.1,fun v => ?_⟩
        rw [← T,← P,← G.2]
        exact List.contains_iff_mem.mp ((List.all_eq_true.mp H) v (full v))
    · contradiction
  · rintro ⟨M,L,C⟩
    have L' : Legal E ((start : Frame V).t+seq.length) (stamp (start : Frame V).t (start : Frame V).past seq) := by
      simpa [start] using L
    obtain ⟨g,R⟩ := replay_complete vertices full edge Edge start seq (consistent_start E) L'
    obtain ⟨G,T,P⟩ := replay_sound vertices full edge Edge start seq g (consistent_start E) R
    simp only [check,if_pos M,R]
    apply List.all_eq_true.mpr
    intro v _
    apply List.contains_iff_mem.mpr
    apply (G.2 v).mpr
    simpa only [T,P,start,Nat.zero_add] using C v

theorem run_schedule_checks (vertices : List V) (full : ∀ v, v∈vertices)
    (edge : V → V → Bool) {E : V → V → Prop} (Edge : ∀ a b, edge a b=true ↔ E a b)
    (m : ℕ) (plan : ℕ → V) (C : coversBudget E m plan) :
    check vertices edge m (schedule (run vertices edge m plan))=true := by
  obtain ⟨M,L,A⟩ := run_ok vertices full edge Edge m plan C
  have B : (schedule (run vertices edge m plan)).length=(run vertices edge m plan).t := by
    simpa [schedule] using legal_length L
  apply (check_iff vertices full edge Edge _ _).mpr
  rw [B]
  have E := schedule_stamp L
  change stamp 0 [] (schedule (run vertices edge m plan)) = _ at E
  rw [E]
  exact ⟨M,L,A⟩

#print axioms check_iff
#print axioms run_schedule_checks
end BurningVerified.HistoryEngine
