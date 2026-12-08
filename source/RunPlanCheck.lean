import RunGraphPlan
import MarkerContact
import CompactOdd

namespace BurningVerified.Corridors
open BurningOrdinary BurningOrdinary.Batch
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c))

def splitRun (r s : Run) : Prop := r.hi≤s.lo ∨ s.hi≤r.lo
instance (r s : Run) : Decidable (splitRun r s) :=
  inferInstanceAs (Decidable (r.hi≤s.lo ∨ s.hi≤r.lo))

theorem run_nodup (r : Run) : r.expand.Nodup := by
  have N (a k : ℕ) : (descending a k).Nodup := by
    induction k with
    | zero => simp [descending]
    | succ k ih => simp [descending,List.nodup_cons,descending_mem,ih]
  exact N _ _

theorem run_split_disjoint (r s : Run) (P : splitRun r s) : List.Disjoint r.expand s.expand := by
  intro x R S
  have A := (expand_mem ..).mp R
  have B := (expand_mem ..).mp S
  unfold splitRun at P
  omega

theorem expand_disjoint (rs : List Run) (P : rs.Pairwise splitRun) :
    (expandRuns rs).Nodup := by
  induction rs with
  | nil => simp [expandRuns]
  | cons r rs ih =>
    have ⟨A,B⟩ := List.pairwise_cons.mp P
    change (r.expand++expandRuns rs).Nodup
    rw [List.nodup_append]
    refine ⟨run_nodup r,ih B,?_⟩
    intro i I j J E
    subst j
    obtain ⟨s,S,K⟩ := List.mem_flatMap.mp J
    exact run_split_disjoint r s (A _ S) I K

theorem expand_flatten (rows : List (List Run)) :
    expandRuns rows.flatten=(rows.map expandRuns).flatten := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp only [List.flatten_cons,expandRuns_append,List.map_cons,ih]

def allPlanRuns (ss : List G.Source) (R : Fin c → List Run) : List Run :=
  singletons (ss.map Source.r) ++ (List.ofFn R).flatten

theorem expand_allPlanRuns (ss : List G.Source) (R : Fin c → List Run) :
    expandRuns (G.allPlanRuns ss R) =
      ss.map Source.r ++ (List.ofFn (fun e => expandRuns (R e))).flatten := by
  simp only [allPlanRuns,expandRuns_append,expand_singletons,expand_flatten,List.map_ofFn]
  rfl

def contactCheck (s : G.Source) : Bool :=
  match s.home with
  | .mark _ => true
  | .inside e x _ => decide (x≤s.r ∨ G.len e-x≤s.r)

theorem contactCheck_exact (s : G.Source) :
    G.contactCheck s=true ↔ ∃ a, Ball G.Edge s.r s.home.loc (.inl a) := by
  rw [G.touches_iff]
  cases s with
  | mk q home => cases home <;> simp [contactCheck,touchesByPosition]

def markCheck (s : G.Source) (a : Fin h) : Bool :=
  match s.home.access G.solved a with
  | none => false
  | some p => decide (p.cost≤s.r)

theorem markCheck_exact (s : G.Source) (a : Fin h) :
    G.markCheck s a=true ↔ Ball G.Edge s.r s.home.loc (.inl a) := by
  unfold markCheck
  have E := G.computed_shortest s.home a s.r
  change Ball G.Edge s.r s.home.loc (.inl a) ↔ AtMost Access.cost (s.home.access G.solved a) s.r at E
  rw [E]
  cases s.home.access G.solved a <;> simp [AtMost]

/-- The verifier is entirely on typed corridor records. Only marker and
    corridor indices, supplied special sources and interval endpoints are visited. -/
def checkRunPlan (m : ℕ) (ss : List G.Source) (R : Fin c → List Run) : Bool :=
  let P := G.allPlanRuns ss R
  P.all (fun r => decide (r.lo<r.hi ∧ r.hi≤m)) &&
  decide (P.Pairwise splitRun) &&
  ss.all (G.contactCheck) &&
  (List.finRange h).all (fun a => ss.any (fun s => G.markCheck s a)) &&
  (List.finRange c).all (fun e => decide (G.gapLength m ss [] e≤runMass (R e)))

theorem checkRunPlan_sound (ss : List G.Source) (R : Fin c → List Run)
    (A : G.checkRunPlan m ss R=true) :
    (∀ e q,q∈expandRuns (R e) → q<m) ∧
      G.ListAssignment ss (fun e => boundedFin m (expandRuns (R e))) := by
  simp only [checkRunPlan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,contactCheck_exact,markCheck_exact,List.mem_finRange,true_implies] at A
  obtain ⟨⟨⟨⟨Bounds,Sep⟩,Touch⟩,Marks⟩,Mass⟩ := A
  have D := expand_disjoint _ Sep
  rw [G.expand_allPlanRuns] at D
  obtain ⟨DN,Ord,Free⟩ := List.nodup_append.mp D
  have Pair := (List.nodup_flatten.mp Ord).2
  have Range (q : ℕ) (Q : q∈expandRuns (G.allPlanRuns ss R)) : q<m := by
    obtain ⟨r,J,K⟩ := List.mem_flatMap.mp Q
    exact ((expand_mem ..).mp K).2.trans_le (Bounds r J).2
  have Ready (s : G.Source) (S : s∈ss) : s.r<m := by
    apply Range
    rw [G.expand_allPlanRuns]
    exact List.mem_append_left _ (List.mem_map_of_mem S)
  have B (e : Fin c) (q : ℕ) (Q : q∈expandRuns (R e)) : q<m := by
    apply Range
    rw [G.expand_allPlanRuns]
    exact List.mem_append_right _ (List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨e,rfl⟩) Q)
  have V (e : Fin c) : (boundedFin m (expandRuns (R e))).map Fin.val=expandRuns (R e) :=
    boundedFin_values m _ (B e)
  have Mem (e : Fin c) {i : Fin m} (I : i∈boundedFin m (expandRuns (R e))) :
      i.val∈expandRuns (R e) := V e ▸ List.mem_map_of_mem I
  refine ⟨B,Ready,Marks,Touch,?_,?_,?_,?_,?_⟩
  · exact List.inj_on_of_nodup_map DN
  · intro e i I s S Eq
    exact Free _ (List.mem_map_of_mem S) _ (List.mem_flatten_of_mem
      (List.mem_ofFn.mpr ⟨e,rfl⟩) (Mem e I)) Eq
  · intro e f i I J
    have KI := Mem e I
    have KJ := Mem f J
    have Eq : e.val=f.val := by
      rcases lt_trichotomy e.val f.val with L|L|L
      · have H := List.pairwise_iff_getElem.mp Pair e.val f.val
          (by simpa using e.isLt) (by simpa using f.isLt) L
        simp only [List.getElem_ofFn] at H
        exact False.elim (H KI KJ)
      · exact L
      · have H := List.pairwise_iff_getElem.mp Pair f.val e.val
          (by simpa using f.isLt) (by simpa using e.isLt) L
        simp only [List.getElem_ofFn] at H
        exact False.elim (H KJ KI)
    exact Fin.ext Eq
  · intro e
    have W := Mass e
    rw [← runMass_expand,← V] at W
    change _ ≤ ((boundedFin m (expandRuns (R e))).map (fun i : Fin m => 2*i.val+1)).sum
    simpa only [mass,List.map_map,Function.comp_def,odd] using W
  · intro e
    apply List.Nodup.of_map Fin.val
    rw [V]
    exact (List.nodup_flatten.mp Ord).1 _ (List.mem_ofFn.mpr ⟨e,rfl⟩)

theorem checkRunPlan_covers (ss : List G.Source) (R : Fin c → List Run)
    (A : G.checkRunPlan m ss R=true) (default : G.Vertex) :
    HistoryEngine.coversBudget G.Edge m (G.runAssignedPlan m default ss R) := by
  have ⟨B,H⟩ := G.checkRunPlan_sound ss R A
  exact G.runAssignedPlan_cover default B H

#print axioms checkRunPlan_covers

theorem splitRun_of_nonempty_disjoint (r s : Run) (R : r.lo<r.hi) (S : s.lo<s.hi)
    (D : List.Disjoint r.expand s.expand) : splitRun r s := by
  by_contra! K
  unfold splitRun at K
  push Not at K
  let q := max r.lo s.lo
  have A : q∈r.expand := (expand_mem ..).mpr ⟨Nat.le_max_left ..,max_lt_iff.mpr ⟨R,K.1⟩⟩
  have B : q∈s.expand := (expand_mem ..).mpr ⟨Nat.le_max_right ..,max_lt_iff.mpr ⟨K.2,S⟩⟩
  exact D A B

theorem expand_split_of_nodup (rs : List Run) (Pos : ∀ r∈rs,r.lo<r.hi)
    (N : (expandRuns rs).Nodup) : rs.Pairwise splitRun := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    change (r.expand++expandRuns rs).Nodup at N
    obtain ⟨_,Ns,D⟩ := List.nodup_append.mp N
    refine List.pairwise_cons.mpr ⟨?_,ih (fun r R => Pos r (by simp [R])) Ns⟩
    intro s S
    apply splitRun_of_nonempty_disjoint r s (Pos r (by simp)) (Pos s (by simp [S]))
    intro q A B
    exact D q A q (List.mem_flatMap.mpr ⟨s,S,B⟩) rfl

/-- Completeness on the canonical representation with nonempty intervals
    and no duplicate source records. Unused radii are allowed. -/
theorem checkRunPlan_complete (ss : List G.Source) (R : Fin c → List Run)
    (A : ∀ e q,q∈expandRuns (R e) → q<m)
    (H : G.ListAssignment ss (fun e => boundedFin m (expandRuns (R e))))
    (Pos : ∀ e r,r∈R e → r.lo<r.hi) (Unique : (ss.map Source.r).Nodup) :
    G.checkRunPlan m ss R=true := by
  have V (e : Fin c) := boundedFin_values m (expandRuns (R e)) (A e)
  have Mem (e : Fin c) (q : ℕ) (Q : q∈expandRuns (R e)) :
      ∃ i∈boundedFin m (expandRuns (R e)), (i:ℕ)=q := by
    rw [← V e] at Q
    exact List.mem_map.mp Q
  have N : (List.ofFn (fun e => expandRuns (R e))).flatten.Nodup := by
    apply List.nodup_flatten.mpr
    constructor
    · intro row M
      obtain ⟨e,rfl⟩ := List.mem_ofFn.mp M
      rw [← V e]
      exact (H.distinct e).map Fin.val_injective
    · apply List.pairwise_iff_getElem.mpr
      intro i j I J L
      rw [List.length_ofFn] at I J
      let e : Fin c := ⟨i,I⟩
      let f : Fin c := ⟨j,J⟩
      simp only [List.getElem_ofFn]
      change List.Disjoint (expandRuns (R e)) (expandRuns (R f))
      intro q E F
      obtain ⟨a,Aa,Aq⟩ := Mem e q E
      obtain ⟨b,Bb,Bq⟩ := Mem f q F
      have Eq : a=b := Fin.ext (Aq.trans Bq.symm)
      have T := H.separate e f a Aa (Eq.symm ▸ Bb)
      have TT := congrArg Fin.val T
      change i=j at TT
      omega
  have P : ∀ r∈G.allPlanRuns ss R,r.lo<r.hi ∧ r.hi≤m := by
    intro r Mor
    rcases List.mem_append.mp Mor with A1|A2
    · obtain ⟨q,M,rfl⟩ := List.mem_map.mp A1
      obtain ⟨s,S,rfl⟩ := List.mem_map.mp M
      exact ⟨Nat.lt_succ_self _,H.ready s S⟩
    · obtain ⟨row,J,K⟩ := List.mem_flatten.mp A2
      obtain ⟨e,rfl⟩ := List.mem_ofFn.mp J
      have T := Pos e r K
      have T' : r.hi-1∈expandRuns (R e) := List.mem_flatMap.mpr
        ⟨r,K,(expand_mem ..).mpr ⟨by omega,by omega⟩⟩
      have U := A e _ T'
      exact ⟨T,by omega⟩
  have All : (expandRuns (G.allPlanRuns ss R)).Nodup := by
    rw [G.expand_allPlanRuns,List.nodup_append]
    refine ⟨Unique,N,?_⟩
    intro x X y Y E
    obtain ⟨s,S,rfl⟩ := List.mem_map.mp X
    obtain ⟨row,T,J⟩ := List.mem_flatten.mp Y
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp T
    obtain ⟨i,I,Q⟩ := Mem e y J
    exact H.avoids e i I s S (E.trans Q.symm)
  have Sep := expand_split_of_nodup _ (fun r R => (P r R).1) All
  have M (e : Fin c) : G.gapLength m ss [] e≤runMass (R e) := by
    rw [← runMass_expand,← V e]
    change _ ≤ (((boundedFin m (expandRuns (R e))).map Fin.val).map odd).sum
    rw [List.map_map]
    exact H.enough e
  simp only [checkRunPlan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,contactCheck_exact,markCheck_exact,List.mem_finRange,true_implies]
  exact ⟨⟨⟨⟨P,Sep⟩,H.contact⟩,H.markers⟩,M⟩

#print axioms checkRunPlan_complete
end BurningVerified.Corridors
