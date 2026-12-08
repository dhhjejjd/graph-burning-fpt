import ListCoverPlan
import RunCenters

namespace BurningVerified.Corridors
open BurningOrdinary BurningOrdinary.Batch
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c))

def boundedFin (m : ℕ) (xs : List ℕ) : List (Fin m) :=
  xs.filterMap fun q => if H : q<m then some ⟨q,H⟩ else none

theorem boundedFin_values (m : ℕ) (xs : List ℕ) (A : ∀ x∈xs,x<m) :
    (boundedFin m xs).map Fin.val=xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simpa [boundedFin,A q (by simp)] using congrArg (q::·) (ih (fun x X => A x (by simp [X])))

theorem centerList_eq (i : Fin m) (xs : List (Fin m)) (s n : ℕ) :
    centerList i.val (xs.map Fin.val) s n = packedCenter i xs s n := by
  induction xs generalizing s n with
  | nil => rfl
  | cons a as ih =>
    have X : i.val=a.val ↔ i=a := ⟨Fin.ext,fun E => congrArg Fin.val E⟩
    simp [centerList,packedCenter,odd,capacity,X,ih]

def runHas (rs : List Run) (q : ℕ) : Bool :=
  rs.any fun r => decide (hit q r)

theorem runHas_iff (rs : List Run) (q : ℕ) :
    runHas rs q=true ↔ q∈expandRuns rs := by
  simp only [runHas,List.any_eq_true,decide_eq_true_eq,expandRuns,List.mem_flatMap,expand_mem]
  rfl

theorem runHas_fin (rs : List Run) (i : Fin m) (B : ∀ q∈expandRuns rs,q<m) :
    runHas rs i.val = (boundedFin m (expandRuns rs)).contains i := by
  apply Bool.eq_iff_iff.mpr
  rw [runHas_iff,List.contains_iff_mem]
  have A := boundedFin_values m (expandRuns rs) B
  constructor
  · intro Q
    rw [← A] at Q
    obtain ⟨j,J,E⟩ := List.mem_map.mp Q
    rwa [Fin.ext E] at J
  · intro J
    rw [← A]
    exact List.mem_map_of_mem J

def runAssignedCenter (m : ℕ) (default : G.Vertex) (ss : List G.Source)
    (R : Fin c → List Run) (q : ℕ) : G.Vertex :=
  match ss.find? (fun s => s.r==q) with
  | some s => s.home.loc
  | none =>
    if q<m then
      match (List.finRange c).find? (fun e => runHas (R e) q) with
      | none => default
      | some e => (centerRuns q (R e) (G.gapStart m ss [] e) (G.gapLength m ss [] e)).elim
         default (G.site e)
    else default

theorem runAssignedCenter_exact (m : ℕ) (default : G.Vertex) (ss : List G.Source)
    (R : Fin c → List Run) (A : ∀ e q,q∈expandRuns (R e) → q<m) (q : ℕ) :
    G.runAssignedCenter m default ss R q =
      G.assignedCenter m default ss (fun e => boundedFin m (expandRuns (R e))) q := by
  unfold runAssignedCenter assignedCenter
  cases S : ss.find? (fun s => s.r==q) with
  | some source => rfl
  | none =>
    by_cases W : q<m
    · simp only [if_pos W,dif_pos W]
      let i : Fin m := ⟨q,W⟩
      have K : (fun e => runHas (R e) q) =
          (fun e => (boundedFin m (expandRuns (R e))).contains i) := by
        funext e
        exact runHas_fin (R e) i (A e)
      rw [K]
      cases F : (List.finRange c).find? (fun e => (boundedFin m (expandRuns (R e))).contains i) with
      | none => rfl
      | some e =>
        have C := centerList_eq i (boundedFin m (expandRuns (R e)))
          (G.gapStart m ss [] e) (G.gapLength m ss [] e)
        rw [boundedFin_values _ _ (A e)] at C
        change (centerRuns q (R e) (G.gapStart m ss [] e) (G.gapLength m ss [] e)).elim default (G.site e) =
          (match packedCenter i (boundedFin m (expandRuns (R e))) (G.gapStart m ss [] e) (G.gapLength m ss [] e) with
           | none => default
           | some y => G.site e y)
        rw [centerRuns_exact,C]
        cases packedCenter i (boundedFin m (expandRuns (R e)))
          (G.gapStart m ss [] e) (G.gapLength m ss [] e) <;> rfl
    · simp [W]

def runAssignedPlan (m : ℕ) (default : G.Vertex) (ss : List G.Source)
    (R : Fin c → List Run) : ℕ → G.Vertex :=
  fun i => G.runAssignedCenter m default ss R (m-i-1)

theorem runAssignedPlan_exact (m : ℕ) (default : G.Vertex) (ss : List G.Source)
    (R : Fin c → List Run) (A : ∀ e q,q∈expandRuns (R e) → q<m) :
    G.runAssignedPlan m default ss R =
      G.assignedPlan m default ss (fun e => boundedFin m (expandRuns (R e))) := by
  funext i
  exact G.runAssignedCenter_exact m default ss R A (m-i-1)

theorem runAssignedPlan_cover (default : G.Vertex) {ss : List G.Source}
    {R : Fin c → List Run} (A : ∀ e q,q∈expandRuns (R e) → q<m)
    (H : G.ListAssignment ss (fun e => boundedFin m (expandRuns (R e)))) :
    HistoryEngine.coversBudget G.Edge m (G.runAssignedPlan m default ss R) := by
  rw [G.runAssignedPlan_exact m default ss R A]
  exact G.assignedPlan_cover default H

theorem runAssignedPlan_fires (default : G.Vertex) {ss : List G.Source}
    {R : Fin c → List Run} (A : ∀ e q,q∈expandRuns (R e) → q<m)
    (H : G.ListAssignment ss (fun e => boundedFin m (expandRuns (R e)))) :
    let seq := G.generateFrom m (G.runAssignedPlan m default ss R)
    seq.length≤m ∧ Legal G.Edge seq.length (HistoryEngine.stamp 0 [] seq) ∧
      ∀ v, Burned G.Edge seq.length (HistoryEngine.stamp 0 [] seq) v :=
  (G.checkHistory_iff _ _).mp
    (G.generateFrom_ok _ _ (G.runAssignedPlan_cover default A H))

#print axioms runAssignedPlan_exact
#print axioms runAssignedPlan_fires
end BurningVerified.Corridors
