import ResidualMemo
import WeightedStrict

namespace BurningVerified.Volume

theorem ballSet_no_arcs {n : ℕ} (c : Fin n) (r : ℕ) :
    ballSet (fun _ _ => false) c r={c} := by
  induction r with
  | zero => rfl
  | succ r I => simp [ballSet,I,grow]

theorem emptyEdge_rowCap {n : ℕ} (r : ℕ) :
    rowCap (Finset.univ : Finset (Fin n))
      ((taggedBalls (fun _ _ => false) r).map Prod.snd)≤1 := by
  apply rowCap_le
  intro s S
  obtain ⟨c,C,rfl⟩ := List.mem_map.mp S
  have R := (taggedBall_exact (fun _ _ => false) r c).mp C
  rw [R,ballSet_no_arcs]
  simp

/-- Strict quantitative separation for an infinite family, proved
    independently of any measured CLI fixture. -/
theorem isolatedGraph_node_separation (n k : ℕ) (P : 0<k) (Q : k<n) :
    let rows : List (TaggedRow n) := descendingRows (fun _ _ => false) k
    (residualPruned cardinalCut rows Finset.univ).2=1 ∧
      (residualMeasured rows Finset.univ).2=treeBudget n k := by
  have Bound (j : ℕ) :
      ((descendingRows (fun _ _ => false : Fin n → Fin n → Bool) j).map
        (fun row => rowCap Finset.univ (row.map Prod.snd))).sum≤j := by
    induction j with
    | zero => exact le_rfl
    | succ j I =>
      change rowCap _ ((taggedBalls _ j).map Prod.snd)+_≤j+1
      exact (Nat.add_le_add (emptyEdge_rowCap (n := n) j) I).trans_eq (Nat.add_comm 1 j)
  have C : cardinalCut (descendingRows (fun _ _ => false : Fin n → Fin n → Bool) k)
      Finset.univ=true := by
    apply decide_eq_true
    have B := (Bound k).trans_lt Q
    simpa using B
  have N := cardinalCut_safe _ _ C
  refine ⟨?_,descendingRows_negative_full _ _ _ N⟩
  cases k with
  | zero => omega
  | succ k =>
    let rows : List (TaggedRow n) := taggedBalls (fun _ _ => false) k ::
      descendingRows (fun _ _ => false) k
    have Z : cardinalCut rows Finset.univ=true := C
    change (residualPruned cardinalCut rows Finset.univ).2=1
    have E : rows=taggedBalls (fun (_ : Fin n) (_ : Fin n) => false) k ::
        descendingRows (fun _ _ => false) k := rfl
    rw [E] at Z ⊢
    rw [residualPruned,if_pos Z]

namespace CacheAudit

def rows0 : List (TaggedRow 2) := [[(0,{0})]]
def rows1 : List (TaggedRow 2) := [[(0,{1})]]

/-- Same row count and same residual cardinality need not determine
    success, even if the entire current target is identical. -/
theorem same_depth_wrong_key :
    rows0.length=rows1.length ∧
    residualSearch rows0 ({0} : Finset (Fin 2))=some [0] ∧
    residualSearch rows1 ({0} : Finset (Fin 2))=none := by decide

/-- At a fixed row tail, equal cardinalities also do not suffice. -/
theorem same_size_wrong_key :
    ({0} : Finset (Fin 2)).card=({1} : Finset (Fin 2)).card ∧
    residualSearch rows0 ({0} : Finset (Fin 2))=some [0] ∧
    residualSearch rows0 ({1} : Finset (Fin 2))=none := by decide

def repeatedRows : List (TaggedRow 2) := List.replicate 2 [(0,∅),(1,∅)]

/-- Repeated failed subproblems decrease actual counted nodes. This is a
    small explicit witness; general cache correctness is not inferred from it. -/
theorem memo_strict_witness :
    (residualPruned (fun _ _ => false) repeatedRows {0}).2=7 ∧
    (residualMemo (fun _ _ => false) repeatedRows {0} []).nodes=5 := by decide

theorem equal_capacity_is_not_failure :
    cardinalCut rows0 ({0} : Finset (Fin 2))=false ∧
      residualSearch rows0 {0}=some [0] := by decide

/-- The sum ignores overlap, so passing this test does not imply
    feasibility. Compare with equal_capacity_is_not_failure. -/
theorem equal_capacity_can_still_fail :
    cardinalCut (rows0++rows0) ({0,1} : Finset (Fin 2))=false ∧
      residualSearch (rows0++rows0) {0,1}=none := by decide

#print axioms equal_capacity_can_still_fail
#print axioms equal_capacity_is_not_failure
#print axioms same_depth_wrong_key
#print axioms same_size_wrong_key
#print axioms memo_strict_witness
end CacheAudit
/- The earlier weighted obstruction is a strict root improvement for
    this dynamic pruning rule as well. Only its two local capacity values
    are evaluated here. -/
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem strict_weighted_root :
    cardinalCut (descendingRows StrictExample.edge 3) Finset.univ=false ∧
    weightedCut StrictExample.specialWeights (descendingRows StrictExample.edge 3) Finset.univ=true := by
  decide

/-- Weights may even be chosen afresh from the entire current state.
    Such a heuristic needs performance justification, not a new safety axiom. -/
theorem state_selected_weight_safe {n : ℕ}
    (choose : List (TaggedRow n) → Finset (Fin n) → Fin n → ℕ) :
    SafeCut (fun rows U => weightedCut (choose rows U) rows U) :=
  fun rows U B => weightedCut_safe (choose rows U) rows U B

#print axioms state_selected_weight_safe
#print axioms strict_weighted_root
#print axioms isolatedGraph_node_separation
end BurningVerified.Volume
