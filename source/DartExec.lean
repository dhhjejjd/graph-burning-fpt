import OrientedCorridors

namespace BurningVerified.DartCorridors.Marking
open Function
open scoped Function
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : V → V → Prop} [DecidableRel E]
variable (M : Marking E) (sym : Std.Symm E)

def otherPred (a : Dart E) (v : V) : Bool := decide (E a.src v ∧ v≠a.dst)

def execTurn (vertices : List V) (a : Dart E) : Dart E :=
  if a.src ∈ M.marked then a else
    match H : vertices.find? (otherPred a) with
    | some v => Dart.mk a.src v
      (of_decide_eq_true (List.find?_some (p := otherPred a) H)).1
    | none => a

theorem execTurn_eq (vertices : List V) (full : ∀ v, v∈vertices) (a : Dart E) :
    M.execTurn vertices a = M.turn a := by
  by_cases B : a.src ∈ M.marked
  · simp [execTurn,turn,B]
  · obtain ⟨v,P,_⟩ := other_exists E a.adjacent (M.outside_degree a.src B)
    have A : (vertices.find? (otherPred a)).isSome :=
      List.find?_isSome.mpr ⟨v,full v,decide_eq_true P⟩
    unfold execTurn turn
    rw [if_neg B,dif_neg B]
    split
    · rename_i u U
      have H : E a.src u ∧ u ≠ a.dst :=
        of_decide_eq_true (List.find?_some (p := otherPred a) U)
      exact (M.other_unique a (Dart.mk a.src u H.1) B rfl H.2).symm
    · rename_i U
      simp [U] at A

def execAdvance (vertices : List V) (a : Dart E) : Dart E :=
  M.execTurn vertices (a.rev sym)

theorem execAdvance_eq (vertices : List V) (full : ∀ v, v∈vertices) :
    M.execAdvance sym vertices = M.advance sym := by
  funext a
  exact M.execTurn_eq vertices full _

def untilMark {α : Type*} (step : α → α) (hit : α → Bool) :
    ℕ → α → Option ℕ
  | 0,x => if hit x then some 0 else none
  | i+1,x => if hit x then some 0 else (untilMark step hit i (step x)).map (·+1)

theorem untilMark_eq {α : Type*} (step : α → α) (hit : α → Bool)
    (t fuel : ℕ) (x : α) (F : t≤fuel) (H : hit (step^[t] x)=true)
    (N : ∀ s<t, hit (step^[s] x)=false) : untilMark step hit fuel x = some t := by
  induction t generalizing fuel x with
  | zero => cases fuel <;> simpa [untilMark,H]
  | succ t ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Function.iterate_succ_apply] at H
      have I : ∀ s<t, hit (step^[s] (step x))=false := by
        intro s S
        rw [← Function.iterate_succ_apply]
        exact N _ (by omega)
      have Z : hit x=false := N 0 (by omega)
      simp [untilMark,Z,ih fuel (step x) (by omega) H I]

/-- Positive first return. The scan executes one successor per step, with
    a fuel bound independent of the proof-defined return time. -/
def execSpan (vertices : List V) (a : M.StartDart) : Option ℕ :=
  (untilMark (M.execAdvance sym vertices) (fun t => decide (t.src ∈ M.marked))
    (Fintype.card (Dart E)-1) (M.execAdvance sym vertices a.val)).map (·+1)

theorem execSpan_eq (vertices : List V) (full : ∀ v, v∈vertices) (a : M.StartDart) :
    M.execSpan sym vertices a = some (M.len sym a) := by
  unfold execSpan
  rw [M.execAdvance_eq sym vertices full]
  have P : 0<M.len sym a := M.len_pos sym a
  have B : M.len sym a ≤ Fintype.card (Dart E) :=
    DartCycle.span_bounded _ (M.advance_injective sym) _ a
  have E : M.len sym a-1+1=M.len sym a := by omega
  have H : decide (((M.advance sym)^[M.len sym a-1] (M.advance sym a.val)).src ∈ M.marked) = true := by
    rw [← Function.iterate_succ_apply,show (M.len sym a-1).succ=M.len sym a from E]
    exact decide_eq_true (M.hitAt_end sym a)
  have N (s : ℕ) (S : s < M.len sym a-1) :
      decide (((M.advance sym)^[s] (M.advance sym a.val)).src ∈ M.marked) = false := by
    rw [← Function.iterate_succ_apply]
    exact decide_eq_false (M.unmarkedAt sym a _ (by omega) (by omega))
  rw [untilMark_eq _ _ _ _ _ (by omega) H N]
  exact congrArg some E

/-- The reported row includes both endpoint occurrences. This matters for
    a loop: first and last labels may coincide even though both darts differ. -/
def row (vertices : List V) (a : M.StartDart) : Option (List V × Dart E) :=
  (M.execSpan sym vertices a).map (fun k =>
    ((List.range (k+1)).map (fun i => ((M.execAdvance sym vertices)^[i] a.val).src),
      (((M.execAdvance sym vertices)^[k-1] a.val)).rev sym))

theorem row_exact (vertices : List V) (full : ∀ v, v∈vertices) (a : M.StartDart) :
    M.row sym vertices a = some
      ((List.range (M.len sym a+1)).map (fun i => (M.dartAt sym a i).src),
        (M.opposite sym a).val) := by
  simp [row,M.execSpan_eq sym vertices full,M.execAdvance_eq sym vertices full,dartAt,opposite]

#print axioms execTurn_eq
#print axioms execSpan_eq
#print axioms row_exact
end BurningVerified.DartCorridors.Marking
