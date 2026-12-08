import BoundedSearch

namespace BurningVerified.Volume

def measuredFirst {α β : Type} (f : α → Option β × ℕ) : List α → Option β × ℕ
  | [] => (none,0)
  | a::as =>
    let R := f a
    match R.1 with
    | some b => (some b,R.2)
    | none =>
      let S := measuredFirst f as
      (S.1,R.2+S.2)

theorem measuredFirst_fst {α β : Type} (f : α → Option β × ℕ) (xs : List α) :
    (measuredFirst f xs).1=xs.findSome? (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons a xs I =>
    cases E : (f a).1 <;> simp [measuredFirst,List.findSome?_cons,E,I]

theorem measuredFirst_bound {α β : Type} (f : α → Option β × ℕ) (xs : List α) (B : ℕ)
    (H : ∀ a∈xs,(f a).2≤B) : (measuredFirst f xs).2≤xs.length*B := by
  induction xs with
  | nil => simp [measuredFirst]
  | cons a xs I =>
    have A : (f a).2≤B := H a (by simp)
    have K := I (fun x X => H x (by simp [X]))
    cases E : (f a).1 <;> simp only [measuredFirst,E,List.length_cons,Nat.succ_mul] <;> omega

/-- A call to the residual search counts one node, irrespective of the
    cost of its set operations. Sibling traversal stops on first success. -/
def residualMeasured {n : ℕ} : List (TaggedRow n) → Finset (Fin n) → Option (List (Fin n)) × ℕ
  | [],U => (if U=∅ then some [] else none,1)
  | row::rows,U =>
    let S := measuredFirst (fun c =>
      let R := residualMeasured rows (U \ c.2)
      (R.1.map (c.1::·),R.2)) row
    (S.1,1+S.2)

theorem residualMeasured_fst {n : ℕ} (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    (residualMeasured rows U).1=residualSearch rows U := by
  induction rows generalizing U with
  | nil => rfl
  | cons row rows I => simp [residualMeasured,residualSearch,measuredFirst_fst,I]

def treeBudget (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 1+n*treeBudget n k

theorem descendingRows_nodes {n : ℕ} (edge : Fin n → Fin n → Bool) (k : ℕ)
    (U : Finset (Fin n)) :
    (residualMeasured (descendingRows edge k) U).2≤treeBudget n k := by
  induction k generalizing U with
  | zero => exact le_rfl
  | succ k I =>
    let f := fun c : Fin n × Finset (Fin n) =>
      let R := residualMeasured (descendingRows edge k) (U \ c.2)
      (R.1.map (c.1::·),R.2)
    have H := measuredFirst_bound f (taggedBalls edge k) (treeBudget n k)
      (fun c _ => I (U \ c.2))
    have L : (taggedBalls edge k).length=n := by simp [taggedBalls]
    rw [L] at H
    exact Nat.add_le_add_left H 1

theorem measuredFirst_full {α β : Type} (f : α → Option β × ℕ)
    (xs : List α) (B : ℕ) (H : ∀ a∈xs,(f a).1=none ∧ (f a).2=B) :
    (measuredFirst f xs).2=xs.length*B := by
  induction xs with
  | nil => simp [measuredFirst]
  | cons a xs I =>
    obtain ⟨P,Q⟩ := H a (by simp)
    have Z := I (fun x X => H x (by simp [X]))
    simp [measuredFirst,P,Q,Z,Nat.succ_mul,Nat.add_comm]

/-- With no pruning other than first-success termination, a genuinely
    negative answer traverses the full tree. This is a node count, not a
    statement about running time or the integer-solver fallback. -/
theorem descendingRows_negative_full {n : ℕ} (edge : Fin n → Fin n → Bool) (k : ℕ)
    (U : Finset (Fin n)) (P : residualSearch (descendingRows edge k) U=none) :
    (residualMeasured (descendingRows edge k) U).2=treeBudget n k := by
  induction k generalizing U with
  | zero => rfl
  | succ k I =>
    let f := fun c : Fin n × Finset (Fin n) =>
      let R := residualMeasured (descendingRows edge k) (U \ c.2)
      (R.1.map (c.1::·),R.2)
    have H (c : Fin n × Finset (Fin n)) (C : c∈taggedBalls edge k) :
        (f c).1=none ∧ (f c).2=treeBudget n k := by
      have N := List.findSome?_eq_none_iff.mp P c C
      have E : residualSearch (descendingRows edge k) (U \ c.2)=none := by simpa using N
      have R : (residualMeasured (descendingRows edge k) (U \ c.2)).1=none :=
        (residualMeasured_fst _ _).trans E
      exact ⟨by simp [f,R],I _ E⟩
    have Z := measuredFirst_full f (taggedBalls edge k) (treeBudget n k) H
    have L : (taggedBalls edge k).length=n := by simp [taggedBalls]
    rw [L] at Z
    exact congrArg (1+·) Z

#print axioms descendingRows_negative_full

theorem treeBudget_four (n : ℕ) :
    treeBudget n 4=1+n*(1+n*(1+n*(1+n*1))) := rfl

#print axioms residualMeasured_fst
#print axioms descendingRows_nodes
end BurningVerified.Volume

namespace BurningVerified.Named
open Volume HistoryEngine

/-- Exact diagnostic for the raw fixed-budget schedule search. The empty
    graph has a direct answer and does not build the rows. -/
def RawInput.boundedMeasured (A : RawInput) (k : ℕ) : Bool × ℕ :=
  if 0<A.names.size then
    let R := residualMeasured (descendingRows (arcBool A.arcs) k) Finset.univ
    (R.1.isSome,R.2)
  else (true,0)

theorem RawInput.boundedMeasured_shape (A : RawInput) (k : ℕ) :
    (A.boundedMeasured k).1=(A.solveBounded k).isSome := by
  by_cases H : 0<A.names.size
  · simp [RawInput.boundedMeasured,RawInput.solveBounded,H,residualMeasured_fst]
  · simp [RawInput.boundedMeasured,RawInput.solveBounded,H]

#print axioms RawInput.boundedMeasured_shape
end BurningVerified.Named
