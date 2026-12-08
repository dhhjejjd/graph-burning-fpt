import CompactEmit

namespace BurningVerified.Symbolic
universe u w
variable {ι : Type u} {κ : Type w}

mutual
  def formulaNodes : Formula ι → ℕ
    | .le .. => 1
    | .all fs => 1 + forestNodes fs
    | .any fs => 1 + forestNodes fs
  def forestNodes : List (Formula ι) → ℕ
    | [] => 0
    | f::fs => formulaNodes f + forestNodes fs
end

theorem forest_length (fs : List (Formula ι)) : fs.length ≤ forestNodes fs := by
  induction fs with
  | nil => simp [forestNodes]
  | cons f fs ih =>
    have A : 1 ≤ formulaNodes f := by cases f <;> simp [formulaNodes]
    simp only [List.length_cons,forestNodes]
    omega

mutual
  theorem guarded_size (B : ι → ℕ) (f : Formula ι) :
      (Guarded.rows B f).length + 1 ≤ 4*formulaNodes f := by
    cases f with
    | le a b => simp [Guarded.rows,Guarded.flag,formulaNodes]
    | all fs =>
      have L := forest_length fs
      have S := family_size B fs
      simp only [Guarded.rows,Guarded.flag,List.length_append,List.length_cons,List.length_nil,List.length_map,formulaNodes]
      omega
    | any fs =>
      have S := family_size B fs
      simp only [Guarded.rows,Guarded.flag,List.length_append,List.length_cons,List.length_nil,formulaNodes]
      omega
  theorem family_size (B : ι → ℕ) (fs : List (Formula ι)) :
      (Guarded.family B fs).length + fs.length ≤ 4*forestNodes fs := by
    cases fs with
    | nil => simp [Guarded.family,forestNodes]
    | cons f fs =>
      have L := guarded_size B f
      have S := family_size B fs
      simp only [Guarded.family,List.length_append,List.length_cons,forestNodes]
      omega
end

theorem guard_encoding_size (B : ι → ℕ) (f : Formula ι) :
    (Guarded.encode B f).length ≤ 1+4*formulaNodes f := by
  have S := guarded_size B f
  simp only [Guarded.encode,List.length_cons]
  omega

def exprNodes : Expr ι → ℕ
  | .lit _ | .var _ => 1
  | .add a b | .sub a b | .min a b | .max a b => 1 + exprNodes a + exprNodes b
  | .select a b t f => 1 + exprNodes a + exprNodes b + exprNodes t + exprNodes f

theorem circuit_nodes (input : ι → κ) (key : Expr ι → κ) (e : Expr ι) :
    formulaNodes (Circuit.constraints input key e) ≤ 20*exprNodes e := by
  induction e <;>
    simp only [Circuit.constraints,Circuit.pick,Circuit.strict,formulaNodes,forestNodes,
      andF,orF,eqF,exprNodes] <;> omega

theorem flat_length_const {α β : Type*} (as : List α) (f : α → List β) (n : ℕ)
    (H : ∀ a∈as,(f a).length=n) : (as.flatMap f).length=as.length*n := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons, Nat.add_mul]
    rw [H a (by simp),ih (fun x X => H x (by simp [X])),Nat.add_comm,Nat.one_mul]

theorem layouts_length (h c q : ℕ) : (layouts h c q).length=(h+c)^q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    unfold layouts
    rw [flat_length_const _ _ ((h+c)^q)]
    · simp [homeTags,Nat.pow_succ,Nat.mul_comm]
    · intro a _
      simpa only [List.length_map] using ih

namespace Compact
variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))

theorem emitted_cases (m q : ℕ) :
    (emitFor G m q).length = (h+c)^q * (Nat.factorial c * (c+1)) := by
  unfold emitFor
  rw [flat_length_const _ _ (Nat.factorial c * (c+1)),layouts_length]
  intro tag _
  rw [flat_length_const _ _ (c+1),List.length_permutations,List.length_finRange]
  intro order _
  simp

theorem emitted_total (m : ℕ) :
    (emit G m).length = ((List.range (h+1)).map fun q => (h+c)^q*(Nat.factorial c*(c+1))).sum := by
  simp [emit,List.length_flatMap,emitted_cases]

#print axioms emitted_total
#print axioms guard_encoding_size
#print axioms circuit_nodes
end Compact
end BurningVerified.Symbolic
