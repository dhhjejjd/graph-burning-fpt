import EmitSystems

namespace BurningVerified.Symbolic
universe u
variable {ι : Type u}

abbrev Term (ι : Type u) := ι × ℤ

def dot (v : ι → ℤ) (xs : List (Term ι)) : ℤ :=
  (xs.map fun (i,a) => a * v i).sum

theorem dot_append (v : ι → ℤ) (xs ys : List (Term ι)) :
    dot v (xs++ys) = dot v xs+dot v ys := by simp [dot]

theorem dot_neg (v : ι → ℤ) (xs : List (Term ι)) :
    dot v (xs.map fun (i,a) => (i,-a)) = -(dot v xs) := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    change (-a)*v i + dot v (xs.map fun (i,a) => (i,-a)) = -(a*v i + dot v xs)
    rw [neg_mul,ih]
    omega

def normal : Linear ι → ℤ × List (Term ι)
  | .lit n => (n,[])
  | .var i => (0,[(i,1)])
  | .add a b =>
    let A := normal a
    let B := normal b
    (A.1+B.1, A.2++B.2)
  | .sub a b =>
    let A := normal a
    let B := normal b
    (A.1-B.1, A.2++B.2.map (fun (i,a) => (i,-a)))

theorem normal_exact (v : ι → ℤ) (x : Linear ι) :
    (normal x).1 + dot v (normal x).2 = x.eval v := by
  induction x with
  | lit n => simp [normal,Linear.eval,dot]
  | var i => simp [normal,Linear.eval,dot]
  | add a b ia ib =>
    simp only [normal,dot_append,Linear.eval]; omega
  | sub a b ia ib =>
    simp only [normal,dot_append,dot_neg,Linear.eval]; omega

structure SparseRow (ι : Type u) where
  terms : List (Term ι)
  rhs : ℤ

def SparseRow.holds (v : ι → ℤ) (row : SparseRow ι) : Prop := dot v row.terms ≤ row.rhs

def compileRow (g : Guard ι) : SparseRow ι :=
  let d := normal (.sub g.1 g.2)
  ⟨d.2,-d.1⟩

theorem compileRow_exact (v : ι → ℤ) (g : Guard ι) :
    (compileRow g).holds v ↔ Guard.holds v g := by
  change dot v (normal (.sub g.1 g.2)).2 ≤ -(normal (.sub g.1 g.2)).1 ↔ g.1.eval v ≤ g.2.eval v
  have E := normal_exact v (.sub g.1 g.2)
  simp only [Linear.eval] at E
  omega

def compileSystem (s : List (Guard ι)) : List (SparseRow ι) := s.map compileRow

theorem compileSystem_exact (v : ι → ℤ) (s : List (Guard ι)) :
    (∀ a∈compileSystem s, a.holds v) ↔ HoldsSystem v s := by
  simp only [compileSystem,HoldsSystem,List.forall_mem_map,compileRow_exact]

variable {h c : ℕ}
abbrev MatrixBranch (c : ℕ) := Σ q, List (SparseRow (Var q c))

def emitSparse (G : BurningVerified.Corridors (Fin h) (Fin c)) (m : ℕ) : List (MatrixBranch c) :=
  (emit G m).map fun s => ⟨s.1,compileSystem s.2⟩

def SparseFeasible (s : MatrixBranch c) : Prop :=
  ∃ v : Var s.1 c → ℤ, ∀ a∈s.2, a.holds v

theorem emitSparse_exact (G : BurningVerified.Corridors (Fin h) (Fin c)) (m : ℕ) :
    (∃ s∈emitSparse G m, SparseFeasible s) ↔ ∃ t∈emit G m, Solvable t := by
  simp only [emitSparse,List.mem_map]
  constructor
  · rintro ⟨s,⟨t,T,rfl⟩,v,V⟩
    exact ⟨t,T,v,(compileSystem_exact _ _).mp V⟩
  · rintro ⟨t,T,v,V⟩
    exact ⟨_,⟨t,T,rfl⟩,v,(compileSystem_exact _ _).mpr V⟩

theorem connected_sparse_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) (conn : A.Connected) :
    ∃ h c, ∃ C : BurningVerified.Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ h≤BurningVerified.LeafBounds.markBound (BurningVerified.LeafBounds.maxLeaves A) ∧
      2*c≤BurningVerified.LeafBounds.portBound (BurningVerified.LeafBounds.maxLeaves A) ∧
      (∀ a b, C.Edge a b ↔ A.Adj (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal A.Adj t history ∧ ∀ v, Burned A.Adj t history v) ↔
        ∃ s∈emitSparse C m, SparseFeasible s := by
  obtain ⟨h,c,C,iso,H,B,D,E,T⟩ := connected_emit_iff A conn
  exact ⟨h,c,C,iso,H,B,D,E,fun m => (T m).trans (emitSparse_exact C m).symm⟩

#print axioms emitSparse_exact
#print axioms connected_sparse_iff
end BurningVerified.Symbolic
