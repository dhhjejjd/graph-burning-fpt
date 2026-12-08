import SymbolicAffine

namespace BurningVerified.Symbolic
universe u w
variable {ι : Type u} {κ : Type w}

inductive Formula (ι : Type u) where
  | le : Linear ι → Linear ι → Formula ι
  | all : List (Formula ι) → Formula ι
  | any : List (Formula ι) → Formula ι

mutual
  def Formula.holds (v : ι → ℤ) : Formula ι → Prop
    | .le x y => x.eval v ≤ y.eval v
    | .all fs => holdAll v fs
    | .any fs => holdAny v fs
  def holdAll (v : ι → ℤ) : List (Formula ι) → Prop
    | [] => True
    | f::fs => f.holds v ∧ holdAll v fs
  def holdAny (v : ι → ℤ) : List (Formula ι) → Prop
    | [] => False
    | f::fs => f.holds v ∨ holdAny v fs
end

@[simp] theorem holdAll_iff (v : ι → ℤ) (fs : List (Formula ι)) :
    holdAll v fs ↔ ∀ f∈fs, f.holds v := by
  induction fs <;> simp [holdAll, *]

@[simp] theorem holdAny_iff (v : ι → ℤ) (fs : List (Formula ι)) :
    holdAny v fs ↔ ∃ f∈fs, f.holds v := by
  induction fs <;> simp [holdAny, *]

def eqF (a b : Linear ι) : Formula ι := .all [.le a b,.le b a]
def diffF (a b : Linear ι) : Formula ι := .any [.le (.add a (.lit 1)) b, .le (.add b (.lit 1)) a]
def allF (xs : List κ) (f : κ → Formula ι) : Formula ι := .all (xs.map f)
def anyF (xs : List κ) (f : κ → Formula ι) : Formula ι := .any (xs.map f)
def andF (a b : Formula ι) : Formula ι := .all [a,b]
def orF (a b : Formula ι) : Formula ι := .any [a,b]
def falsity : Formula ι := .any []
def truth : Formula ι := .all []

@[simp] theorem holds_allF (v : ι → ℤ) (xs : List κ) (f : κ → Formula ι) :
    (allF xs f).holds v ↔ ∀ x∈xs, (f x).holds v := by
  simp [allF,Formula.holds]
@[simp] theorem holds_anyF (v : ι → ℤ) (xs : List κ) (f : κ → Formula ι) :
    (anyF xs f).holds v ↔ ∃ x∈xs, (f x).holds v := by
  simp [anyF,Formula.holds]
@[simp] theorem holds_andF (v : ι → ℤ) (a b : Formula ι) :
    (andF a b).holds v ↔ a.holds v ∧ b.holds v := by simp [andF,Formula.holds]
@[simp] theorem holds_orF (v : ι → ℤ) (a b : Formula ι) :
    (orF a b).holds v ↔ a.holds v ∨ b.holds v := by simp [orF,Formula.holds]
@[simp] theorem holds_eqF (v : ι → ℤ) (a b : Linear ι) :
    (eqF a b).holds v ↔ a.eval v = b.eval v := by
  change (a.eval v ≤ b.eval v ∧ b.eval v ≤ a.eval v ∧ True) ↔ _
  exact ⟨fun H => Int.le_antisymm H.1 H.2.1, fun H => H ▸ ⟨Int.le_refl _,Int.le_refl _,trivial⟩⟩
@[simp] theorem holds_diffF (v : ι → ℤ) (a b : Linear ι) :
    (diffF a b).holds v ↔ a.eval v+1 ≤ b.eval v ∨ b.eval v+1 ≤ a.eval v := by
  simp [diffF,Formula.holds,Linear.eval]
@[simp] theorem holds_truth (v : ι → ℤ) : truth.holds v := by simp [truth,Formula.holds]
@[simp] theorem holds_not_falsity (v : ι → ℤ) : ¬falsity.holds v := by simp [falsity,Formula.holds]

def Linear.rename (f : ι → κ) : Linear ι → Linear κ
  | .lit n => .lit n
  | .var i => .var (f i)
  | .add a b => .add (a.rename f) (b.rename f)
  | .sub a b => .sub (a.rename f) (b.rename f)

@[simp] theorem Linear.rename_exact (v : κ → ℤ) (f : ι → κ) (e : Linear ι) :
    (e.rename f).eval v = e.eval (fun i => v (f i)) := by
  induction e <;> simp [Linear.rename,Linear.eval, *]

def pieceF (lift : ι → κ) (ps : List (Piece ι)) (use : Linear κ → Formula κ) : Formula κ :=
  anyF ps fun p => andF
    (allF p.1 fun g => .le (g.1.rename lift) (g.2.rename lift)) (use (p.2.rename lift))

theorem pieceF_eq (lift : ι → κ) (ps : List (Piece ι)) (out : Linear κ) (v : κ → ℤ) :
    (pieceF lift ps (eqF out)).holds v ↔ graph (fun i => v (lift i)) ps (out.eval v) := by
  simp [pieceF,graph,Guard.holds,Formula.holds,eq_comm]

theorem pieceF_ge (lift : ι → κ) (ps : List (Piece ι)) (lower : Linear κ) (v : κ → ℤ) :
    (pieceF lift ps (.le lower)).holds v ↔
      ∃ z, lower.eval v ≤ z ∧ graph (fun i => v (lift i)) ps z := by
  simp only [pieceF,holds_anyF,holds_andF,holds_allF,Formula.holds,Linear.rename_exact,graph,Guard.holds]
  constructor
  · rintro ⟨p,P,G,E⟩
    exact ⟨_,E,p,P,G,rfl⟩
  · rintro ⟨z,E,p,P,G,rfl⟩
    exact ⟨p,P,G,E⟩

def pairs (xs : List κ) : List (κ × κ) :=
  match xs with
  | [] => []
  | x::xs => (xs.map fun y => (x,y)) ++ pairs xs

theorem pairs_iff (xs : List κ) (R : κ → κ → Prop) :
    (∀ p∈pairs xs, R p.1 p.2) ↔ xs.Pairwise R := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [List.pairwise_cons,← ih]
    constructor
    · intro H
      exact ⟨fun y Y => H (x,y) (by simp [pairs,Y]),fun p P => H p (by simp [pairs,P])⟩
    · rintro ⟨F,G⟩ p P
      rcases List.mem_append.mp P with A|B
      · obtain ⟨y,Y,rfl⟩ := List.mem_map.mp A
        exact F y Y
      · exact G p B

def sumLin (xs : List (Linear ι)) : Linear ι := xs.foldr Linear.add (.lit 0)
@[simp] theorem sumLin_eval (xs : List (Linear ι)) (v : ι → ℤ) :
    (sumLin xs).eval v = (xs.map (Linear.eval v)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.eval v + (sumLin xs).eval v = x.eval v + (xs.map (Linear.eval v)).sum
    rw [ih]

def joinSystems (xs ys : List (List (Guard ι))) : List (List (Guard ι)) :=
  xs.flatMap fun a => ys.map (a ++ ·)

def HoldsSystem (v : ι → ℤ) (s : List (Guard ι)) : Prop :=
  ∀ g∈s, Guard.holds v g

theorem joinSystems_exact (xs ys : List (List (Guard ι))) (v : ι → ℤ) :
    (∃ s∈joinSystems xs ys, HoldsSystem v s) ↔
    (∃ x∈xs, HoldsSystem v x) ∧ (∃ y∈ys, HoldsSystem v y) := by
  simp only [joinSystems,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨s,⟨a,A,b,B,rfl⟩,H⟩
    exact ⟨⟨a,A,fun g G => H g (by simp [G])⟩,⟨b,B,fun g G => H g (by simp [G])⟩⟩
  · rintro ⟨⟨a,A,H⟩,⟨b,B,K⟩⟩
    exact ⟨a++b,⟨a,A,b,B,rfl⟩,fun g G => (List.mem_append.mp G).elim (H g) (K g)⟩

mutual
  def Formula.systems : Formula ι → List (List (Guard ι))
    | .le a b => [[(a,b)]]
    | .all fs => allSystems fs
    | .any fs => anySystems fs
  def allSystems : List (Formula ι) → List (List (Guard ι))
    | [] => [[]]
    | f::fs => joinSystems f.systems (allSystems fs)
  def anySystems : List (Formula ι) → List (List (Guard ι))
    | [] => []
    | f::fs => f.systems ++ anySystems fs
end

mutual
  theorem Formula.systems_exact (v : ι → ℤ) (f : Formula ι) :
      (∃ s∈f.systems, HoldsSystem v s) ↔ f.holds v := by
    cases f with
    | le a b => simp [Formula.systems,HoldsSystem,Guard.holds,Formula.holds]
    | all fs => simpa only [Formula.systems,Formula.holds,holdAll_iff] using allSystems_exact v fs
    | any fs => simpa only [Formula.systems,Formula.holds,holdAny_iff] using anySystems_exact v fs
  theorem allSystems_exact (v : ι → ℤ) (fs : List (Formula ι)) :
      (∃ s∈allSystems fs,HoldsSystem v s) ↔ ∀ f∈fs, f.holds v := by
    cases fs with
    | nil => simp [allSystems,HoldsSystem]
    | cons f fs => rw [allSystems,joinSystems_exact,Formula.systems_exact v f,allSystems_exact v fs]
                   simp
  theorem anySystems_exact (v : ι → ℤ) (fs : List (Formula ι)) :
      (∃ s∈anySystems fs,HoldsSystem v s) ↔ ∃ f∈fs, f.holds v := by
    cases fs with
    | nil => simp [anySystems]
    | cons f fs =>
      rw [anySystems]
      constructor
      · rintro ⟨s,H,S⟩
        rcases List.mem_append.mp H with A|B
        · exact ⟨f,by simp,(Formula.systems_exact v f).mp ⟨s,A,S⟩⟩
        · obtain ⟨g,G,H⟩ := (anySystems_exact v fs).mp ⟨s,B,S⟩
          exact ⟨g,by simp [G],H⟩
      · rintro ⟨g,G,H⟩
        have headLaw := Formula.systems_exact v f
        rcases List.mem_cons.mp G with rfl|G
        · obtain ⟨s,S,K⟩ := headLaw.mpr H
          exact ⟨s,List.mem_append_left _ S,K⟩
        · obtain ⟨s,S,K⟩ := (anySystems_exact v fs).mpr ⟨g,G,H⟩
          exact ⟨s,List.mem_append_right _ S,K⟩
end

#print axioms Formula.systems_exact
end BurningVerified.Symbolic
