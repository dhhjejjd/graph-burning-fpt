import Mathlib.Data.Int.Basic

namespace BurningVerified.Symbolic
universe u
variable {ι : Type u}

/-- Trees of integer affine expressions. Every multiplication by a constant
    is expressible by coefficients; the geometry uses only ±1. -/
inductive Linear (ι : Type u) where
  | lit : ℤ → Linear ι
  | var : ι → Linear ι
  | add : Linear ι → Linear ι → Linear ι
  | sub : Linear ι → Linear ι → Linear ι

def Linear.eval (v : ι → ℤ) : Linear ι → ℤ
  | .lit n => n
  | .var i => v i
  | .add a b => a.eval v + b.eval v
  | .sub a b => a.eval v - b.eval v

abbrev Guard (ι : Type u) := Linear ι × Linear ι
def Guard.holds (v : ι → ℤ) (g : Guard ι) : Prop := g.1.eval v ≤ g.2.eval v

/-- A branch consists of a conjunction of linear inequalities and its
    affine output. Overlaps on ties are permitted. -/
abbrev Piece (ι : Type u) := List (Guard ι) × Linear ι

inductive Expr (ι : Type u) where
  | lit : ℕ → Expr ι
  | var : ι → Expr ι
  | add : Expr ι → Expr ι → Expr ι
  | sub : Expr ι → Expr ι → Expr ι
  | min : Expr ι → Expr ι → Expr ι
  | max : Expr ι → Expr ι → Expr ι
  | select : Expr ι → Expr ι → Expr ι → Expr ι → Expr ι

def Expr.eval (v : ι → ℕ) : Expr ι → ℕ
  | .lit n => n
  | .var i => v i
  | .add a b => a.eval v + b.eval v
  | .sub a b => a.eval v - b.eval v
  | .min a b => Nat.min (a.eval v) (b.eval v)
  | .max a b => Nat.max (a.eval v) (b.eval v)
  | .select a b t f => if a.eval v ≤ b.eval v then t.eval v else f.eval v

def cross (xs ys : List (Piece ι)) (k : Linear ι → Linear ι → List (Piece ι)) :
    List (Piece ι) :=
  xs.flatMap fun (xsG,x) => ys.flatMap fun (ysG,y) =>
    (k x y).map fun (gs,z) => (xsG ++ ysG ++ gs,z)

def crossSelect (xs ys ts fs : List (Piece ι)) : List (Piece ι) :=
  cross xs ys fun a b =>
    (ts.map fun (gs,t) => ((a,b)::gs,t)) ++
    (fs.map fun (gs,f) => ((.add b (.lit 1),a)::gs,f))

def Expr.compile : Expr ι → List (Piece ι)
  | .lit n => [([], .lit n)]
  | .var i => [([], .var i)]
  | .add a b => cross a.compile b.compile fun x y => [([], .add x y)]
  | .sub a b => cross a.compile b.compile fun x y => [([(y,x)], .sub x y), ([(x,y)], .lit 0)]
  | .min a b => cross a.compile b.compile fun x y => [([(x,y)],x), ([(y,x)],y)]
  | .max a b => cross a.compile b.compile fun x y => [([(y,x)],x), ([(x,y)],y)]
  | .select a b t f => crossSelect a.compile b.compile t.compile f.compile

def graph (v : ι → ℤ) (ps : List (Piece ι)) (z : ℤ) : Prop :=
  ∃ p∈ps, (∀ g∈p.1, Guard.holds v g) ∧ p.2.eval v = z

theorem graph_cross (v : ι → ℤ) (xs ys : List (Piece ι))
    (k : Linear ι → Linear ι → List (Piece ι)) (z : ℤ) :
    graph v (cross xs ys k) z ↔
      ∃ x∈xs, ∃ y∈ys, (∀ g∈x.1, Guard.holds v g) ∧
        (∀ g∈y.1, Guard.holds v g) ∧ graph v (k x.2 y.2) z := by
  unfold graph cross
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p,⟨⟨xG,x⟩,hx,⟨yG,y⟩,hy,⟨gs,f⟩,hf,rfl⟩,hg,hz⟩
    exact ⟨_,hx,_,hy,fun g H => hg g (by simp [H]),
      fun g H => hg g (by simp [H]), _,hf,fun g H => hg g (by simp [H]),hz⟩
  · rintro ⟨⟨xG,x⟩,hx,⟨yG,y⟩,hy,hxG,hyG,⟨gs,f⟩,hf,hgs,rfl⟩
    refine ⟨_, ⟨_,hx,_,hy,_,hf,rfl⟩, ?_,rfl⟩
    intro g H
    simp only [List.mem_append] at H
    rcases H with (H|H)|H
    · exact hxG g H
    · exact hyG g H
    · exact hgs g H

theorem graph_cross_values (v : ι → ℤ) (xs ys : List (Piece ι))
    (k : Linear ι → Linear ι → List (Piece ι)) (z A B : ℤ)
    (X : ∀ x, graph v xs x ↔ x=A) (Y : ∀ y, graph v ys y ↔ y=B)
    (P : ∀ a b, a.eval v=A → b.eval v=B →
      (graph v (k a b) z ↔ Q)) :
    graph v (cross xs ys k) z ↔ Q := by
  rw [graph_cross]
  constructor
  · rintro ⟨a,ha,b,hb,ga,gb,R⟩
    exact (P a.2 b.2 ((X _).mp ⟨a,ha,ga,rfl⟩) ((Y _).mp ⟨b,hb,gb,rfl⟩)).mp R
  · intro R
    obtain ⟨a,ha,ga,ea⟩ := (X A).mpr rfl
    obtain ⟨b,hb,gb,eb⟩ := (Y B).mpr rfl
    exact ⟨a,ha,b,hb,ga,gb,(P a.2 b.2 ea eb).mpr R⟩

theorem graph_append (v : ι → ℤ) (as bs : List (Piece ι)) (z : ℤ) :
    graph v (as++bs) z ↔ graph v as z ∨ graph v bs z := by
  unfold graph
  simp only [List.mem_append]
  constructor
  · rintro ⟨p,(ha|hb),hg,hz⟩
    · exact Or.inl ⟨p,ha,hg,hz⟩
    · exact Or.inr ⟨p,hb,hg,hz⟩
  · rintro (⟨p,ha,hg,hz⟩|⟨p,hb,hg,hz⟩)
    · exact ⟨p,Or.inl ha,hg,hz⟩
    · exact ⟨p,Or.inr hb,hg,hz⟩

theorem graph_cons_guard (v : ι → ℤ) (ps : List (Piece ι)) (g : Guard ι) (z : ℤ) :
    graph v (ps.map fun (gs,x) => (g::gs,x)) z ↔ Guard.holds v g ∧ graph v ps z := by
  unfold graph
  simp only [List.mem_map]
  constructor
  · rintro ⟨p,⟨⟨gs,x⟩,hp,rfl⟩,H,E⟩
    exact ⟨H g (by simp), ⟨(gs,x),hp,fun d D => H d (by simp [D]),E⟩⟩
  · rintro ⟨H,⟨⟨gs,x⟩,hp,hg,hz⟩⟩
    refine ⟨_,⟨(gs,x),hp,rfl⟩,?_,hz⟩
    intro d D
    simp only [List.mem_cons] at D
    rcases D with rfl|D
    · exact H
    · exact hg d D

theorem graph_singleton (v : ι → ℤ) (p : Piece ι) (z : ℤ) :
    graph v [p] z ↔ (∀ g∈p.1, Guard.holds v g) ∧ p.2.eval v=z := by simp [graph]

theorem graph_pair (v : ι → ℤ) (p q : Piece ι) (z : ℤ) :
    graph v [p,q] z ↔ graph v [p] z ∨ graph v [q] z :=
  graph_append v [p] [q] z

theorem compile_exact (v : ι → ℕ) (e : Expr ι) (z : ℤ) :
    graph (fun i => (v i : ℤ)) e.compile z ↔ z = (e.eval v : ℤ) := by
  induction e generalizing z with
  | lit n => simp [Expr.compile, graph, Expr.eval, Linear.eval, eq_comm]
  | var i => simp [Expr.compile, graph, Expr.eval, Linear.eval, eq_comm]
  | add a b ia ib =>
    simp only [Expr.compile,Expr.eval,Int.natCast_add]
    apply graph_cross_values _ _ _ _ _ _ _ ia ib
    intro x y X Y
    simp [graph,Linear.eval,X,Y,eq_comm]
  | sub a b ia ib =>
    simp only [Expr.compile,Expr.eval]
    apply graph_cross_values _ _ _ _ _ _ _ ia ib
    intro x y X Y
    simp only [graph_pair,graph_singleton,List.mem_singleton,forall_eq,Guard.holds,Linear.eval,X,Y]
    omega
  | min a b ia ib =>
    simp only [Expr.compile,Expr.eval]
    apply graph_cross_values _ _ _ _ _ _ _ ia ib
    intro x y X Y
    simp only [graph_pair,graph_singleton,List.mem_singleton,forall_eq,Guard.holds,Linear.eval,X,Y]
    by_cases H : a.eval v ≤ b.eval v
    · rw [show Nat.min (a.eval v) (b.eval v) = a.eval v from Nat.min_eq_left H]
      omega
    · rw [show Nat.min (a.eval v) (b.eval v) = b.eval v from Nat.min_eq_right (by omega)]
      omega
  | max a b ia ib =>
    simp only [Expr.compile,Expr.eval]
    apply graph_cross_values _ _ _ _ _ _ _ ia ib
    intro x y X Y
    simp only [graph_pair,graph_singleton,List.mem_singleton,forall_eq,Guard.holds,Linear.eval,X,Y]
    by_cases H : a.eval v ≤ b.eval v
    · rw [show Nat.max (a.eval v) (b.eval v) = b.eval v from Nat.max_eq_right H]
      omega
    · rw [show Nat.max (a.eval v) (b.eval v) = a.eval v from Nat.max_eq_left (by omega)]
      omega
  | select a b t f ia ib it iff =>
    simp only [Expr.compile,crossSelect,Expr.eval]
    apply graph_cross_values _ _ _ _ _ _ _ ia ib
    intro x y X Y
    rw [graph_append,graph_cons_guard,graph_cons_guard,it,iff]
    simp only [Guard.holds,Linear.eval,X,Y,Int.reduceNeg]
    split <;> omega

#print axioms compile_exact
end BurningVerified.Symbolic
