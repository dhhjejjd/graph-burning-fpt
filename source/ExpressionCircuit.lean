import LinearFormula

namespace BurningVerified.Symbolic.Circuit
universe u w
variable {ι : Type u} {κ : Type w}

/-- The expression value can be shared by equal subtrees. No branch
    products are constructed. -/
def out (key : Expr ι → κ) (e : Expr ι) : Linear κ := .var (key e)

def strict (x y : Linear κ) : Formula κ := .le (.add x (.lit 1)) y

def pick (checkA checkB : Formula κ) (z a b : Linear κ) : Formula κ :=
  orF (andF checkA (eqF z a)) (andF checkB (eqF z b))

def constraints (input : ι → κ) (key : Expr ι → κ) : Expr ι → Formula κ
  | .lit n => eqF (out key (.lit n)) (.lit n)
  | .var i => eqF (out key (.var i)) (.var (input i))
  | .add a b =>
    andF (andF (constraints input key a) (constraints input key b)) <|
      eqF (out key (.add a b)) (.add (out key a) (out key b))
  | .sub a b =>
    andF (andF (constraints input key a) (constraints input key b)) <|
      pick (.le (out key a) (out key b)) (.le (out key b) (out key a))
        (out key (.sub a b)) (.lit 0) (.sub (out key a) (out key b))
  | .min a b =>
    andF (andF (constraints input key a) (constraints input key b)) <|
      pick (.le (out key a) (out key b)) (.le (out key b) (out key a))
        (out key (.min a b)) (out key a) (out key b)
  | .max a b =>
    andF (andF (constraints input key a) (constraints input key b)) <|
      pick (.le (out key b) (out key a)) (.le (out key a) (out key b))
        (out key (.max a b)) (out key a) (out key b)
  | .select a b t f =>
    andF (andF (constraints input key a) (constraints input key b)) <|
      andF (andF (constraints input key t) (constraints input key f)) <|
        pick (.le (out key a) (out key b)) (strict (out key b) (out key a))
          (out key (.select a b t f)) (out key t) (out key f)

theorem holds_pick (w : κ → ℤ) (checkA checkB : Formula κ) (z a b : Linear κ) :
    (pick checkA checkB z a b).holds w ↔
      checkA.holds w ∧ z.eval w = a.eval w ∨ checkB.holds w ∧ z.eval w = b.eval w := by
  simp [pick]

theorem nat_min_cast (a b : ℕ) :
    (Nat.min a b:ℤ)= if a≤b then a else b := by
  by_cases H : a≤b
  · simpa [H] using congrArg Int.ofNat (Nat.min_eq_left H)
  · have K : b≤a := by omega
    simpa [H] using congrArg Int.ofNat (Nat.min_eq_right K)

theorem nat_max_cast (a b : ℕ) :
    (Nat.max a b:ℤ)= if a≤b then b else a := by
  by_cases H : a≤b
  · simpa [H] using congrArg Int.ofNat (Nat.max_eq_right H)
  · have K : b≤a := by omega
    simpa [H] using congrArg Int.ofNat (Nat.max_eq_left K)

theorem sound (input : ι → κ) (key : Expr ι → κ) (w : κ → ℤ) {v : ι → ℕ}
    (V : ∀ i, w (input i)=(v i:ℤ)) (e : Expr ι)
    (H : (constraints input key e).holds w) : w (key e)=(e.eval v:ℤ) := by
  induction e with
  | lit n => simpa [constraints,Expr.eval,out,Linear.eval] using H
  | var i => simpa [constraints,Expr.eval,out,Linear.eval,V] using H
  | add a b ia ib =>
    simp only [constraints,holds_andF,holds_eqF,out,Linear.eval] at H
    simp [Expr.eval,H.2,ia H.1.1,ib H.1.2]
  | sub a b ia ib =>
    simp only [constraints,holds_andF,holds_pick,out,Formula.holds,Linear.eval] at H
    have A := ia H.1.1
    have B := ib H.1.2
    simp only [A,B] at H
    simp only [Expr.eval]
    omega
  | min a b ia ib =>
    simp only [constraints,holds_andF,holds_pick,out,Formula.holds,Linear.eval] at H
    have A := ia H.1.1
    have B := ib H.1.2
    simp only [A,B] at H
    simp only [Expr.eval,nat_min_cast]
    split <;> omega
  | max a b ia ib =>
    simp only [constraints,holds_andF,holds_pick,out,Formula.holds,Linear.eval] at H
    have A := ia H.1.1
    have B := ib H.1.2
    simp only [A,B] at H
    simp only [Expr.eval,nat_max_cast]
    split <;> omega
  | select a b t f ia ib it iff =>
    simp only [constraints,holds_andF,holds_pick,out,strict,Formula.holds,Linear.eval] at H
    have A := ia H.1.1
    have B := ib H.1.2
    have T := it H.2.1.1
    have F := iff H.2.1.2
    simp only [A,B,T,F] at H
    simp only [Expr.eval]
    split <;> omega

theorem complete (input : ι → κ) (key : Expr ι → κ) (w : κ → ℤ) {v : ι → ℕ}
    (V : ∀ i, w (input i)=(v i:ℤ)) (W : ∀ e, w (key e)=(e.eval v:ℤ))
    (e : Expr ι) : (constraints input key e).holds w := by
  induction e with
  | lit n => simp [constraints,out,Linear.eval,W,Expr.eval]
  | var i => simp [constraints,out,Linear.eval,W,V,Expr.eval]
  | add a b ia ib =>
    simp [constraints,ia,ib,out,Linear.eval,W,Expr.eval]
  | sub a b ia ib =>
    simp only [constraints,holds_andF,ia,ib,true_and,holds_pick,out,Formula.holds,Linear.eval,W,Expr.eval]
    omega
  | min a b ia ib =>
    simp only [constraints,holds_andF,ia,ib,true_and,holds_pick,out,Formula.holds,Linear.eval,W,Expr.eval,nat_min_cast]
    split <;> omega
  | max a b ia ib =>
    simp only [constraints,holds_andF,ia,ib,true_and,holds_pick,out,Formula.holds,Linear.eval,W,Expr.eval,nat_max_cast]
    split <;> omega
  | select a b t f ia ib it iff =>
    simp only [constraints,holds_andF,ia,ib,it,iff,true_and,holds_pick,out,strict,
      Formula.holds,Linear.eval,W,Expr.eval]
    split <;> omega

def radius (B : ι → ℕ) : Expr ι → ℕ
  | .lit n => n
  | .var i => B i
  | .add a b => radius B a + radius B b
  | .sub a _ => radius B a
  | .min a _ => radius B a
  | .max a b => max (radius B a) (radius B b)
  | .select _ _ t f => max (radius B t) (radius B f)

theorem radius_ok (B : ι → ℕ) {v : ι → ℕ} (V : ∀ i,v i≤B i) (e : Expr ι) :
    e.eval v≤radius B e := by
  induction e with
  | lit n => simp [Expr.eval,radius]
  | var i => exact V i
  | add a b ia ib => exact Nat.add_le_add ia ib
  | sub a b ia ib => exact Nat.le_trans (Nat.sub_le _ _) ia
  | min a b ia ib =>
    change min (a.eval v) (b.eval v) ≤ radius B a
    exact Nat.le_trans (Nat.min_le_left _ _) ia
  | max a b ia ib =>
    change max (a.eval v) (b.eval v) ≤ max (radius B a) (radius B b)
    omega
  | select a b t f ia ib it iff =>
    simp only [Expr.eval,radius]
    split
    · exact Nat.le_trans it (Nat.le_max_left _ _)
    · exact Nat.le_trans iff (Nat.le_max_right _ _)

mutual
  def renameF (f : ι → κ) : Formula ι → Formula κ
    | .le a b => .le (a.rename f) (b.rename f)
    | .all fs => .all (renameFs f fs)
    | .any fs => .any (renameFs f fs)
  def renameFs (f : ι → κ) : List (Formula ι) → List (Formula κ)
    | [] => []
    | a::as => renameF f a :: renameFs f as
end

mutual
  theorem renameF_exact (f : ι → κ) (w : κ → ℤ) (g : Formula ι) :
      (renameF f g).holds w ↔ g.holds (w ∘ f) := by
    cases g with
    | le a b => simp [renameF,Formula.holds,Function.comp_def]
    | all fs => exact rename_all f w fs
    | any fs => exact rename_any f w fs
  theorem rename_all (f : ι → κ) (w : κ → ℤ) (gs : List (Formula ι)) :
      holdAll w (renameFs f gs) ↔ holdAll (w ∘ f) gs := by
    cases gs with
    | nil => simp [renameFs,holdAll]
    | cons a as =>
      simp only [renameFs,holdAll]
      exact and_congr (renameF_exact f w a) (rename_all f w as)
  theorem rename_any (f : ι → κ) (w : κ → ℤ) (gs : List (Formula ι)) :
      holdAny w (renameFs f gs) ↔ holdAny (w ∘ f) gs := by
    cases gs with
    | nil => simp [renameFs,holdAny]
    | cons a as =>
      simp only [renameFs,holdAny]
      exact or_congr (renameF_exact f w a) (rename_any f w as)
end

#print axioms sound
#print axioms complete
#print axioms renameF_exact
end BurningVerified.Symbolic.Circuit
