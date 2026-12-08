import SymbolicBranch
import LinearFormula

namespace BurningVerified.Symbolic
open Corridors CapacityList
open scoped BigOperators

/-- Static labels; only the labels appearing in the emitted rows are read. -/
inductive Var (q c : ℕ) where
  | ball : Key q → Var q c
  | gap : Fin c → Var q c
  | slot : ℕ → ℕ → Bool → Var q c

variable {h c q : ℕ} (G : Corridors (Fin h) (Fin c))
abbrev X (i : Fin q) : Linear (Var q c) := .var (.ball (i,false))
abbrev R (i : Fin q) : Linear (Var q c) := .var (.ball (i,true))
abbrev D (e : Fin c) : Linear (Var q c) := .var (.gap e)

def coordF (tag : Fin q → Tag h c) (i : Fin q) : Formula (Var q c) :=
  match tag i with
  | .inl _ => truth
  | .inr e => .le (.add (X i) (.lit 1)) (.lit (G.len e))

theorem coordF_exact (tag : Fin q → Tag h c) (i : Fin q) (v : Var q c → ℤ) :
    (coordF G tag i).holds v ↔
      ∀ e, tag i = .inr e → v (.ball (i,false))+1≤(G.len e:ℤ) := by
  unfold coordF
  cases E : tag i <;> simp [Formula.holds,Linear.eval,E]

def scoreF (tag : Fin q → Tag h c) (i : Fin q) (a : Fin h) : Formula (Var q c) :=
  pieceF Var.ball (layoutScore G tag i a).compile (.le (.lit 1))

theorem val_split (v : Var q c → ℤ) :
    (fun i => v (.ball i)) =
      integerVal (fun i => v (.ball (i,false))) (fun i => v (.ball (i,true))) := by
  funext ⟨i,b⟩
  cases b <;> rfl

def geomF (m : ℕ) (tag : Fin q → Tag h c) : Formula (Var q c) :=
  let balls := List.finRange q
  let marks := List.finRange h
  let corridors := List.finRange c
  andF (allF balls fun i => andF (.le (.lit 0) (X i))
      (andF (.le (.lit 0) (R i)) (.le (.add (R i) (.lit 1)) (.lit m))))
  (andF (allF balls (coordF G tag))
  (andF (allF balls fun i => allF balls fun j =>
      if i=j then truth else diffF (R i) (R j))
  (andF (allF marks fun a => anyF balls fun i => scoreF G tag i a)
  (andF (allF balls fun i => anyF marks fun a => scoreF G tag i a)
    (allF corridors fun e => pieceF Var.ball (gapExpr G (layout tag) e).compile (eqF (D e)))))))

theorem geomF_exact (m : ℕ) (tag : Fin q → Tag h c) (v : Var q c → ℤ) :
    (geomF G m tag).holds v ↔
      IntegerLayout G m tag (fun i => v (.ball (i,false)))
        (fun i => v (.ball (i,true))) (fun e => v (.gap e)) := by
  have distinct (i j : Fin q) :
      (if i=j then truth else diffF (R i) (R j)).holds v ↔
        i≠j → apart (v (.ball (i,true))) (v (.ball (j,true))) := by
    by_cases E:i=j <;> simp [E,Linear.eval,apart]
  simp only [geomF,holds_andF,holds_allF,holds_anyF,Formula.holds,Linear.eval,coordF_exact,
    distinct,scoreF,pieceF_ge,pieceF_eq,val_split,List.mem_finRange,true_implies,true_and,IntegerLayout]

#print axioms geomF_exact
end BurningVerified.Symbolic
