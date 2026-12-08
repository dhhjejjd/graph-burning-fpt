import ThinLayout

namespace BurningVerified.Symbolic
open Corridors

variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))

/-- Each actual route costs x+k, a−x+k, or k. The Boolean choice of which
    endpoint is used is made outside the matrix. -/
inductive OfferRoute where
  | flat (k : ℕ)
  | left (k : ℕ)
  | right (a k : ℕ)
  deriving DecidableEq

def OfferRoute.eval : OfferRoute → ℕ → ℕ
  | .flat k, _ => k
  | .left k, x => x+k
  | .right a k, x => a-x+k

def OfferRoute.intEval : OfferRoute → ℤ → ℤ
  | .flat k, _ => k
  | .left k, x => x+k
  | .right a k, x => a-x+k

def routes (tag : Tag h c) (a : Fin h) : List OfferRoute :=
  match tag with
  | .inl b => ((G.solved b a).map fun p => OfferRoute.flat p.len).toList
  | .inr e =>
      ((G.solved (G.left e) a).map fun p => OfferRoute.left p.len).toList ++
      ((G.solved (G.right e) a).map fun p => OfferRoute.right (G.len e) p.len).toList

theorem routes_count (tag : Tag h c) (a : Fin h) : (routes G tag a).length ≤ 2 := by
  cases tag with
  | inl b => cases E : G.solved b a <;> simp [routes,E]
  | inr e => cases L : G.solved (G.left e) a <;> cases R : G.solved (G.right e) a <;> simp [routes,L,R]

theorem route_z (tag : Tag h c) (a : Fin h) (x : ℕ)
    (H : ∀ e, tag=.inr e → x<G.len e) (R : OfferRoute) (M : R ∈ routes G tag a) :
    R.intEval x = (R.eval x : ℤ) := by
  cases tag with
  | inl b =>
    cases E : G.solved b a <;> simp [routes,E] at M
    obtain rfl := M
    rfl
  | inr e =>
    cases L : G.solved (G.left e) a <;> cases K : G.solved (G.right e) a <;>
      simp [routes,L,K] at M
    · obtain rfl := M
      simp [OfferRoute.intEval,OfferRoute.eval,Nat.cast_sub (H e rfl).le]
    · obtain rfl := M
      simp [OfferRoute.intEval,OfferRoute.eval]
    · rcases M with rfl | rfl
      · simp [OfferRoute.intEval,OfferRoute.eval]
      · simp [OfferRoute.intEval,OfferRoute.eval,Nat.cast_sub (H e rfl).le]

theorem route_cost_le {ι : Type*} (tag : Tag h c) (a : Fin h)
    (x : Expr ι) (v : ι → ℕ) (k : ℕ) :
    (∃ C : Expr ι, routeCost G tag x a = some C ∧ C.eval v ≤ k) ↔
    ∃ R ∈ routes G tag a, R.eval (x.eval v) ≤ k := by
  cases tag with
  | inl b =>
    cases E : G.solved b a <;> simp [routeCost,routes,E,OfferRoute.eval,Expr.eval]
  | inr e =>
    cases L : G.solved (G.left e) a <;> cases R : G.solved (G.right e) a <;>
      simp [routeCost,routes,L,R,mergeCost,OfferRoute.eval,Expr.eval]


theorem ball_mark_offer {ι : Type*} (b : BallExpr (ι:=ι) (h:=h) (c:=c))
    (v : ι → ℕ) (a : Fin h) :
    0 < (coverExpr G b.tag b.x b.r a).eval v ↔
      ∃ R ∈ routes G b.tag a, R.eval (b.x.eval v) ≤ b.r.eval v := by
  rw [← route_cost_le G]
  unfold coverExpr
  cases E : routeCost G b.tag b.x a <;> simp [Expr.eval]

def OneSide {ι : Type*} (b : BallExpr (ι:=ι) (h:=h) (c:=c))
    (v : ι → ℕ) (e : Fin c) (side : Bool) (w : ℕ) : Prop :=
  w ≤ G.len e-1 ∧
    ((∃ R ∈ routes G b.tag (G.endMark e side), R.eval (b.x.eval v)+w ≤ b.r.eval v) ∨
     (b.tag=.inr e ∧ let x := (frontExpr G e side b.x).eval v
                    x ≤ b.r.eval v ∧ w ≤ x+b.r.eval v))

theorem one_side_exact {ι : Type*} (b : BallExpr (ι:=ι) (h:=h) (c:=c))
    (v : ι → ℕ) (e : Fin c) (side : Bool) (w : ℕ) (P : 0<w) :
    OneSide G b v e side w ↔
      w ≤ max ((endExpr G b.tag b.x b.r e side).eval v)
        ((directExpr G b.tag b.x b.r e side).eval v) := by
  have end_iff : w ≤ (endExpr G b.tag b.x b.r e side).eval v ↔
      w ≤ G.len e-1 ∧ ∃ R ∈ routes G b.tag (G.endMark e side),
        R.eval (b.x.eval v)+w ≤ b.r.eval v := by
    by_cases N : w ≤ b.r.eval v
    · have A (x : ℕ) : x+w ≤ b.r.eval v ↔ x ≤ b.r.eval v-w := by omega
      simp only [A,← route_cost_le G]
      unfold endExpr
      cases E : routeCost G b.tag b.x (G.endMark e side) with
      | none => simp [Expr.eval,Nat.not_le_of_lt P]
      | some k =>
        simp only [Expr.eval,le_min_iff,Option.some.injEq]
        rw [and_congr_right_iff]
        intro _
        have B : w ≤ b.r.eval v-k.eval v ↔ k.eval v ≤ b.r.eval v-w := by omega
        rw [B]
        exact ⟨fun A => ⟨k,rfl,A⟩,fun ⟨_,rfl,A⟩ => A⟩
    · have A (x : ℕ) : ¬(x+w ≤ b.r.eval v) := by omega
      have F : ¬w ≤ (endExpr G b.tag b.x b.r e side).eval v := by
        unfold endExpr
        cases E : routeCost G b.tag b.x (G.endMark e side) with
        | none => exact Nat.not_le_of_lt P
        | some k =>
          intro K
          change w ≤ min _ (b.r.eval v-k.eval v) at K
          exact N (K.trans ((Nat.min_le_right _ _).trans (Nat.sub_le _ _)))
      exact iff_of_false F (fun ⟨_,R,_,W⟩ => A (R.eval (b.x.eval v)) W)
  have direct_iff : w ≤ (directExpr G b.tag b.x b.r e side).eval v ↔
      w ≤ G.len e-1 ∧ (b.tag = .inr e ∧
        let x := (frontExpr G e side b.x).eval v
        x ≤ b.r.eval v ∧ w ≤ x+b.r.eval v) := by
    cases B : b.tag with
    | inl a => simp [directExpr,Expr.eval,Nat.not_le_of_lt P]
    | inr f =>
      by_cases J : f=e
      · subst f
        rw [directExpr,if_pos rfl]
        change w ≤ (if (frontExpr G e side b.x).eval v ≤ b.r.eval v
          then min (G.len e-1) ((frontExpr G e side b.x).eval v+b.r.eval v)
          else 0) ↔ _
        by_cases X : (frontExpr G e side b.x).eval v ≤ b.r.eval v
        · simp [X]
        · simp [X,Nat.not_le_of_lt P]
      · simp [directExpr,J,Expr.eval,Nat.not_le_of_lt P]
  rw [le_max_iff,end_iff,direct_iff,OneSide]
  exact and_or_left

theorem fold_max_width {α : Type*} (xs : List α) (f : α → ℕ) (z w : ℕ) :
    w ≤ xs.foldl (fun n b => max n (f b)) z ↔ w ≤ z ∨ ∃ b ∈ xs, w ≤ f b := by
  induction xs generalizing z with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons,ih,le_max_iff,List.mem_cons]
    constructor
    · rintro ((L|L)|L)
      · exact Or.inl L
      · exact Or.inr ⟨b,Or.inl rfl,L⟩
      · obtain ⟨u,U,L⟩ := L
        exact Or.inr ⟨u,Or.inr U,L⟩
    · rintro (L|⟨u,U,L⟩)
      · exact Or.inl (Or.inl L)
      · rcases U with rfl | U
        · exact Or.inl (Or.inr L)
        · exact Or.inr ⟨u,U,L⟩

theorem span_offer_exact {ι : Type*} (bs : List (BallExpr (ι:=ι) (h:=h) (c:=c)))
    (v : ι → ℕ) (e : Fin c) (side : Bool) (w : ℕ) :
    w ≤ (spanExpr G bs e side).eval v ↔ w=0 ∨ ∃ b∈bs, OneSide G b v e side w := by
  let f (b : BallExpr (ι:=ι) (h:=h) (c:=c)) :=
    max ((endExpr G b.tag b.x b.r e side).eval v)
      ((directExpr G b.tag b.x b.r e side).eval v)
  let g (n : Expr ι) (b : BallExpr (ι:=ι) (h:=h) (c:=c)) :=
    Expr.max n (.max (endExpr G b.tag b.x b.r e side) (directExpr G b.tag b.x b.r e side))
  have E (xs : List (BallExpr (ι:=ι) (h:=h) (c:=c))) (x : Expr ι) :
      (xs.foldl g x).eval v = xs.foldl (fun n b => max n (f b)) (x.eval v) := by
    induction xs generalizing x with
    | nil => rfl
    | cons b bs ih => simp [ih,g,f,Expr.eval]
  change w ≤ (bs.foldl g (.lit 0)).eval v ↔ _
  rw [E,fold_max_width]
  by_cases Z : w=0
  · simp [Z]
  · simp only [Expr.eval, Nat.le_zero, Z,false_or]
    exact exists_congr (fun b => and_congr_right (fun _ =>
      (one_side_exact G b v e side w (Nat.pos_of_ne_zero Z)).symm))

def GapOffer {ι : Type*} (bs : List (BallExpr (ι:=ι) (h:=h) (c:=c)))
    (v : ι → ℕ) (e : Fin c) (d : ℕ) : Prop :=
  ∃ l r, (l=0 ∨ ∃ b∈bs, OneSide G b v e false l) ∧
    (r=0 ∨ ∃ b∈bs, OneSide G b v e true r) ∧ G.len e-1 ≤ d+l+r

theorem gap_offer_exact {ι : Type*} (bs : List (BallExpr (ι:=ι) (h:=h) (c:=c)))
    (v : ι → ℕ) (e : Fin c) (d : ℕ) :
    GapOffer G bs v e d ↔ (gapExpr G bs e).eval v ≤ d := by
  unfold GapOffer
  simp only [← span_offer_exact, gapExpr,Expr.eval]
  constructor
  · rintro ⟨l,r,L,R,D⟩
    omega
  · intro D
    exact ⟨_,_,le_rfl,le_rfl,by omega⟩

#print axioms routes_count
#print axioms route_z
#print axioms ball_mark_offer
#print axioms span_offer_exact
#print axioms gap_offer_exact
end BurningVerified.Symbolic
