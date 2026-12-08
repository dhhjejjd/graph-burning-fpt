import SymbolicAffine
import MarkerContact
import SemanticComplete

namespace BurningVerified.Symbolic
open Corridors

variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))

/-- A home tag is a finite branch choice. The coordinate of a corridor home
    remains a variable, not an enumerated expanded-graph vertex. -/
abbrev Tag (h c : ℕ) := Fin h ⊕ Fin c

def interpret (tag : Tag h c) (x : ℕ)
    (valid : ∀ e, tag = .inr e → x < G.len e) : G.Home :=
  match tag with
  | .inl a => .mark a
  | .inr e => .inside e x (valid e rfl)

def homeTag : G.Home → Tag h c
  | .mark a => .inl a
  | .inside e .. => .inr e

def homeCoord : G.Home → ℕ
  | .mark _ => 0
  | .inside _ x _ => x

theorem interpret_original (home : G.Home) :
    ∃ valid, interpret G (homeTag G home) (homeCoord G home) valid = home := by
  cases home with
  | mark a => exact ⟨by simp [homeTag], rfl⟩
  | inside e x H =>
    refine ⟨?_,rfl⟩
    intro f K
    have E : e=f := Sum.inr.inj K
    simpa [homeCoord,← E] using H

def mergeCost {ι : Type*} : Option (Expr ι) → Option (Expr ι) → Option (Expr ι)
  | none, b => b
  | a, none => a
  | some a, some b => some (.min a b)

def routeCost {ι : Type*} (tag : Tag h c) (x : Expr ι) (a : Fin h) : Option (Expr ι) :=
  match tag with
  | .inl b => (G.solved b a).map fun p => .lit p.len
  | .inr e => mergeCost
      ((G.solved (G.left e) a).map fun p => .add x (.lit p.len))
      ((G.solved (G.right e) a).map fun p => .add (.sub (.lit (G.len e)) x) (.lit p.len))

theorem routeCost_exact {ι : Type*} (v : ι → ℕ) (tag : Tag h c) (x : Expr ι)
    (H : ∀ e, tag = .inr e → x.eval v < G.len e) (a : Fin h) :
    (routeCost G tag x a).map (Expr.eval v) =
      ((interpret G tag (x.eval v) H).access G.solved a).map Access.cost := by
  cases tag with
  | inl b =>
    cases E : G.solved b a <;> simp [routeCost,interpret,Home.access,E,Expr.eval]
  | inr e =>
    cases L : G.solved (G.left e) a <;> cases R : G.solved (G.right e) a
    all_goals simp [routeCost,interpret,Home.access,L,R,mergeCost,better,Expr.eval]
    rename_i p q
    split
    · simp; omega
    · simp; omega

def endExpr {ι : Type*} (tag : Tag h c) (x r : Expr ι) (e : Fin c) (side : Bool) : Expr ι :=
  match routeCost G tag x (G.endMark e side) with
  | none => .lit 0
  | some cost => .min (.lit (G.len e-1)) (.sub r cost)

def frontExpr {ι : Type*} (e : Fin c) (side : Bool) (x : Expr ι) : Expr ι :=
  if side then .sub (.lit (G.len e)) x else x

def directExpr {ι : Type*} (tag : Tag h c) (x r : Expr ι) (e : Fin c) (side : Bool) : Expr ι :=
  match tag with
  | .inl _ => .lit 0
  | .inr f =>
    if f=e then
      let p := frontExpr G e side x
      .select p r (.min (.lit (G.len e-1)) (.add p r)) (.lit 0)
    else .lit 0

theorem endExpr_exact {ι : Type*} (v : ι → ℕ) (tag : Tag h c) (x r : Expr ι)
    (H : ∀ e, tag = .inr e → x.eval v < G.len e) (e : Fin c) (side : Bool) :
    (endExpr G tag x r e side).eval v =
      G.endWidth ⟨r.eval v,interpret G tag (x.eval v) H⟩ e side := by
  have E := routeCost_exact G v tag x H (G.endMark e side)
  unfold endExpr endWidth
  cases O : routeCost G tag x (G.endMark e side) <;>
    cases P : (interpret G tag (x.eval v) H).access G.solved (G.endMark e side) <;>
    simp_all [Expr.eval]

theorem directExpr_exact {ι : Type*} (v : ι → ℕ) (tag : Tag h c) (x r : Expr ι)
    (H : ∀ e, tag = .inr e → x.eval v < G.len e) (e : Fin c) (side : Bool) :
    (directExpr G tag x r e side).eval v =
      G.directWidth ⟨r.eval v,interpret G tag (x.eval v) H⟩ e side := by
  cases tag with
  | inl _ => rfl
  | inr f =>
    by_cases E : f=e
    · subst f
      cases side <;> simp [directExpr,directWidth,frontExpr,front,Expr.eval,interpret]
    · simp [directExpr,directWidth,interpret,E,Expr.eval]

/-- A nonzero score is exactly true marker coverage. Missing routes
    contribute zero rather than a fabricated distance. -/
def coverExpr {ι : Type*} (tag : Tag h c) (x r : Expr ι) (a : Fin h) : Expr ι :=
  match routeCost G tag x a with
  | none => .lit 0
  | some cost => .sub (.add r (.lit 1)) cost

theorem coverExpr_exact {ι : Type*} (v : ι → ℕ) (tag : Tag h c) (x r : Expr ι)
    (H : ∀ e, tag = .inr e → x.eval v < G.len e) (a : Fin h) :
    0 < (coverExpr G tag x r a).eval v ↔
      Ball G.Edge (r.eval v) (interpret G tag (x.eval v) H).loc (.inl a) := by
  have E := routeCost_exact G v tag x H a
  rw [G.computed_shortest]
  change _ ↔ AtMost Access.cost ((interpret G tag (x.eval v) H).access G.solved a) (r.eval v)
  unfold coverExpr
  cases O : routeCost G tag x a <;>
    cases P : (interpret G tag (x.eval v) H).access G.solved a <;>
    simp_all [Expr.eval,AtMost]

variable {ι : Type*}

/-- A list of symbolic balls with fixed marker/home-route topology. -/
structure BallExpr where
  tag : Tag h c
  x : Expr ι
  r : Expr ι

variable (bs : List (BallExpr (ι:=ι) (h:=h) (c:=c))) (v : ι → ℕ)

def Valid : Prop := ∀ b∈bs, ∀ e, b.tag = .inr e → b.x.eval v < G.len e

def sources (H : Valid G bs v) : List G.Source :=
  bs.attach.map fun b => ⟨b.val.r.eval v,interpret G b.val.tag (b.val.x.eval v) (H _ b.prop)⟩

def spanExpr (e : Fin c) (side : Bool) : Expr ι :=
  bs.foldl (fun n b =>
    .max n (.max (endExpr G b.tag b.x b.r e side) (directExpr G b.tag b.x b.r e side))) (.lit 0)

def gapExpr (e : Fin c) : Expr ι :=
  .sub (.sub (.lit (G.len e-1)) (spanExpr G bs e false)) (spanExpr G bs e true)

theorem spanExpr_exact (H : Valid G bs v) (m : ℕ)
    (ready : ∀ s∈sources G bs v H,s.r<m) (e : Fin c) (side : Bool) :
    (spanExpr G bs e side).eval v = (G.span G.solved m (sources G bs v H) [] e side).w := by
  rw [G.span_fold m ready [] e side]
  let f := fun n (b : BallExpr (ι:=ι) (h:=h) (c:=c)) =>
    Expr.max n (.max (endExpr G b.tag b.x b.r e side) (directExpr G b.tag b.x b.r e side))
  let g := fun n (s : G.Source) => max n (max (G.endWidth s e side) (G.directWidth s e side))
  let S : {b // b∈bs} → G.Source := fun b =>
    ⟨b.val.r.eval v,interpret G b.val.tag (b.val.x.eval v) (H _ b.prop)⟩
  have F : ∀ (ys : List {b // b∈bs}) (n : Expr ι),
      ((ys.map Subtype.val).foldl f n).eval v = (ys.map S).foldl g (n.eval v) := by
    intro ys
    induction ys with
    | nil => intro; rfl
    | cons b ys ih =>
      intro n
      simp only [List.map_cons,List.foldl_cons,ih]
      congr 1
      simp only [f,g,S,Expr.eval,endExpr_exact G v _ _ _ (H _ b.prop),
        directExpr_exact G v _ _ _ (H _ b.prop)]
  have E := F bs.attach (.lit 0)
  change (bs.attach.unattach.foldl f (.lit 0)).eval v = _ at E
  rw [List.unattach_attach] at E
  exact E

theorem gapExpr_exact (H : Valid G bs v) (m : ℕ)
    (ready : ∀ s∈sources G bs v H,s.r<m) (e : Fin c) :
    (gapExpr G bs e).eval v = G.gapLength m (sources G bs v H) [] e := by
  simp only [gapExpr,Expr.eval,gapLength,spanExpr_exact G bs v H m ready]

theorem gap_compiles (H : Valid G bs v) (m : ℕ)
    (ready : ∀ s∈sources G bs v H,s.r<m) (e : Fin c) (z : ℤ) :
    graph (fun i => (v i : ℤ)) (gapExpr G bs e).compile z ↔
      z = (G.gapLength m (sources G bs v H) [] e : ℤ) := by
  rw [compile_exact,gapExpr_exact G bs v H m ready]

#print axioms routeCost_exact
#print axioms coverExpr_exact
#print axioms gap_compiles
end BurningVerified.Symbolic
