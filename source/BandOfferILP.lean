import BandGraph
import SymbolicInteger

namespace BurningVerified.Symbolic

variable {h c q p : ℕ} (G : Corridors (Fin h) (Fin c))

abbrev BandVar (q p : ℕ) := Key q ⊕ (Fin p × Fin 3)

def OfferRoute.linear {ι : Type*} (R : OfferRoute) (x : Linear ι) : Linear ι :=
  match R with
  | .flat k => .lit k
  | .left k => .add x (.lit k)
  | .right a k => .add (.sub (.lit a) x) (.lit k)

theorem route_linear_eval {ι : Type*} (R : OfferRoute) (x : Linear ι) (v : ι → ℤ) :
    (R.linear x).eval v = R.intEval (x.eval v) := by cases R <;> rfl

def gx (i : Fin q) : Linear (BandVar q p) := .var (.inl (i,false))
def gr (i : Fin q) : Linear (BandVar q p) := .var (.inl (i,true))
def ga (e : Fin p) (k : Fin 3) : Linear (BandVar q p) := .var (.inr (e,k))

def bandVal (x r : Fin q→ℕ) (z : Fin p→Fin 3→ℕ) : BandVar q p → ℤ
  | .inl k => layoutVal x r k
  | .inr (e,k) => z e k

def AndGuards {ι : Type*} (u : ι→ℤ) (a : List (Guard ι)) : Prop :=
  ∀ g ∈ a, Guard.holds u g

private theorem empty_guards {ι : Type*} (u : ι→ℤ) :
    (∀ g ∈ ([] : List (Guard ι)), Guard.holds u g) ↔ True := by simp

def OrGuards {ι : Type*} (u : ι→ℤ) (a : List (List (Guard ι))) : Prop :=
  ∃ g ∈ a, AndGuards u g

theorem orGuards_append {ι : Type*} (v : ι→ℤ) (a b : List (List (Guard ι))) :
    OrGuards v (a++b) ↔ OrGuards v a ∨ OrGuards v b := by
  unfold OrGuards
  constructor
  · rintro ⟨g,M,H⟩
    rcases List.mem_append.mp M with M|M
    · exact Or.inl ⟨g,M,H⟩
    · exact Or.inr ⟨g,M,H⟩
  · rintro (⟨g,M,H⟩|⟨g,M,H⟩)
    · exact ⟨g,List.mem_append_left _ M,H⟩
    · exact ⟨g,List.mem_append_right _ M,H⟩

def markOptions (tag : Fin q → Tag h c) (i : Fin q) (a : Fin h) :
    List (List (Guard (BandVar q p))) :=
  (routes G (tag i) a).map fun R => [(R.linear (gx i),gr i)]

theorem markOptions_exact {tag : Fin q→Tag h c} {x r : Fin q→ℕ}
    (V : coordsValid G tag x) (z : Fin p→Fin 3→ℕ) (i : Fin q) (a : Fin h) :
    OrGuards (bandVal x r z) (markOptions G tag i a) ↔
      ∃ R ∈ routes G (tag i) a, R.eval (x i) ≤ r i := by
  simp only [OrGuards,markOptions,List.mem_map]
  constructor
  · rintro ⟨_,⟨R,M,rfl⟩,B⟩
    refine ⟨R,M,?_⟩
    have E := B _ (List.mem_singleton_self _)
    unfold Guard.holds at E
    rw [route_linear_eval] at E
    change R.intEval (x i) ≤ (r i : ℤ) at E
    rw [route_z G (tag i) a (x i) (V i) R M] at E
    exact_mod_cast E
  · rintro ⟨R,M,K⟩
    refine ⟨_,⟨R,M,rfl⟩,?_⟩
    intro g E
    obtain rfl := List.mem_singleton.mp E
    unfold Guard.holds
    rw [route_linear_eval]
    change R.intEval (x i) ≤ (r i : ℤ)
    rw [route_z G (tag i) a (x i) (V i) R M]
    exact_mod_cast K

def directFront (e : Fin c) (side : Bool) (i : Fin q) : Linear (BandVar q p) :=
  if side then .sub (.lit (G.len e)) (gx i) else gx i

def sideOptions (tag : Fin q → Tag h c) (i : Fin q) (e : Fin c) (side : Bool)
    (j : Fin p) (k : Fin 3) : List (List (Guard (BandVar q p))) :=
  let w := ga (q:=q) j k
  let bound := (w,Linear.lit (G.len e-1 : ℕ))
  ((routes G (tag i) (G.endMark e side)).map fun R =>
    [bound,(.add (R.linear (gx i)) w,gr i)]) ++
  if tag i=.inr e then
    let f := directFront G e side i
    [[bound,(f,gr i),(w,.add f (gr i))]]
  else []

theorem directFront_exact {tag : Fin q→Tag h c} {x r : Fin q→ℕ}
    (V : coordsValid G tag x) (z : Fin p→Fin 3→ℕ)
    (i : Fin q) (e : Fin c) (B : tag i = .inr e) (side : Bool) :
    (directFront G e side i).eval (bandVal x r z) =
      ((frontExpr G e side (.var (i,false))).eval (layoutVal x r) : ℤ) := by
  cases side with
  | false => rfl
  | true =>
    change (G.len e : ℤ) - (x i : ℤ) = ((G.len e-x i : ℕ) : ℤ)
    rw [Nat.cast_sub (V i e B).le]

theorem sideOptions_exact {tag : Fin q→Tag h c} {x r : Fin q→ℕ}
    (V : coordsValid G tag x) (z : Fin p→Fin 3→ℕ)
    (i : Fin q) (e : Fin c) (side : Bool) (j : Fin p) (k : Fin 3) :
    OrGuards (bandVal x r z) (sideOptions G tag i e side j k) ↔
      OneSide G ⟨tag i,.var (i,false),.var (i,true)⟩ (layoutVal x r) e side (z j k) := by
  have evalR (R : OfferRoute) (M : R ∈ routes G (tag i) (G.endMark e side)) :
      Guard.holds (bandVal x r z) (.add (R.linear (gx i)) (ga j k),gr i) ↔
        R.eval (x i) + z j k ≤ r i := by
    simp only [Guard.holds,Linear.eval,route_linear_eval]
    change R.intEval (x i) + (z j k : ℤ) ≤ (r i : ℤ) ↔ _
    rw [route_z G (tag i) _ (x i) (V i) R M]
    exact_mod_cast Iff.rfl
  have evalB : Guard.holds (bandVal x r z) (ga j k,.lit (G.len e-1 : ℕ)) ↔
      z j k ≤ G.len e-1 := by
    change (z j k : ℤ) ≤ ((G.len e-1 : ℕ) : ℤ) ↔ _
    exact_mod_cast Iff.rfl
  have evalD (B : tag i = .inr e) :
      AndGuards (bandVal x r z) [(ga j k,.lit (G.len e-1 : ℕ)),
       (directFront G e side i,gr i),(ga j k,.add (directFront G e side i) (gr i))] ↔
      z j k ≤ G.len e-1 ∧ (frontExpr G e side (.var (i,false))).eval (layoutVal x r) ≤ r i ∧
        z j k ≤ (frontExpr G e side (.var (i,false))).eval (layoutVal x r)+r i := by
    have X := directFront_exact G (r:=r) V z i e B side
    simp only [AndGuards,List.forall_mem_cons,evalB,empty_guards,and_true]
    simp only [Guard.holds,Linear.eval,X]
    let f := (frontExpr G e side (.var (i,false))).eval (layoutVal x r)
    change (z j k ≤ G.len e-1 ∧ (f : ℤ) ≤ (r i : ℤ) ∧ (z j k : ℤ) ≤ (f : ℤ)+(r i : ℤ)) ↔ _
    exact_mod_cast Iff.rfl
  rw [sideOptions,orGuards_append]
  unfold OrGuards
  simp only [List.mem_map]
  change (_ ∨ _) ↔ z j k ≤ G.len e-1 ∧
      ((∃ R ∈ routes G (tag i) (G.endMark e side), R.eval (x i)+z j k ≤ r i) ∨
       (tag i=.inr e ∧ _))
  constructor
  · rintro (⟨_,⟨R,M,rfl⟩,H⟩ | ⟨a,M,H⟩)
    · simp only [AndGuards,List.forall_mem_cons,empty_guards,and_true,
        evalB,evalR R M] at H
      exact ⟨H.1,Or.inl ⟨R,M,H.2⟩⟩
    · split at M
      next B =>
        obtain rfl := List.mem_singleton.mp M
        have A := (evalD B).mp H
        exact ⟨A.1,Or.inr ⟨B,A.2⟩⟩
      next => simp at M
  · rintro ⟨W,(⟨R,M,H⟩|⟨B,H⟩)⟩
    · refine Or.inl ⟨_,⟨R,M,rfl⟩,?_⟩
      simp only [AndGuards,List.forall_mem_cons,empty_guards,and_true,
        evalB,evalR R M]
      exact ⟨W,H⟩
    · exact Or.inr ⟨_,by simp [B],(evalD B).mpr ⟨W,H⟩⟩

theorem sideOptions_count (tag : Fin q → Tag h c) (i : Fin q) (e : Fin c)
    (side : Bool) (j : Fin p) (k : Fin 3) :
    (sideOptions G tag i e side j k).length ≤ 3 := by
  have V := routes_count G (tag i) (G.endMark e side)
  unfold sideOptions
  split <;> simp <;> omega

def sideMenu (tag : Fin q→Tag h c) (e : Fin c) (side : Bool) (j : Fin p) (k : Fin 3) :
    List (List (Guard (BandVar q p))) :=
  [( [(ga j k,.lit 0)] )] ++ (List.finRange q).flatMap fun i => sideOptions G tag i e side j k

theorem sideMenu_exact {tag : Fin q→Tag h c} {x r : Fin q→ℕ}
    (V : coordsValid G tag x) (z : Fin p→Fin 3→ℕ) (e : Fin c)
    (side : Bool) (j : Fin p) (k : Fin 3) :
    OrGuards (bandVal x r z) (sideMenu G tag e side j k) ↔
      z j k=0 ∨ ∃ b∈layout tag, OneSide G b (layoutVal x r) e side (z j k) := by
  have zero : Guard.holds (bandVal x r z) (ga j k,Linear.lit 0) ↔ z j k=0 := by
    change (z j k : ℤ) ≤ 0 ↔ _
    omega
  unfold OrGuards
  simp only [sideMenu,List.singleton_append,List.mem_cons,List.mem_flatMap,List.mem_finRange,
    true_and,layout,List.mem_ofFn]
  constructor
  · rintro ⟨g,(rfl|⟨i,M⟩),J⟩
    · exact Or.inl (zero.mp (J _ (List.mem_singleton_self _)))
    · exact Or.inr ⟨_,⟨i,rfl⟩,(sideOptions_exact G V z i e side j k).mp ⟨g,M,J⟩⟩
  · rintro (Z|⟨_,⟨i,rfl⟩,Q⟩)
    · refine ⟨_,Or.inl rfl,?_⟩
      intro g E
      obtain rfl := List.mem_singleton.mp E
      exact zero.mpr Z
    · obtain ⟨g,M,J⟩ := (sideOptions_exact G V z i e side j k).mpr Q
      exact ⟨g,Or.inr ⟨i,M⟩,J⟩

#print axioms markOptions_exact
#print axioms sideOptions_exact
#print axioms sideOptions_count
#print axioms sideMenu_exact
end BurningVerified.Symbolic
