import ShortestRoutes

namespace BurningVerified.Corridors
universe u v
variable {M : Type u} {C : Type v} (G : Corridors M C)

def cup {A : Type u} (k : A → Nat) (N : Nat) : Option A → Nat
  | none => N
  | some p => min N (k p)

theorem cup_upper {A : Type u} (k : A → Nat) (N : Nat) (v : Option A) :
    cup k N v ≤N := by cases v <;> simp [cup]

theorem cup_atMost {A : Type u} {k : A → Nat} {N d : Nat} {v : Option A}
    (H : cup k N v≤d) (D : d<N) : AtMost k v d := by
  cases v with
  | none => simp [cup] at H; omega
  | some p =>
    simp only [cup] at H
    exact ⟨p,rfl,by omega⟩

theorem cup_better {A : Type u} (key : A → Nat) (N : Nat) (a b : Option A) :
    cup key N (better key a b)= min (cup key N a) (cup key N b) := by
  cases a with
  | none => cases b <;> simp [better,cup]
  | some p =>
    cases b with
    | none => simp [better,cup]
    | some q =>
      by_cases H : key p≤key q
      · simp only [better,if_pos H,cup]
        omega
      · simp only [better,if_neg H,cup]
        omega

def capMarker (T : G.Table) (target : M) (N : Nat) (a : M) : Nat :=
  cup Route.len N (T a target)

theorem capBound (T : G.Table) (b : M) (N : Nat) (a : M) :
    G.capMarker T b N a≤N := cup_upper _ _ _

theorem capZero {es : List C} {T : G.Table} (O : G.Optimal es (fun _ => True) T)
    (b : M) (N : Nat) : G.capMarker T b N b=0 := by
  obtain ⟨p,P,Q⟩ := O.minimal b b 0 (.nil b)
  simp [capMarker,cup,P,show p.len=0 by omega]

theorem capTriangle {es : List C} {T : G.Table} (O : G.Optimal es (fun _ => True) T)
    {a b : M} {d : Nat} (H : G.Restricted es (fun _ => True) a b d) (z : M) (N : Nat) :
    G.capMarker T z N a ≤ d + G.capMarker T z N b := by
  have U := G.capBound T z N a
  cases B : T b z with
  | none =>
    have Q : G.capMarker T z N b=N := by simp [capMarker,cup,B]
    rw [Q]
    omega
  | some p =>
    have W := O.sound b z p B
    obtain ⟨v,V,L⟩ := O.minimal a z (d+p.len) (.join trivial H W)
    simp only [capMarker,cup,B,V]
    omega

def pointValue (T : G.Table) (target : M) (N : Nat) (e : C) (x : Nat) : Nat :=
  min N (min (G.capMarker T target N (G.left e)+x)
              (G.capMarker T target N (G.right e)+(G.len e-x)))

def potential (T : G.Table) (target : M) (N : Nat) : G.Vertex → Nat
  | .inl a => G.capMarker T target N a
  | .inr ⟨e,x⟩ => G.pointValue T target N e (x.val+1)

theorem potential_site {es : List C} (all : ∀ e : C,e∈es) {T : G.Table}
    (O : G.Optimal es (fun _ => True) T) (target : M) (N : Nat)
    (e : C) (x : Nat) (H : x≤G.len e) :
    G.potential T target N (G.site e x)=G.pointValue T target N e x := by
  by_cases A : x=0
  · subst x
    have X := G.capTriangle O (.fwd e (all e)) target N
    have U := G.capBound T target N (G.left e)
    simp only [site_zero,potential,pointValue,Nat.add_zero,Nat.sub_zero]
    omega
  by_cases B : x=G.len e
  · subst x
    have X := G.capTriangle O (.bwd e (all e)) target N
    have U := G.capBound T target N (G.right e)
    simp only [site_end,potential,pointValue,Nat.sub_self,Nat.add_zero]
    omega
  · have X : x<G.len e := by omega
    simp only [site,dif_neg A,dif_pos X,potential]
    have K : x-1+1=x := by omega
    rw [K]

theorem pointValue_step (T : G.Table) (target : M) (N : Nat) (e : C) (x : Nat) :
    G.pointValue T target N e x ≤ G.pointValue T target N e (x+1)+1 ∧
    G.pointValue T target N e (x+1) ≤ G.pointValue T target N e x+1 := by
  unfold pointValue
  omega

theorem potential_edge {es : List C} (all : ∀ e : C,e∈es) {T : G.Table}
    (O : G.Optimal es (fun _ => True) T) (target : M) (N : Nat)
    {a b : G.Vertex} (H : G.Edge a b) :
    G.potential T target N a ≤ G.potential T target N b+1 := by
  cases H with
  | fwd e x L =>
    rw [G.potential_site all O target N e x (by omega),
        G.potential_site all O target N e (x+1) (by omega)]
    exact (G.pointValue_step T target N e x).1
  | bwd e x L =>
    rw [G.potential_site all O target N e (x+1) (by omega),
        G.potential_site all O target N e x (by omega)]
    exact (G.pointValue_step T target N e x).2

theorem potential_walk {es : List C} (all : ∀ e : C,e∈es) {T : G.Table}
    (O : G.Optimal es (fun _ => True) T) (target : M) (N : Nat)
    {a b : G.Vertex} {d : Nat} (H : Walk G.Edge a b d) :
    G.potential T target N a ≤ G.potential T target N b+d := by
  induction H with
  | nil => simp
  | step E W ih =>
    have X := G.potential_edge all O target N E
    omega

theorem cup_access {es : List C} (all : ∀ e : C,e∈es) {T : G.Table}
    (O : G.Optimal es (fun _ => True) T) (target : M) (N : Nat) (home : G.Home) :
    cup Access.cost N (home.access T target)=G.potential T target N home.loc := by
  cases home with
  | mark a =>
    cases E : T a target <;> simp [Home.access,Home.loc,potential,capMarker,cup,E]
  | inside e x X =>
    simp only [Home.loc,G.potential_site all O target N e x X.le]
    simp only [Home.access,pointValue]
    cases A : T (G.left e) target with
    | none =>
      cases B : T (G.right e) target <;> simp [capMarker,cup,A,B,better] <;> omega
    | some a =>
      cases B : T (G.right e) target with
      | none => simp [capMarker,cup,A,B,better]; omega
      | some b =>
        have E := cup_better Access.cost N
          (some (⟨x+a.len,ToMark.left e x X.le a.proof⟩ :
            Access G (G.site e x) target))
          (some (⟨G.len e-x+b.len,ToMark.right e x X.le b.proof⟩ :
            Access G (G.site e x) target))
        change cup Access.cost N
          (better Access.cost
            (some (⟨x+a.len,ToMark.left e x X.le a.proof⟩ :
              Access G (G.site e x) target))
            (some (⟨G.len e-x+b.len,ToMark.right e x X.le b.proof⟩ :
              Access G (G.site e x) target))) = _
        rw [E]
        simp [capMarker,cup,A,B]
        omega

/-- The table value equals the distance to the marker in unit edges, not
    merely the minimum among routes encoded by the corridor multigraph. -/
theorem shortest_access {es : List C} (all : ∀ e : C,e∈es) {T : G.Table}
    (O : G.Optimal es (fun _ => True) T) (home : G.Home) (target : M) (d : Nat) :
    Ball G.Edge d home.loc (.inl target) ↔ AtMost Access.cost (home.access T target) d := by
  constructor
  · rintro ⟨n,H,W⟩
    have P := G.potential_walk all O target (d+1) W
    change G.potential T target (d+1) home.loc ≤ G.capMarker T target (d+1) target+n at P
    rw [G.capZero O target (d+1),← G.cup_access all O target (d+1) home] at P
    exact cup_atMost (N:=d+1) (by omega) (by omega)
  · rintro ⟨p,E,H⟩
    exact ⟨p.cost,H,G.toMark_sound p.proof⟩

theorem fullCache_optimal {h c : Nat} (G : Corridors (Fin h) (Fin c)) :
    G.Optimal (List.finRange c) (fun _ => True) (G.lookupCache (G.cachedData (List.finRange c))) := by
  rw [G.cached_agrees]
  simpa using G.routeTable_optimal (List.finRange h) (List.finRange c)

theorem computed_shortest {h c : Nat} (G : Corridors (Fin h) (Fin c))
    (home : G.Home) (target : Fin h) (d : Nat) :
    Ball G.Edge d home.loc (.inl target) ↔
      AtMost Access.cost (home.access (G.lookupCache (G.cachedData (List.finRange c))) target) d :=
  G.shortest_access (by simp) G.fullCache_optimal home target d

theorem access_some_is_exact {h c : Nat} (G : Corridors (Fin h) (Fin c))
    (home : G.Home) (target : Fin h) (d : Nat)
    {p : G.Access home.loc target}
    (E : home.access (G.lookupCache (G.cachedData (List.finRange c))) target=some p) :
    Ball G.Edge d home.loc (.inl target) ↔ p.cost≤d := by
  rw [G.computed_shortest home target d,E]
  simp [AtMost]

theorem access_none_iff {h c : Nat} (G : Corridors (Fin h) (Fin c))
    (home : G.Home) (target : Fin h) :
    home.access (G.lookupCache (G.cachedData (List.finRange c))) target=none ↔
      ¬ ∃ d, Walk G.Edge home.loc (.inl target) d := by
  constructor
  · intro N H
    obtain ⟨d,W⟩ := H
    have P := (G.computed_shortest home target d).mp ⟨d,le_rfl,W⟩
    simp [AtMost,N] at P
  · intro N
    cases E : home.access (G.lookupCache (G.cachedData (List.finRange c))) target with
    | none => rfl
    | some p => exact (N ⟨p.cost,G.toMark_sound p.proof⟩).elim

#print axioms access_some_is_exact
#print axioms access_none_iff
#print axioms potential_walk
#print axioms computed_shortest
end BurningVerified.Corridors
