import ReplayCore

namespace BurningVerified.Corridors
universe u v
variable {M : Type u} {C : Type v} (G : Corridors M C)

inductive Restricted (es : List C) (S : M → Prop) : M → M → Nat → Prop
  | nil (a : M) : Restricted es S a a 0
  | fwd (e : C) : e∈es → Restricted es S (G.left e) (G.right e) (G.len e)
  | bwd (e : C) : e∈es → Restricted es S (G.right e) (G.left e) (G.len e)
  | join {a k b : M} {l r : Nat} : S k →
      Restricted es S a k l → Restricted es S k b r → Restricted es S a b (l+r)

theorem restricted_mono {es : List C} {S U : M → Prop} (H : ∀ k, S k → U k)
    {a b : M} {d : Nat} (W : G.Restricted es S a b d) : G.Restricted es U a b d := by
  induction W with
  | nil a => exact .nil a
  | fwd e E => exact .fwd e E
  | bwd e E => exact .bwd e E
  | join K _ _ L R => exact .join (H _ K) L R

def SplitAt (es : List C) (S : M → Prop) (k a b : M) (d : Nat) : Prop :=
  (∃ x≤d, G.Restricted es S a b x) ∨
  ∃ x y, x+y≤d ∧ G.Restricted es S a k x ∧ G.Restricted es S k b y

theorem splitAt {es : List C} {S : M → Prop} {k a b : M} {d : Nat}
    (W : G.Restricted es (fun x => S x ∨ x=k) a b d) : G.SplitAt es S k a b d := by
  induction W with
  | nil a => exact Or.inl ⟨0,le_rfl,.nil a⟩
  | fwd e E => exact Or.inl ⟨_,le_rfl,.fwd e E⟩
  | bwd e E => exact Or.inl ⟨_,le_rfl,.bwd e E⟩
  | @join a mid b l r H _ _ L R =>
    unfold SplitAt at *
    rcases H with H|equal
    · rcases L with ⟨x,X,A⟩ | ⟨x,y,X,A,B⟩ <;>
        rcases R with ⟨z,Z,C⟩ | ⟨z,w,Z,C,D⟩
      · exact Or.inl ⟨x+z,by omega,.join H A C⟩
      · exact Or.inr ⟨x+z,w,by omega,.join H A C,D⟩
      · exact Or.inr ⟨x,y+z,by omega,A,.join H B C⟩
      · exact Or.inr ⟨x,w,by omega,A,D⟩
    · subst mid
      obtain ⟨x,X,A⟩ : ∃ x≤l, G.Restricted es S a k x := by
        rcases L with ⟨x,X,A⟩ | ⟨x,y,X,A,B⟩
        · exact ⟨x,X,A⟩
        · exact ⟨x,by omega,A⟩
      obtain ⟨y,Y,B⟩ : ∃ y≤r, G.Restricted es S k b y := by
        rcases R with ⟨y,Y,B⟩ | ⟨x,y,Y,A,B⟩
        · exact ⟨y,Y,B⟩
        · exact ⟨y,by omega,B⟩
      exact Or.inr ⟨x,y,by omega,A,B⟩

theorem better_origin {A : Type u} (key : A → Nat) {l r : Option A} {p : A}
    (H : better key l r=some p) : l=some p ∨ r=some p := by
  cases l <;> cases r <;> simp [better] at H ⊢
  · exact H
  · exact H
  · split at H
    · exact Or.inl (Option.some.inj H)
    · exact Or.inr (Option.some.inj H)

def AtMost {A : Type u} (key : A → Nat) (x : Option A) (d : Nat) : Prop :=
  ∃ p, x=some p ∧ key p≤d

theorem better_left {A : Type u} (key : A → Nat) {l r : Option A} {d : Nat}
    (H : AtMost key l d) : AtMost key (better key l r) d := by
  obtain ⟨a,rfl,A⟩ := H
  cases r with
  | none => exact ⟨a,rfl,A⟩
  | some b =>
    by_cases H : key a≤key b
    · exact ⟨a,by simp [better,H],A⟩
    · exact ⟨b,by simp [better,H],by omega⟩

theorem better_right {A : Type u} (key : A → Nat) {l r : Option A} {d : Nat}
    (H : AtMost key r d) : AtMost key (better key l r) d := by
  obtain ⟨b,rfl,B⟩ := H
  cases l with
  | none => exact ⟨b,rfl,B⟩
  | some a =>
    by_cases H : key a≤key b
    · exact ⟨a,by simp [better,H],by omega⟩
    · exact ⟨b,by simp [better,H],B⟩

@[simp] theorem oneRoute_fwd [DecidableEq M] (e : C) :
    AtMost Route.len (G.oneRoute (G.left e) (G.right e) e) (G.len e) := by
  unfold oneRoute
  rw [dif_pos ⟨rfl,rfl⟩]
  exact ⟨_,rfl,le_rfl⟩

@[simp] theorem oneRoute_bwd [DecidableEq M] (e : C) :
    AtMost Route.len (G.oneRoute (G.right e) (G.left e) e) (G.len e) := by
  unfold oneRoute
  split
  · exact ⟨_,rfl,le_rfl⟩
  · rw [dif_pos ⟨rfl,rfl⟩]
    exact ⟨_,rfl,le_rfl⟩

theorem oneRoute_sound [DecidableEq M] {es : List C} {a b : M} {e : C}
    {p : G.Route a b} (E : e∈es) (H : G.oneRoute a b e=some p) :
    G.Restricted es (fun _ => False) a b p.len := by
  unfold oneRoute at H
  split at H
  · rename_i Q
    cases H
    change G.Restricted es (fun _ => False) a b (G.len e)
    rw [← Q.1,← Q.2]
    exact .fwd e E
  · split at H
    · rename_i Q
      cases H
      change G.Restricted es (fun _ => False) a b (G.len e)
      rw [← Q.1,← Q.2]
      exact .bwd e E
    · contradiction

abbrev reduceEdges [DecidableEq M] (a b : M) (es : List C) (initial : Option (G.Route a b)) :=
    es.foldl (fun best e => better Route.len best (G.oneRoute a b e)) initial

theorem reduce_keep [DecidableEq M] {a b : M} (es : List C)
    {t : Option (G.Route a b)} {d : Nat} (H : AtMost Route.len t d) :
    AtMost Route.len (G.reduceEdges a b es t) d := by
  induction es generalizing t with
  | nil => exact H
  | cons e es ih =>
    exact ih (better_left _ H)

theorem reduce_edge [DecidableEq M] {a b : M} (es : List C)
    {e : C} (E : e∈es) {d : Nat} (H : AtMost Route.len (G.oneRoute a b e) d)
    (t : Option (G.Route a b)) : AtMost Route.len (G.reduceEdges a b es t) d := by
  induction es generalizing t with
  | nil => simp at E
  | cons u es ih =>
    rw [List.mem_cons] at E
    rcases E with rfl | E
    · exact G.reduce_keep es (better_right _ H)
    · exact ih E _

theorem reduce_sound [DecidableEq M] {a b : M} (es all : List C)
    (sub : ∀ e∈es, e∈all) (t : Option (G.Route a b))
    (init : ∀ p, t=some p → G.Restricted all (fun _ => False) a b p.len)
    {p : G.Route a b} (P : G.reduceEdges a b es t=some p) :
    G.Restricted all (fun _ => False) a b p.len := by
  induction es generalizing t with
  | nil => exact init p P
  | cons e es ih =>
    apply ih (fun e E => sub e (List.mem_cons_of_mem _ E)) _ _ P
    intro p H
    rcases better_origin _ H with H|H
    · exact init p H
    · exact G.oneRoute_sound (sub e (by simp)) H

structure Optimal (es : List C) (S : M → Prop) (T : G.Table) : Prop where
  sound : ∀ a b (p : G.Route a b), T a b=some p → G.Restricted es S a b p.len
  minimal : ∀ a b d, G.Restricted es S a b d → AtMost Route.len (T a b) d

theorem direct_optimal [DecidableEq M] (es : List C) :
    G.Optimal es (fun _ => False) (G.direct es) := by
  constructor
  · intro a b p H
    unfold direct at H
    split at H
    · rename_i E
      subst b
      cases H
      exact .nil _
    · exact G.reduce_sound es es (fun _ H => H) none (by simp) H
  · intro a b d W
    unfold direct
    split
    · exact ⟨_,rfl,Nat.zero_le _⟩
    · rename_i E
      cases W with
      | nil => exact (E rfl).elim
      | fwd e H => exact G.reduce_edge es H (G.oneRoute_fwd e) none
      | bwd e H => exact G.reduce_edge es H (G.oneRoute_bwd e) none
      | join H => exact H.elim

theorem extend_optimal {es : List C} {S : M → Prop} {T : G.Table}
    (O : G.Optimal es S T) (k : M) :
    G.Optimal es (fun x => S x ∨ x=k) (G.extendTable T k) := by
  constructor
  · intro a b p H
    unfold extendTable at H
    rcases better_origin _ H with old|new
    · exact G.restricted_mono (fun _ H => Or.inl H) (O.sound a b p old)
    · cases L : T a k with
      | none => simp [L] at new
      | some l =>
        cases R : T k b with
        | none => simp [L,R] at new
        | some r =>
          simp [L,R] at new
          subst p
          exact .join (Or.inr rfl)
            (G.restricted_mono (fun _ H => Or.inl H) (O.sound a k l L))
            (G.restricted_mono (fun _ H => Or.inl H) (O.sound k b r R))
  · intro a b d W
    unfold extendTable
    rcases G.splitAt W with ⟨x,X,W⟩ | ⟨x,y,X,L,R⟩
    · obtain ⟨p,P,Q⟩ := O.minimal a b x W
      exact better_left _ ⟨p,P,Q.trans X⟩
    · obtain ⟨l,A,J⟩ := O.minimal a k x L
      obtain ⟨r,B,K⟩ := O.minimal k b y R
      exact better_right _ ⟨l.join r,by simp [A,B],by change l.len+r.len≤d; omega⟩

theorem fold_optimal {es : List C} {S : M → Prop} {T : G.Table}
    (O : G.Optimal es S T) (marks : List M) :
    G.Optimal es (fun x => S x ∨ x∈marks)
      (marks.foldl (fun T mid => G.extendTable T mid) T) := by
  induction marks generalizing T S with
  | nil => simpa using O
  | cons a rest ih =>
    have H := ih (G.extend_optimal O a)
    simpa only [List.foldl_cons,List.mem_cons,or_assoc] using H

theorem routeTable_optimal [DecidableEq M] (marks : List M) (es : List C) :
    G.Optimal es (fun x => x∈marks) (G.routeTable marks es) := by
  simpa [routeTable] using G.fold_optimal (G.direct_optimal es) marks

theorem cached_agrees {h : Nat} (G : Corridors (Fin h) C) (es : List C) :
    G.lookupCache (G.cachedData es) = G.routeTable (List.finRange h) es := by
  have fold (L : List (Fin h)) (init : G.Cached) :
      G.lookupCache (L.foldl (fun rows mid =>
        G.makeCache (G.extendTable (G.lookupCache rows) mid)) init) =
      L.foldl (fun T mid => G.extendTable T mid) (G.lookupCache init) := by
    induction L generalizing init with
    | nil => rfl
    | cons a rest ih => simp only [List.foldl_cons,ih,G.memoTable_exact]
  simp only [cachedData,routeTable,fold,G.memoTable_exact]

#print axioms splitAt
#print axioms routeTable_optimal
#print axioms cached_agrees
end BurningVerified.Corridors
