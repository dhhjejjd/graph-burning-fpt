import Mathlib.Data.ZMod.Basic

namespace BurningVerified

universe u
variable {V : Type u} {E : V → V → Prop}

inductive Walk (E : V → V → Prop) : V → V → Nat → Prop
  | nil (v : V) : Walk E v v 0
  | step {a b c : V} {n : Nat} : E a b → Walk E b c n → Walk E a c (n+1)

theorem Walk.join {a b c : V} {n k : Nat} (p : Walk E a b n) (q : Walk E b c k) :
    Walk E a c (n+k) := by
  induction p with
  | nil => simpa using q
  | step edge _ ih =>
    simpa [Nat.add_right_comm] using Walk.step edge (ih q)

theorem Walk.single {a b : V} (h : E a b) : Walk E a b 1 :=
  Walk.step h (Walk.nil b)

theorem Walk.reverse (sym : Symmetric E) {a b : V} {n : Nat}
    (w : Walk E a b n) : Walk E b a n := by
  induction w with
  | nil => exact Walk.nil _
  | step edge w ih => exact ih.join (Walk.single (sym edge))

def Ball (E : V → V → Prop) (r : Nat) (center target : V) : Prop :=
  ∃ n ≤ r, Walk E center target n

theorem Ball.self (E : V → V → Prop) (r : Nat) (v : V) : Ball E r v v :=
  ⟨0, Nat.zero_le _, Walk.nil _⟩

theorem Ball.mono {r s : Nat} {a b : V} (h : r≤s) (B : Ball E r a b) :
    Ball E s a b := by
  obtain ⟨n,N,W⟩ := B
  exact ⟨n,N.trans h,W⟩

theorem Ball.join {a b c : V} {r s : Nat} (A : Ball E r a b) (B : Ball E s b c) :
    Ball E (r+s) a c := by
  obtain ⟨n,N,P⟩ := A
  obtain ⟨j,J,Q⟩ := B
  exact ⟨n+j,Nat.add_le_add N J,P.join Q⟩

def Burned (E : V → V → Prop) (t : Nat) (history : List (Nat × V)) (v : V) : Prop :=
  ∃ c ∈ history, Ball E (t-c.1-1) c.2 v

/-- The new source is unburned at the start of its round. -/
inductive Legal (E : V → V → Prop) : Nat → List (Nat × V) → Prop
  | empty : Legal E 0 []
  | add {t : Nat} {history : List (Nat × V)} {v : V}
      (old : Legal E t history) (fresh : ¬Burned E t history v) :
      Legal E (t+1) ((t,v)::history)

theorem Legal.before {t : Nat} {h : List (Nat × V)} (L : Legal E t h) :
    ∀ c ∈ h, c.1<t := by
  induction L with
  | empty => simp
  | @add t h v L F ih =>
    intro c hc
    rw [List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · exact (ih c hc).trans t.lt_succ_self

theorem Burned.extend {t : Nat} {h : List (Nat × V)} {a : Nat × V} {v : V}
    (B : Burned E t h v) : Burned E t (a::h) v := by
  obtain ⟨c,C,H⟩ := B
  exact ⟨c,List.mem_cons_of_mem _ C,H⟩

theorem Burned.later {t u : Nat} {h : List (Nat × V)} {v : V}
    (T : t≤u) (B : Burned E t h v) : Burned E u h v := by
  obtain ⟨c,C,H⟩ := B
  exact ⟨c,C,H.mono (by omega)⟩

/-- Once the planned source is already burned, an earlier actual source
    covers everything its planned final ball would have covered. -/
theorem replaceAlreadyBurned {t m : Nat} {h : List (Nat × V)} {p z : V}
    (T : t<m) (L : Legal E t h) (B : Burned E t h p)
    (Q : Ball E (m-t-1) p z) : Burned E m h z := by
  obtain ⟨c,C,H⟩ := B
  have Lt := L.before c C
  exact ⟨c,C,(H.join Q).mono (by omega)⟩

/-- Full cover-to-ignition theorem on the same graph, no assumption that
    scheduled sources are pairwise compatible. Early finish is allowed. -/
theorem legal_of_cover {m : Nat} (plan : Nat → V)
    (covers : ∀ v, ∃ i<m, Ball E (m-i-1) (plan i) v) :
    ∃ t≤m, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  classical
  let Finished (t : Nat) := ∃ u≤t, ∃ h, Legal E u h ∧ ∀ v, Burned E u h v
  let Partial (t : Nat) := ∃ h, Legal E t h ∧
    ∀ i<t, ∀ v, Ball E (m-i-1) (plan i) v → Burned E m h v
  have loop : ∀ t≤m, Finished t ∨ Partial t := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Or.inr ⟨[],Legal.empty,by simp⟩
    | succ t ih =>
      intro htm
      have T : t<m := by omega
      rcases ih (by omega) with ⟨u,hu,h,H⟩ | ⟨h,L,I⟩
      · exact Or.inl ⟨u,by omega,h,H⟩
      by_cases stop : ∀ v, Burned E t h v
      · exact Or.inl ⟨t,by omega,h,L,stop⟩
      push Not at stop
      obtain ⟨c,C⟩ := stop
      by_cases done : Burned E t h (plan t)
      · refine Or.inr ⟨(t,c)::h,Legal.add L C,?_⟩
        intro j J v Q
        by_cases lt : j<t
        · exact (I j lt v Q).extend
        · have eq : j=t := by omega
          subst j
          exact (replaceAlreadyBurned T L done Q).extend
      · refine Or.inr ⟨(t,plan t)::h,Legal.add L done,?_⟩
        intro j J v Q
        by_cases lt : j<t
        · exact (I j lt v Q).extend
        · have eq : j=t := by omega
          subst j
          exact ⟨(t,plan t),by simp,Q⟩
  rcases loop m le_rfl with H | ⟨h,L,I⟩
  · exact H
  refine ⟨m,le_rfl,h,L,?_⟩
  intro v
  obtain ⟨i,Ii,A⟩ := covers v
  exact I i Ii v A

theorem Walk.dropLast {n : Nat} {a b : V} (W : Walk E a b (n+1)) :
    ∃ z, Walk E a z n ∧ E z b := by
  induction n generalizing a b with
  | zero =>
    cases W with
    | step edge w =>
      cases w
      exact ⟨a,Walk.nil a,edge⟩
  | succ n ih =>
    cases W with
    | step edge w =>
      obtain ⟨z,P,F⟩ := ih w
      exact ⟨z,Walk.step edge P,F⟩

theorem ball_zero {a b : V} : Ball E 0 a b ↔ a=b := by
  constructor
  · rintro ⟨n,N,W⟩
    have H : n=0 := by omega
    subst n
    cases W
    rfl
  · rintro rfl
    exact Ball.self _ _ _

theorem ball_next {r : Nat} {a b : V} :
    Ball E (r+1) a b ↔ Ball E r a b ∨ ∃ z, Ball E r a z ∧ E z b := by
  constructor
  · rintro ⟨n,N,W⟩
    by_cases H : n≤r
    · exact Or.inl ⟨n,H,W⟩
    have J : n=r+1 := by omega
    subst n
    obtain ⟨z,P,F⟩ := W.dropLast
    exact Or.inr ⟨z,⟨r,le_rfl,P⟩,F⟩
  · rintro (H | ⟨z,H,F⟩)
    · exact H.mono (by omega)
    · exact H.join ⟨1,le_rfl,Walk.single F⟩

/-- The distance-free model equals one adjacency wave plus the new ignition. -/
theorem round_spreads {t : Nat} {h : List (Nat × V)} {c v : V} (L : Legal E t h) :
    Burned E (t+1) ((t,c)::h) v ↔
      c=v ∨ Burned E t h v ∨ ∃ u, Burned E t h u ∧ E u v := by
  constructor
  · rintro ⟨z,Z,W⟩
    rw [List.mem_cons] at Z
    rcases Z with rfl | Z
    · exact Or.inl (ball_zero.mp (by simpa using W))
    have j := L.before z Z
    have Q : t+1-z.1-1=(t-z.1-1)+1 := by omega
    rw [Q,ball_next] at W
    rcases W with H | ⟨u,H,F⟩
    · exact Or.inr (Or.inl ⟨z,Z,H⟩)
    · exact Or.inr (Or.inr ⟨u,⟨z,Z,H⟩,F⟩)
  · rintro (rfl | H | ⟨u,H,F⟩)
    · exact ⟨(t,c),by simp,Ball.self _ _ _⟩
    · exact (H.later (by omega : t≤t+1)).extend
    · obtain ⟨z,Z,W⟩ := H
      have j := L.before z Z
      have Q : t+1-z.1-1=(t-z.1-1)+1 := by omega
      exact ⟨z,List.mem_cons_of_mem _ Z,Q ▸ W.join ⟨1,le_rfl,Walk.single F⟩⟩

theorem Legal.uniqueTime {t : Nat} {h : List (Nat × V)} (L : Legal E t h) :
    ∀ a ∈ h, ∀ b ∈ h, a.1=b.1 → a=b := by
  induction L with
  | empty => simp
  | @add t h v L F ih =>
    intro a A b B eq
    simp only [List.mem_cons] at A B
    rcases A with rfl | A <;> rcases B with rfl | B
    · rfl
    · have H := L.before b B
      simp at eq
      omega
    · have H := L.before a A
      simp at eq
      omega
    · exact ih a A b B eq

theorem cover_of_legal (default : V) {m t : Nat} {h : List (Nat × V)}
    (T : t≤m) (L : Legal E t h) (all : ∀ v, Burned E t h v) :
    ∃ plan : Nat → V, ∀ v, ∃ i<m, Ball E (m-i-1) (plan i) v := by
  classical
  let plan (i : Nat) : V :=
    if ex : ∃ v, (i,v)∈h then ex.choose else default
  refine ⟨plan,?_⟩
  intro v
  obtain ⟨c,C,H⟩ := all v
  have Ht := L.before c C
  have Ex : ∃ z, (c.1,z)∈h := ⟨c.2,by simpa using C⟩
  refine ⟨c.1,by omega,?_⟩
  have Eq : plan c.1=c.2 := by
    simp only [plan,dif_pos Ex]
    have U := L.uniqueTime (c.1,Ex.choose) Ex.choose_spec c C rfl
    exact congrArg Prod.snd U
  rw [Eq]
  exact H.mono (by omega)

theorem legal_iff_cover (default : V) (m : Nat) :
    (∃ t≤m, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v) ↔
      ∃ plan : Nat → V, ∀ v, ∃ i<m, Ball E (m-i-1) (plan i) v := by
  constructor
  · rintro ⟨t,T,h,L,H⟩
    exact cover_of_legal default T L H
  · rintro ⟨plan,H⟩
    exact legal_of_cover plan H

#print axioms round_spreads
#print axioms legal_iff_cover

#print axioms Walk.join
#print axioms legal_of_cover
end BurningVerified
