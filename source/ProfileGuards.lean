import MinimumPolicy

namespace BurningVerified.CapacityList

def Policy.atIndex {p} (P : Policy p) : ℕ → ℕ → ℕ
  | Q,0 => Q
  | Q,i+1 => P.atIndex (P.next Q) i

def Policy.headCaps {p} (P : Policy p) : ℕ → ℕ → List ℕ
  | _,0 => []
  | Q,k+1 => P.cap Q :: P.headCaps (P.next Q) k

theorem Policy.headCaps_length {p} (P : Policy p) (Q k : ℕ) :
    (P.headCaps Q k).length=k := by
  induction k generalizing Q <;> simp [Policy.headCaps, *]

/-- The three exact ways a schedule can begin. -/
inductive Profile {p} (P : Policy p) : ℕ → List ℕ → ℕ → Prop
  | empty (Q) : Profile P Q [] 0
  | stop {Q d ds} (large : P.cut Q ≤ d) : Profile P Q (d::ds) 0
  | take {Q d ds k} (small : d < P.cut Q) (rest : Profile P (P.next Q) ds k) :
      Profile P Q (d::ds) (k+1)

theorem profile_exists {p} (P : Policy p) (Q : ℕ) (ds : List ℕ) :
    Profile P Q ds (P.schedule Q ds).length := by
  induction ds generalizing Q with
  | nil => exact Profile.empty Q
  | cons d ds ih =>
    by_cases h : d < P.cut Q
    · simpa only [Policy.schedule.eq_2,if_pos h,List.length_cons] using Profile.take h (ih (P.next Q))
    · simpa only [Policy.schedule.eq_2,if_neg h,List.length_nil] using
        (Profile.stop (ds:=ds) (Nat.le_of_not_gt h))

theorem Profile.schedule_eq {p} {P : Policy p} {Q ds k} (H : Profile P Q ds k) :
    P.schedule Q ds = P.headCaps Q k := by
  induction H with
  | empty => rfl
  | stop h => simp [Policy.schedule,Policy.headCaps,Nat.not_lt_of_ge h]
  | take h _ ih => simp [Policy.schedule,Policy.headCaps,h,ih]

/-- With a proposed split point, the slot counts are constants. These
    guards only compare numeric demands to precomputed thresholds. -/
def ProfileTests {p} (P : Policy p) (Q : ℕ) (ds : List ℕ) (k : ℕ) : Prop :=
  k ≤ ds.length ∧
  (∀ i < k, ∀ d, ds[i]? = some d → d < P.cut (P.atIndex Q i)) ∧
  (∀ d, ds[k]? = some d → P.cut (P.atIndex Q k) ≤ d)

theorem profile_tests_iff {p} (P : Policy p) (Q : ℕ) (ds : List ℕ) (k : ℕ) :
    Profile P Q ds k ↔ ProfileTests P Q ds k := by
  induction ds generalizing Q k with
  | nil =>
    constructor
    · intro h; cases h; simp [ProfileTests]
    · rintro ⟨h,_,_⟩
      have e : k=0 := by simpa using h
      subst k
      exact Profile.empty Q
  | cons d ds ih =>
    cases k with
    | zero =>
      constructor
      · intro H
        cases H with
        | stop H => simp [ProfileTests,Policy.atIndex,H]
      · rintro ⟨_,_,B⟩
        exact Profile.stop (B d rfl)
    | succ k =>
      constructor
      · intro H
        cases H with
        | take h later =>
          obtain ⟨a,b,c⟩ := (ih _ _).mp later
          refine ⟨by simpa using a,?_,?_⟩
          · intro i hi x ex
            cases i with
            | zero =>
              have e : d=x := Option.some.inj ex
              subst x
              exact h
            | succ i =>
              exact b i (by omega) x ex
          · exact c
      · rintro ⟨A,B,C⟩
        have h := B 0 (by omega) d rfl
        apply Profile.take h
        apply (ih _ _).mpr
        refine ⟨by simpa using A,?_,C⟩
        intro i hi x hx
        exact B (i+1) (by omega) x hx

theorem schedule_iff_guards {p} (P : Policy p) (Q : ℕ) (ds : List ℕ) (k : ℕ) :
    P.schedule Q ds = P.headCaps Q k ↔ ProfileTests P Q ds k := by
  constructor
  · intro h
    have e : (P.schedule Q ds).length=k := by rw [h,Policy.headCaps_length]
    exact (profile_tests_iff P Q ds k).mp (e ▸ profile_exists P Q ds)
  · intro h
    exact ((profile_tests_iff P Q ds k).mpr h).schedule_eq

#print axioms schedule_iff_guards
end BurningVerified.CapacityList
