import FiniteBand
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Insert

namespace BurningBand

structure Partial {s : ℕ} (n : ℕ) (H : Finset ℕ) (F : Fin s → Finset ℕ) : Prop where
  usable : ∀ i r, r ∈ F i → r < n ∧ r ∉ H
  sep : ∀ i j, i ≠ j → Disjoint (F i) (F j)

abbrev Profile (s : ℕ) := Fin s → ℕ

instance (s) : DecidableEq (Profile s) := inferInstanceAs (DecidableEq (Fin s → ℕ))

def profile {s} (d : Profile s) (F : Fin s → Finset ℕ) : Profile s :=
  fun i => min (d i) (mass (F i))

def put {s} (d x : Profile s) (r : ℕ) (i : Fin s) : Profile s :=
  Function.update x i (min (d i) (x i + wt r))

def add {s} (F : Fin s → Finset ℕ) (r : ℕ) (i : Fin s) : Fin s → Finset ℕ :=
  Function.update F i (insert r (F i))

theorem Partial.skip {s n H} {F : Fin s → Finset ℕ} (A : Partial n H F) :
    Partial (n+1) H F :=
  ⟨fun i r R => ⟨Nat.lt_succ_of_lt (A.usable i r R).1, (A.usable i r R).2⟩, A.sep⟩

theorem Partial.add {s n H} {F : Fin s → Finset ℕ} (A : Partial n H F)
    (U : n ∉ H) (i : Fin s) : Partial (n+1) H (BurningBand.add F n i) := by
  have fresh (j) : n ∉ F j := fun J => (Nat.lt_irrefl n) (A.usable j n J).1
  refine ⟨?_,?_⟩
  · intro j r R
    by_cases E : j = i
    · subst j
      simp only [BurningBand.add, Function.update_self, Finset.mem_insert] at R
      rcases R with rfl | R
      · exact ⟨Nat.lt_succ_self _,U⟩
      · exact A.skip.usable i r R
    · exact A.skip.usable j r (by simpa [BurningBand.add,E] using R)
  · intro j k N
    by_cases J : j = i
    · subst j
      simp only [BurningBand.add, Function.update_self, Function.update_of_ne N.symm,
        Finset.disjoint_insert_left]
      exact ⟨fresh k,A.sep i k N⟩
    · by_cases K : k = i
      · subst k
        simp only [BurningBand.add, Function.update_of_ne J, Function.update_self,
          Finset.disjoint_insert_right]
        exact ⟨fresh j,A.sep j i N⟩
      · simpa [BurningBand.add,J,K] using A.sep j k N

theorem cost_add {s n H} {F : Fin s → Finset ℕ} (A : Partial n H F)
    (i : Fin s) : cost (add F n i) = cost F + wt n := by
  classical
  have fresh : n ∉ F i := fun J => (Nat.lt_irrefl n) (A.usable i n J).1
  have E (j : Fin s) : mass (add F n i j) = mass (F j) + if j=i then wt n else 0 := by
    by_cases J : j=i
    · subst j
      simp [add,mass,Finset.sum_insert fresh,Nat.add_comm]
    · simp [add,J]
  simp only [cost,E,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ J; simp [J]
  · simp

theorem profile_add {s n H} (d : Profile s) {F : Fin s → Finset ℕ}
    (A : Partial n H F) (i : Fin s) :
    profile d (add F n i) = put d (profile d F) n i := by
  have fresh : n ∉ F i := fun J => (Nat.lt_irrefl n) (A.usable i n J).1
  funext j
  by_cases J : j=i
  · subst j
    unfold put profile add
    rw [Function.update_self,Function.update_self, mass, Finset.sum_insert fresh]
    change min (d i) (wt n + mass (F i)) = min (d i) (min (d i) (mass (F i)) + wt n)
    omega
  · unfold put profile add
    rw [Function.update_of_ne J,Function.update_of_ne J]

theorem Partial.split {s n H} {F : Fin s → Finset ℕ} (A : Partial (n+1) H F) :
    Partial n H F ∨ ∃ G i, Partial n H G ∧ n ∉ H ∧ F = BurningBand.add G n i := by
  by_cases E : ∃ i, n ∈ F i
  · obtain ⟨i,I⟩ := E
    let G (j : Fin s) := (F j).erase n
    have N (j : Fin s) (J : j ≠ i) : n ∉ F j := fun M =>
      (Finset.disjoint_left.mp (A.sep j i J)) M I
    refine Or.inr ⟨G,i,⟨?_,?_⟩,(A.usable i n I).2,?_⟩
    · intro j r R
      have Q := Finset.mem_erase.mp R
      have U := A.usable j r Q.2
      exact ⟨by omega,U.2⟩
    · intro j k J
      exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) (A.sep j k J)
    · funext j
      by_cases J : j=i
      · subst j; simp [BurningBand.add,G,Finset.insert_erase I]
      · simp [BurningBand.add,J,G,Finset.erase_eq_of_notMem (N j J)]
  · refine Or.inl ⟨?_,A.sep⟩
    intro i r R
    have U := A.usable i r R
    have N : r ≠ n := fun X => E ⟨i,X ▸ R⟩
    exact ⟨by omega,U.2⟩

abbrev Row (s : ℕ) := Profile s × ℕ

def best : List ℕ → Option ℕ
  | [] => none
  | c :: cs => some (min c ((best cs).getD c))

theorem best_none_iff (cs : List ℕ) : best cs = none ↔ cs = [] := by
  cases cs <;> simp [best]

theorem best_member (cs : List ℕ) (c : ℕ) (E : best cs = some c) : c ∈ cs := by
  induction cs generalizing c with
  | nil => simp [best] at E
  | cons k ks ih =>
    cases H : best ks with
    | none => exact List.mem_cons.mpr (Or.inl (by simpa [best,H] using E.symm))
    | some j =>
      have M : c = min k j := by simpa [best,H] using E.symm
      rcases le_total k j with Q | Q
      · simp [M,Nat.min_eq_left Q]
      · simp [M,Nat.min_eq_right Q,ih j H]

theorem best_le (cs : List ℕ) (c a : ℕ) (E : best cs = some c) (M : a ∈ cs) : c ≤ a := by
  induction cs generalizing c with
  | nil => simp at M
  | cons k ks ih =>
    cases H : best ks with
    | none =>
      have K : ks=[] := (best_none_iff ks).mp H
      simpa [best,H,K,M] using (show c ≤ a by
        have C : k=c := by simpa [best,H] using E
        have A : a=k := by simpa [K] using M
        omega)
    | some j =>
      have Q : c = min k j := by simpa [best,H] using E.symm
      rcases List.mem_cons.mp M with rfl | M
      · exact Q.le.trans (Nat.min_le_left _ _)
      · exact Q.le.trans ((Nat.min_le_right _ _).trans (ih j H M))

def labels {s} (rs : List (Row s)) (x : Profile s) : List ℕ :=
  rs.filterMap fun (y,c) => if y=x then some c else none

theorem mem_labels {s} (rs : List (Row s)) (x : Profile s) (c : ℕ) :
    c ∈ labels rs x ↔ (x,c) ∈ rs := by
  simp only [labels,List.mem_filterMap]
  constructor
  · rintro ⟨⟨y,k⟩,M,E⟩
    by_cases Y : y=x
    · subst y; simp at E; simpa [E] using M
    · simp [Y] at E
  · intro M
    exact ⟨(x,c),M,by simp⟩

def prune {s} (rs : List (Row s)) : List (Row s) :=
  (rs.map Prod.fst).dedup.filterMap fun x =>
    (best (labels rs x)).map fun c => (x,c)

def Hit {s} (rs : List (Row s)) (x : Profile s) (budget : ℕ) : Prop :=
  ∃ c, (x,c) ∈ rs ∧ c ≤ budget

theorem prune_hit {s} (rs : List (Row s)) (x : Profile s) (budget : ℕ) :
    Hit (prune rs) x budget ↔ Hit rs x budget := by
  constructor
  · rintro ⟨c,M,L⟩
    obtain ⟨y,_,E⟩ := List.mem_filterMap.mp M
    cases B : best (labels rs y) with
    | none => simp [B] at E
    | some k =>
      simp only [B,Option.map_some,Option.some.injEq,Prod.mk.injEq] at E
      obtain ⟨rfl,rfl⟩ := E
      exact ⟨_,(mem_labels _ _ _).mp (best_member _ _ B),L⟩
  · rintro ⟨c,M,L⟩
    have X : x ∈ (rs.map Prod.fst).dedup := by
      exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(x,c),M,rfl⟩)
    have Y := (mem_labels rs x c).mpr M
    cases B : best (labels rs x) with
    | none =>
      have C := (best_none_iff _).mp B
      simp [C] at Y
    | some k =>
      exact ⟨k,List.mem_filterMap.mpr ⟨x,X,by simp [B]⟩,(best_le _ _ _ B Y).trans L⟩

def extend {s} (d : Profile s) (r : ℕ) (rs : List (Row s)) : List (Row s) :=
  rs ++ rs.flatMap (fun (x,c) => (List.finRange s).map fun i => (put d x r i,c+wt r))

def rows {s} (d : Profile s) (H : Finset ℕ) : ℕ → List (Row s)
  | 0 => [(fun _ => 0,0)]
  | r+1 =>
    let rs := rows d H r
    if r ∈ H then rs else prune (extend d r rs)

theorem extend_hit {s} (d : Profile s) (r : ℕ) (rs : List (Row s)) (x : Profile s)
    (b : ℕ) :
    Hit (extend d r rs) x b ↔ Hit rs x b ∨
      ∃ y c i, (y,c) ∈ rs ∧ put d y r i = x ∧ c + wt r ≤ b := by
  constructor
  · rintro ⟨c,M,L⟩
    rcases List.mem_append.mp M with M | M
    · exact Or.inl ⟨c,M,L⟩
    · obtain ⟨⟨y,k⟩,Y,J⟩ := List.mem_flatMap.mp M
      obtain ⟨i,_,E⟩ := List.mem_map.mp J
      simp only [Prod.mk.injEq] at E
      exact Or.inr ⟨y,k,i,Y,E.1,E.2 ▸ L⟩
  · rintro (⟨c,M,L⟩|⟨y,c,i,M,E,L⟩)
    · exact ⟨c,List.mem_append_left _ M,L⟩
    · refine ⟨c+wt r,List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(y,c),M,List.mem_map.mpr ⟨i,List.mem_finRange i,?_⟩⟩),L⟩
      simp [E]

theorem rows_hit {s} (d : Profile s) (H : Finset ℕ) (n : ℕ)
    (x : Profile s) (budget : ℕ) :
    Hit (rows d H n) x budget ↔
      ∃ F, Partial n H F ∧ profile d F = x ∧ cost F ≤ budget := by
  induction n generalizing x budget with
  | zero =>
    constructor
    · rintro ⟨c,M,_⟩
      simp only [rows,List.mem_singleton,Prod.mk.injEq] at M
      obtain ⟨E,_⟩ := M
      refine ⟨fun _ => ∅,⟨by simp,by simp⟩,?_,by simp [cost,mass]⟩
      rw [E]
      funext i
      simp [profile,mass]
    · rintro ⟨F,A,E,_⟩
      have U (i) : F i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r R =>
        (Nat.not_lt_zero r) (A.usable i r R).1
      have X : x = fun _ => 0 := by rw [←E]; funext i; simp [profile,U,mass]
      exact ⟨0,by simp [rows,X],Nat.zero_le _⟩
  | succ n ih =>
    by_cases U : n ∈ H
    · rw [rows, if_pos U,ih]
      constructor
      · rintro ⟨F,A,E,L⟩
        exact ⟨F,A.skip,E,L⟩
      · rintro ⟨F,A,E,L⟩
        rcases A.split with J | ⟨_,_,_,J,_⟩
        · exact ⟨F,J,E,L⟩
        · exact (J U).elim
    · rw [rows,if_neg U,prune_hit,extend_hit,ih]
      constructor
      · rintro (⟨F,A,E,L⟩|⟨y,c,i,Y,E,L⟩)
        · exact ⟨F,A.skip,E,L⟩
        · obtain ⟨F,A,J,K⟩ := (ih y c).mp ⟨c,Y,le_rfl⟩
          exact ⟨add F n i,A.add U i,by rw [profile_add _ A,J,E],
            by rw [cost_add A]; omega⟩
      · rintro ⟨F,A,E,L⟩
        rcases A.split with J | ⟨G,i,J,_,rfl⟩
        · exact Or.inl ⟨F,J,E,L⟩
        · obtain ⟨c,C,N⟩ := (ih (profile d G) (cost G)).mpr ⟨G,J,rfl,le_rfl⟩
          exact Or.inr ⟨profile d G,c,i,C,by rwa [profile_add _ J] at E,
            by rw [cost_add J] at L; omega⟩

def solve {s} (m q D : ℕ) (H : Finset ℕ) (d : Profile s) : Option ℕ :=
  best (labels (rows d H (min m (D/2+s+q))) d)

theorem solve_bounded {s m q D} {H : Finset ℕ} {d : Profile s}
    (Q : H.card ≤ q) (T : ∀ i, d i ≤ D) (b : ℕ) :
    (∃ c, solve m q D H d = some c ∧ c ≤ b) ↔
      ∃ F, Valid m H d F ∧ cost F ≤ b := by
  let n := min m (D/2+s+q)
  change (∃ c, best (labels (rows d H n) d) = some c ∧ c ≤ b) ↔ _
  have A : (∃ c, best (labels (rows d H n) d) = some c ∧ c ≤ b) ↔
      Hit (rows d H n) d b := by
    constructor
    · rintro ⟨c,E,L⟩
      exact ⟨c,(mem_labels _ _ _).mp (best_member _ _ E),L⟩
    · rintro ⟨c,M,L⟩
      have Y := (mem_labels _ _ _).mpr M
      cases B : best (labels (rows d H n) d) with
      | none =>
        have C := (best_none_iff _).mp B
        simp [C] at Y
      | some k =>
        exact ⟨k,rfl,(best_le _ _ _ B Y).trans L⟩
  rw [A,rows_hit]
  constructor
  · rintro ⟨F,A,E,L⟩
    refine ⟨F,⟨?_,?_,A.sep⟩,L⟩
    · intro i r R
      exact ⟨(A.usable i r R).1.trans_le (Nat.min_le_left _ _),(A.usable i r R).2⟩
    · intro i
      have Z := congrFun E i
      change min (d i) (mass (F i)) = d i at Z
      exact Z.symm.le.trans (Nat.min_le_right _ _)
  · rintro ⟨F,A,L⟩
    obtain ⟨G,V,M,U⟩ := has_minimum_in_band T ⟨F,A⟩
    refine ⟨G,⟨?_,V.sep⟩,funext fun i => Nat.min_eq_left (V.cover i),(M F A).trans L⟩
    intro i r R
    exact ⟨(U i r R).trans_le (min_le_min le_rfl (by omega)),(V.usable i r R).2⟩

theorem solve_exact {s m q D} {H : Finset ℕ} {d : Profile s}
    (Q : H.card ≤ q) (T : ∀ i, d i ≤ D) (c : ℕ) :
    solve m q D H d = some c ↔
      ∃ F, Valid m H d F ∧ cost F = c ∧ ∀ G, Valid m H d G → c ≤ cost G := by
  constructor
  · intro E
    obtain ⟨F,V,L⟩ := (solve_bounded Q T c).mp ⟨c,E,le_rfl⟩
    have O (G) (J : Valid m H d G) : c ≤ cost G := by
      obtain ⟨k,K,N⟩ := (solve_bounded Q T (cost G)).mpr ⟨G,J,le_rfl⟩
      rw [E] at K
      exact (Option.some.inj K) ▸ N
    exact ⟨F,V,Nat.le_antisymm L (O _ V),O⟩
  · rintro ⟨F,V,E,O⟩
    obtain ⟨k,K,N⟩ := (solve_bounded Q T c).mpr ⟨F,V,E.le⟩
    obtain ⟨G,J,L⟩ := (solve_bounded Q T k).mp ⟨k,K,le_rfl⟩
    have Z := (O G J).trans L
    rwa [Nat.le_antisymm N Z] at K

#print axioms rows_hit
#print axioms solve_bounded
#print axioms solve_exact

end BurningBand
