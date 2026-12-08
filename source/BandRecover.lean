import FastBandExec

namespace BurningBand

abbrev Predecessor (s : ℕ) := Row s × Option (Fin s)

def traceEdges {s} (rs : List (Row s)) : List (Predecessor s) :=
  (rs.map fun e => (e,none)) ++
    rs.flatMap fun e => (List.finRange s).map fun i => (e,some i)

def advance {s} (d : Profile s) (r : ℕ) (pr : Predecessor s) : Row s :=
  match pr.2 with
  | none => pr.1
  | some i => (put d pr.1.1 r i,pr.1.2+wt r)

theorem trace_source {s} {rs : List (Row s)} {pr : Predecessor s} (H : pr∈traceEdges rs) :
    pr.1∈rs := by
  rcases List.mem_append.mp H with U|U
  · obtain ⟨e,M,rfl⟩ := List.mem_map.mp U
    exact M
  · obtain ⟨e,M,V⟩ := List.mem_flatMap.mp U
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp V
    exact M

theorem trace_exact {s} (d : Profile s) (r : ℕ) (rs : List (Row s)) :
    (traceEdges rs).map (advance d r) = extend d r rs := by
  unfold traceEdges extend
  simp only [List.map_append,List.map_map,List.map_flatMap,Function.comp_def,advance]
  rw [show (fun e : Row s => e)=id from rfl,List.map_id]

theorem prune_subset_rows {s} (rs : List (Row s)) : prune rs ⊆ rs := by
  intro x H
  obtain ⟨y,_,E⟩ := List.mem_filterMap.mp H
  cases B : best (labels rs y) with
  | none => simp [B] at E
  | some c =>
    simp only [B,Option.map_some,Option.some.injEq] at E
    rw [← E]
    exact (mem_labels _ _ _).mp (best_member _ _ B)

/-- Trace an exact DP row. This recomputes earlier bounded DP layers
    instead of keeping them all live. None is not used as a witness. -/
def traceRows {s} (d : Profile s) (H : Finset ℕ) : ℕ → Row s → Option (Fin s → Finset ℕ)
  | 0,rc => if rc=((fun _ => 0),0) then some (fun _ => ∅) else none
  | n+1,rc =>
    if n ∈ H then traceRows d H n rc else
    match (traceEdges (rows d H n)).find? (fun pr => decide (advance d n pr=rc)) with
    | none => none
    | some pr =>
      (traceRows d H n pr.1).map fun F =>
        match pr.2 with
        | none => F
        | some i => add F n i

theorem traceRows_returns {s} (d : Profile s) (H : Finset ℕ) (n : ℕ) (x : Row s)
    (X : x∈rows d H n) : ∃ F, traceRows d H n x=some F := by
  induction n generalizing x with
  | zero =>
    simp only [rows,List.mem_singleton] at X
    subst x
    exact ⟨fun _ => ∅,by simp [traceRows]⟩
  | succ n ih =>
    by_cases N : n ∈ H
    · rw [traceRows,if_pos N]
      exact ih _ (by simpa [rows,N] using X)
    · rw [traceRows,if_neg N]
      have V : x∈extend d n (rows d H n) := prune_subset_rows _
        (by simpa [rows,N] using X)
      rw [← trace_exact] at V
      obtain ⟨pr,M,E⟩ := List.mem_map.mp V
      have F : ((traceEdges (rows d H n)).find? (fun pr => decide (advance d n pr=x))).isSome :=
        by rw [List.isSome_find?]; exact List.any_eq_true.mpr ⟨pr,M,by simp [E]⟩
      obtain ⟨got,G⟩ := Option.isSome_iff_exists.mp F
      obtain ⟨prev,P⟩ := ih _ (trace_source (List.mem_of_find?_eq_some G))
      rw [G]
      dsimp only
      rw [P]
      exact ⟨_,rfl⟩

theorem traceRows_correct {s} (d : Profile s) (H : Finset ℕ) (n : ℕ) (x : Row s)
    (F : Fin s→Finset ℕ) (X : traceRows d H n x=some F) :
    Partial n H F ∧ profile d F=x.1 ∧ cost F=x.2 := by
  induction n generalizing x F with
  | zero =>
    by_cases Q : x=((fun _ => 0),0)
    · subst x
      simp [traceRows] at X
      subst F
      exact ⟨⟨by simp,by simp⟩,by funext i; simp [profile,mass],by simp [cost,mass]⟩
    · simp [traceRows,Q] at X
  | succ n ih =>
    by_cases N : n ∈ H
    · rw [traceRows,if_pos N] at X
      obtain ⟨A,E,C⟩ := ih _ _ X
      exact ⟨A.skip,E,C⟩
    · rw [traceRows,if_neg N] at X
      cases M : (traceEdges (rows d H n)).find? (fun pr => decide (advance d n pr=x)) with
      | none => rw [M] at X; contradiction
      | some got =>
        have J : advance d n got=x := by
          have Good := List.find?_some M
          simpa only [decide_eq_true_eq] using Good
        rw [M] at X
        dsimp only at X
        cases R : traceRows d H n got.1 with
        | none => rw [R] at X; contradiction
        | some fr =>
          rw [R] at X
          have E := Option.some.inj X
          subst F
          obtain ⟨A,B,C⟩ := ih _ _ R
          rw [← J]
          cases L : got.2 with
          | none => exact ⟨A.skip,by simpa [advance,L] using B,by simpa [advance,L] using C⟩
          | some i =>
            simp only [L,advance]
            exact ⟨A.add N i,by rw [profile_add d A,B],by rw [cost_add A,C]⟩

def witness {s} (m q D : ℕ) (H : Finset ℕ) (d : Profile s) : Option (ℕ × (Fin s→Finset ℕ)) :=
  (solve m q D H d).bind fun fee =>
    (traceRows d H (min m (D/2+s+q)) (d,fee)).map fun F => (fee,F)

theorem witness_returns {s} (m q D : ℕ) (H : Finset ℕ) (d : Profile s)
    {fee} (E : solve m q D H d=some fee) : ∃ F, witness m q D H d=some (fee,F) := by
  have M := (mem_labels _ _ _).mp (best_member _ _ E)
  obtain ⟨F,V⟩ := traceRows_returns _ _ _ _ M
  exact ⟨F,by simp [witness,E,V]⟩

theorem witness_correct {s m q D} {d : Profile s} {H : Finset ℕ} {fee : ℕ} {F : Fin s→Finset ℕ}
    (E : witness m q D H d=some (fee,F)) :
    solve m q D H d=some fee ∧ Valid m H d F ∧ cost F=fee := by
  unfold witness at E
  cases V : solve m q D H d with
  | none => simp [V] at E
  | some v =>
    rw [V] at E
    cases K : traceRows d H (min m (D/2+s+q)) (d,v) with
    | none => simp [K] at E
    | some fr =>
      simp only [Option.bind_some,K,Option.map_some,Option.some.injEq,Prod.mk.injEq] at E
      obtain ⟨rfl,rfl⟩ := E
      obtain ⟨A,B,C⟩ := traceRows_correct _ _ _ _ _ K
      refine ⟨rfl,⟨?_,?_,A.sep⟩,C⟩
      · intro i r R
        exact ⟨(A.usable i r R).1.trans_le (Nat.min_le_left _ _),(A.usable i r R).2⟩
      · intro i
        have H := congrFun B i
        change min (d i) (mass (fr i)) = d i at H
        exact H.symm.le.trans (Nat.min_le_right _ _)

#print axioms traceRows_returns
#print axioms traceRows_correct
#print axioms witness_returns
#print axioms witness_correct
end BurningBand
