import CompactMemoSpace

namespace BurningVerified.Volume

/-- Inspect keys in list order. Check the integer depth before invoking
    equality on the remaining vertex sets. -/
def lookupProbe {n : ℕ} (query : CompactKey n) :
    CompactCache n → Bool × ℕ × ℕ
  | [] => (false,0,0)
  | key::keys =>
    if query.1=key.1 then
      if query.2=key.2 then (true,1,1)
      else let p := lookupProbe query keys; (p.1,1+p.2.1,1+p.2.2)
    else let p := lookupProbe query keys; (p.1,1+p.2.1,p.2.2)

theorem lookupProbe_valid {n : ℕ} (query : CompactKey n) (C : CompactCache n) :
    let p := lookupProbe query C
    p.1=decide (query∈C) ∧ p.2.2≤p.2.1 ∧ p.2.1≤C.length := by
  induction C with
  | nil => simp [lookupProbe]
  | cons a as I =>
    have ⟨P,Q,R⟩ := I
    by_cases H : query.1=a.1
    · by_cases E : query.2=a.2
      · have J := Prod.ext H E
        simp [lookupProbe,H,E,J]
      · have J : query≠a := fun D => E (congrArg Prod.snd D)
        simp only [lookupProbe,if_pos H,if_neg E,List.mem_cons,J,false_or,List.length_cons]
        exact ⟨P,by omega,by omega⟩
    · have J : query≠a := fun D => H (congrArg Prod.fst D)
      simp only [lookupProbe,if_neg H,List.mem_cons,J,false_or,List.length_cons]
      exact ⟨P,by omega,by omega⟩

structure CompactMeter (n : ℕ) (β : Type) where
  run : CompactResult n β
  queries : ℕ
  depthTests : ℕ
  setTests : ℕ

def meterScan {n : ℕ} {α β : Type} (f : α→CompactCache n→CompactMeter n β) :
    List α→CompactCache n→CompactMeter n β
  | [],C => ⟨⟨none,0,C⟩,0,0,0⟩
  | a::as,C =>
    let R := f a C
    match R.run.answer with
    | some _ => R
    | none =>
      let S := meterScan f as R.run.cache
      ⟨⟨S.run.answer,R.run.nodes+S.run.nodes,S.run.cache⟩,
        R.queries+S.queries,R.depthTests+S.depthTests,R.setTests+S.setTests⟩

theorem meterScan_projection {n : ℕ} {α β : Type}
    (f : α→CompactCache n→CompactMeter n β) (g : α→CompactCache n→CompactResult n β)
    (xs : List α) (C : CompactCache n) (H : ∀ a∈xs,∀ D,(f a D).run=g a D) :
    (meterScan f xs C).run=compactScan g xs C := by
  induction xs generalizing C with
  | nil => rfl
  | cons a as I =>
    have A := H a (by simp) C
    cases E : (g a C).answer with
    | some b => simpa [meterScan,compactScan,A,E] using A
    | none =>
      have B := I (g a C).cache (fun x X => H x (by simp [X]))
      simp [meterScan,compactScan,A,E,B]

theorem meterScan_bounds {n : ℕ} {α β : Type} (f : α→CompactCache n→CompactMeter n β)
    (xs : List α) (C : CompactCache n)
    (H : ∀ a∈xs,∀ D,(f a D).setTests≤(f a D).depthTests ∧
      (f a D).queries≤(f a D).run.nodes) :
    (meterScan f xs C).setTests≤(meterScan f xs C).depthTests ∧
      (meterScan f xs C).queries≤(meterScan f xs C).run.nodes := by
  induction xs generalizing C with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons a as I =>
    obtain ⟨A,B⟩ := H a (by simp) C
    cases T : (f a C).run.answer with
    | some b =>
      simp only [meterScan,T]
      exact ⟨A,B⟩
    | none =>
      obtain ⟨V,W⟩ := I (f a C).run.cache (fun x X => H x (by simp [X]))
      simp only [meterScan,T]
      exact ⟨Nat.add_le_add A V,Nat.add_le_add B W⟩

/-- Optional diagnostic; it uses the explicit short-circuiting lookup and
    counts calls rather than amortized time, memory bytes or Lean reductions. -/
def meteredCompact {n : ℕ} (cut : ResidualCut n) :
    List (TaggedRow n) → ℕ → Finset (Fin n) → CompactCache n → CompactMeter n (List (Fin n))
  | [],_,U,C => ⟨⟨if U=∅ then some [] else none,1,C⟩,0,0,0⟩
  | row::rows,d,U,C =>
    let p := lookupProbe (d,U) C
    if p.1 then ⟨⟨none,1,C⟩,1,p.2.1,p.2.2⟩
    else if cut (row::rows) U then ⟨⟨none,1,(d,U)::C⟩,1,p.2.1,p.2.2⟩
    else
      let S := meterScan (fun a D =>
        let R := meteredCompact cut rows (d-1) (U\a.2) D
        {R with run := {R.run with answer := R.run.answer.map (a.1::·)}}) row C
      ⟨⟨S.run.answer,1+S.run.nodes,if S.run.answer.isNone then (d,U)::S.run.cache else S.run.cache⟩,
         1+S.queries,p.2.1+S.depthTests,p.2.2+S.setTests⟩

theorem meteredCompact_projection {n : ℕ} (cut : ResidualCut n) (rows : List (TaggedRow n))
    (d : ℕ) (U : Finset (Fin n)) (C : CompactCache n) :
    (meteredCompact cut rows d U C).run=compactMemo cut rows d U C := by
  induction rows generalizing d U C with
  | nil => rfl
  | cons row rows I =>
    have T := (lookupProbe_valid (d,U) C).1
    by_cases H : (d,U)∈C
    · have Q : (lookupProbe (d,U) C).1=true := by simpa [H] using T
      simp [meteredCompact,compactMemo,H,Q]
    · have Q : (lookupProbe (d,U) C).1=false := by simpa [H] using T
      by_cases E : cut (row::rows) U=true
      · simp [meteredCompact,compactMemo,H,Q,E]
      · simp only [meteredCompact,compactMemo,H,Q,E,Bool.false_eq_true,if_false]
        let f := fun (a : Fin n × Finset (Fin n)) D =>
          let R := meteredCompact cut rows (d-1) (U\a.2) D
          {R with run := {R.run with answer := R.run.answer.map (a.1::·)}}
        let g := fun (a : Fin n × Finset (Fin n)) D =>
          let R := compactMemo cut rows (d-1) (U\a.2) D
          (⟨R.answer.map (a.1::·),R.nodes,R.cache⟩ : CompactResult n (List (Fin n)))
        have J := meterScan_projection f g row C (fun a _ D => by simp [f,g,I])
        change
          (⟨(meterScan f row C).run.answer,1+(meterScan f row C).run.nodes,
            if (meterScan f row C).run.answer.isNone then (d,U)::(meterScan f row C).run.cache
              else (meterScan f row C).run.cache⟩ : CompactResult n (List (Fin n))) =
          ⟨(compactScan g row C).answer,1+(compactScan g row C).nodes,
            if (compactScan g row C).answer.isNone then (d,U)::(compactScan g row C).cache
              else (compactScan g row C).cache⟩
        rw [J]

theorem meteredCompact_bounds {n : ℕ} (cut : ResidualCut n) (rows : List (TaggedRow n))
    (d : ℕ) (U : Finset (Fin n)) (C : CompactCache n) :
    let M := meteredCompact cut rows d U C
    M.setTests≤M.depthTests ∧ M.queries≤M.run.nodes := by
  induction rows generalizing d U C with
  | nil => simp [meteredCompact]
  | cons row rows I =>
    have P := (lookupProbe_valid (d,U) C).2.1
    by_cases Q : (lookupProbe (d,U) C).1=true
    · simp only [meteredCompact,if_pos Q]
      exact ⟨P,le_rfl⟩
    · by_cases E : cut (row::rows) U=true
      · simp only [meteredCompact,if_neg Q,if_pos E]
        exact ⟨P,le_rfl⟩
      · simp only [meteredCompact,if_neg Q,if_neg E]
        let f := fun (a : Fin n × Finset (Fin n)) D =>
          let R := meteredCompact cut rows (d-1) (U\a.2) D
          {R with run := {R.run with answer := R.run.answer.map (a.1::·)}}
        have ⟨B,S⟩ := meterScan_bounds f row C (fun a _ D => I _ _ _)
        exact ⟨Nat.add_le_add P B,Nat.add_le_add_left S 1⟩

#print axioms lookupProbe_valid
#print axioms meteredCompact_projection
#print axioms meteredCompact_bounds
end BurningVerified.Volume
