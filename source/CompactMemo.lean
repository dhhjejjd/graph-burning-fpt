import ResidualMemo

namespace BurningVerified.Volume

abbrev CompactKey (n : ℕ) := ℕ × Finset (Fin n)
abbrev CompactCache (n : ℕ) := List (CompactKey n)

def packCache {n : ℕ} (D : FailureCache n) : CompactCache n :=
  D.map fun z => (z.1.length,z.2)

def ScopedCache {n : ℕ} (root : List (TaggedRow n)) (D : FailureCache n) : Prop :=
  ∀ z∈D,z.1 <:+ root

/-- The same depth identifies the same suffix only inside one fixed root
    table. Residual sets are still stored verbatim. -/
theorem sameLength_suffix_eq {α : Type} (root a b : List α)
    (A : a <:+ root) (B : b <:+ root) (L : a.length=b.length) : a=b := by
  rw [List.suffix_iff_eq_drop.mp A,List.suffix_iff_eq_drop.mp B,L]

theorem pack_mem_iff {n : ℕ} (root rows : List (TaggedRow n))
    (U : Finset (Fin n)) (D : FailureCache n) (R : rows <:+ root) (S : ScopedCache root D) :
    (rows.length,U)∈packCache D ↔ (rows,U)∈D := by
  constructor
  · intro H
    obtain ⟨⟨tail,V⟩,T,E⟩ := List.mem_map.mp H
    have L : tail.length=rows.length := congrArg Prod.fst E
    have Q : V=U := congrArg Prod.snd E
    have Z : tail=rows := sameLength_suffix_eq root tail rows (S _ T) R L
    simpa [Z,Q] using T
  · intro H
    exact List.mem_map_of_mem H

theorem ScopedCache.add {n : ℕ} {root rows : List (TaggedRow n)} {D : FailureCache n}
    (H : ScopedCache root D) (R : rows <:+ root) (U : Finset (Fin n)) :
    ScopedCache root ((rows,U)::D) := by
  intro key K
  rcases List.mem_cons.mp K with rfl|K
  · exact R
  · exact H key K

structure CompactResult (n : ℕ) (β : Type) where
  answer : Option β
  nodes : ℕ
  cache : CompactCache n

def packResult {n : ℕ} {β : Type} (R : MemoResult n β) : CompactResult n β :=
  ⟨R.answer,R.nodes,packCache R.cache⟩

def compactScan {n : ℕ} {α β : Type} (f : α → CompactCache n → CompactResult n β) :
    List α → CompactCache n → CompactResult n β
  | [],C => ⟨none,0,C⟩
  | a::as,C =>
    let R := f a C
    match R.answer with
    | some _ => R
    | none =>
      let S := compactScan f as R.cache
      ⟨S.answer,R.nodes+S.nodes,S.cache⟩

theorem compactScan_reference {n : ℕ} {α β : Type} (root : List (TaggedRow n))
    (f : α → CompactCache n → CompactResult n β) (g : α → FailureCache n → MemoResult n β)
    (xs : List α) (D : FailureCache n) (Scope : ScopedCache root D)
    (H : ∀ a∈xs,∀ C, ScopedCache root C →
      f a (packCache C)=packResult (g a C) ∧ ScopedCache root (g a C).cache) :
    compactScan f xs (packCache D)=packResult (memoScan g xs D) ∧
      ScopedCache root (memoScan g xs D).cache := by
  induction xs generalizing D with
  | nil => exact ⟨rfl,Scope⟩
  | cons a xs I =>
    obtain ⟨A,B⟩ := H a (by simp) D Scope
    cases E : (g a D).answer with
    | some x =>
      simp only [compactScan,memoScan,A,packResult,E]
      exact ⟨True.intro,B⟩
    | none =>
      obtain ⟨P,Q⟩ := I (g a D).cache B (fun y Y => H y (by simp [Y]))
      simp only [compactScan,memoScan,A,packResult,E]
      rw [P]
      exact ⟨rfl,Q⟩

/-- The depth argument is carried down rather than recalculating the
    length at every node. The public entry point supplies its invariant. -/
def compactMemo {n : ℕ} (cut : ResidualCut n) :
    List (TaggedRow n) → ℕ → Finset (Fin n) → CompactCache n → CompactResult n (List (Fin n))
  | [],_,U,C => ⟨if U=∅ then some [] else none,1,C⟩
  | row::rows,depth,U,C =>
    if (depth,U)∈C then ⟨none,1,C⟩
    else if cut (row::rows) U then ⟨none,1,(depth,U)::C⟩
    else
      let S := compactScan (fun c D =>
        let R := compactMemo cut rows (depth-1) (U\c.2) D
        ⟨R.answer.map (c.1::·),R.nodes,R.cache⟩) row C
      ⟨S.answer,1+S.nodes,if S.answer.isNone then (depth,U)::S.cache else S.cache⟩

/-- Simulation retains the exact answer, recursive node count and the
    order of stored failure entries, under the table-local invariant. -/
theorem compactMemo_reference {n : ℕ} (cut : ResidualCut n) (root rows : List (TaggedRow n))
    (R : rows <:+ root) (U : Finset (Fin n)) (C : FailureCache n) (S : ScopedCache root C) :
    compactMemo cut rows rows.length U (packCache C)=packResult (residualMemo cut rows U C) ∧
      ScopedCache root (residualMemo cut rows U C).cache := by
  induction rows generalizing U C with
  | nil => exact ⟨rfl,S⟩
  | cons row rows I =>
    have Rtail : rows <:+ root := (List.suffix_cons row rows).trans R
    have Mem := pack_mem_iff root (row::rows) U C R S
    by_cases M : (row::rows,U)∈C
    · have P := Mem.mpr M
      rw [compactMemo,if_pos P,residualMemo,if_pos M]
      exact ⟨rfl,S⟩
    · have P : ((row::rows).length,U)∉packCache C := fun E => M (Mem.mp E)
      by_cases K : cut (row::rows) U=true
      · rw [compactMemo,if_neg P,if_pos K,residualMemo,if_neg M,if_pos K]
        exact ⟨rfl,ScopedCache.add S R U⟩
      · rw [compactMemo,if_neg P,if_neg K,residualMemo,if_neg M,if_neg K]
        let f := fun (c : Fin n × Finset (Fin n)) D =>
          let F := compactMemo cut rows rows.length (U\c.2) D
          (⟨F.answer.map (c.1::·),F.nodes,F.cache⟩ : CompactResult n (List (Fin n)))
        let g := fun (c : Fin n × Finset (Fin n)) D =>
          let F := residualMemo cut rows (U\c.2) D
          (⟨F.answer.map (c.1::·),F.nodes,F.cache⟩ : MemoResult n (List (Fin n)))
        obtain ⟨A,B⟩ := compactScan_reference root f g row C S (fun c _ D V => by
          obtain ⟨J,K⟩ := I Rtail (U\c.2) D V
          exact ⟨by simp only [f,g,J,packResult],K⟩)
        simp only [List.length_cons,Nat.add_sub_cancel]
        change (let s := compactScan f row (packCache C)
                (⟨s.answer,1+s.nodes,if s.answer.isNone then ((row::rows).length,U)::s.cache else s.cache⟩ :
                  CompactResult n (List (Fin n)))) =
            packResult (let s := memoScan g row C
                (⟨s.answer,1+s.nodes,if s.answer.isNone then (row::rows,U)::s.cache else s.cache⟩ :
                  MemoResult n (List (Fin n)))) ∧
          ScopedCache root (if (memoScan g row C).answer.isNone
            then (row::rows,U)::(memoScan g row C).cache else (memoScan g row C).cache)
        rw [A]
        cases E : (memoScan g row C).answer with
        | none =>
          exact ⟨by simp [packResult,packCache,E],by simpa [E] using ScopedCache.add B R U⟩
        | some xs =>
          exact ⟨by simp [packResult,packCache,E],by simpa [E] using B⟩

def compactMemoRoot {n : ℕ} (cut : ResidualCut n)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) : CompactResult n (List (Fin n)) :=
  compactMemo cut rows rows.length U []

theorem compactMemoRoot_reference {n : ℕ} (cut : ResidualCut n)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    compactMemoRoot cut rows U=packResult (residualMemo cut rows U []) :=
  (compactMemo_reference cut rows rows (by exact ⟨[],rfl⟩) U [] (by simp [ScopedCache])).1

theorem compactMemoRoot_eq {n : ℕ} (cut : ResidualCut n) (H : SafeCut cut)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    (compactMemoRoot cut rows U).answer=residualSearch rows U := by
  rw [compactMemoRoot_reference]
  exact residualMemo_eq cut H rows U

#print axioms pack_mem_iff
#print axioms compactMemo_reference
#print axioms compactMemoRoot_eq
end BurningVerified.Volume
