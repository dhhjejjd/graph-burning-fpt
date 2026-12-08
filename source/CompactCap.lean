import CompactRaw

namespace BurningVerified.Volume

/-- Admission control rather than eviction: when full, do not remember an
    additional negative answer. Rejecting insertion never prunes a branch. -/
def storeCompact {n : ℕ} (cap : ℕ) (key : CompactKey n) (C : CompactCache n) : CompactCache n :=
  if C.length<cap then key::C else C

def ScopedGood {n : ℕ} (root : List (TaggedRow n)) (C : CompactCache n) : Prop :=
  ∀ rows U,rows <:+ root → (rows.length,U)∈C → residualSearch rows U=none

def CacheBound {n : ℕ} (root : List (TaggedRow n)) (cap : ℕ) (C : CompactCache n) : Prop :=
  C.length≤cap ∧ ScopedGood root C

theorem storeCompact_valid {n : ℕ} (cap : ℕ) (root rows : List (TaggedRow n))
    (R : rows <:+ root) (U : Finset (Fin n)) (C : CompactCache n) (V : CacheBound root cap C)
    (F : residualSearch rows U=none) : CacheBound root cap (storeCompact cap (rows.length,U) C) := by
  by_cases S : C.length<cap
  · simp only [storeCompact,if_pos S]
    refine ⟨Nat.succ_le_of_lt S,?_⟩
    intro tail Y T M
    rcases List.mem_cons.mp M with M|M
    · have L : tail.length=rows.length := congrArg Prod.fst M
      have E : Y=U := congrArg Prod.snd M
      rwa [sameLength_suffix_eq root tail rows T R L,E]
    · exact V.2 tail Y T M
  · simpa [storeCompact,S] using V

theorem compactScan_bound {n : ℕ} {α β : Type} (f : α→CompactCache n→CompactResult n β)
    (g : α→Option β×ℕ) (root : List (TaggedRow n)) (cap : ℕ)
    (xs : List α) (C : CompactCache n) (V : CacheBound root cap C)
    (H : ∀ x∈xs,∀ D,CacheBound root cap D →
      (f x D).answer=(g x).1 ∧ (f x D).nodes≤(g x).2 ∧ CacheBound root cap (f x D).cache) :
    (compactScan f xs C).answer=(measuredFirst g xs).1 ∧
      (compactScan f xs C).nodes≤(measuredFirst g xs).2 ∧
      CacheBound root cap (compactScan f xs C).cache := by
  induction xs generalizing C with
  | nil => exact ⟨rfl,le_rfl,V⟩
  | cons x xs I =>
    obtain ⟨A,B,G⟩ := H x (by simp) C V
    cases E : (g x).1 with
    | none =>
      have F : (f x C).answer=none := A.trans E
      obtain ⟨J,K,L⟩ := I (f x C).cache G (fun y Y => H y (by simp [Y]))
      simp only [compactScan,measuredFirst,E,F]
      exact ⟨J,Nat.add_le_add B K,L⟩
    | some b =>
      have F : (f x C).answer=some b := A.trans E
      simp only [compactScan,measuredFirst,E,F]
      exact ⟨True.intro,B,G⟩

def compactCapped {n : ℕ} (cut : ResidualCut n) (cap : ℕ) :
    List (TaggedRow n) → ℕ → Finset (Fin n) → CompactCache n → CompactResult n (List (Fin n))
  | [],_,U,C => ⟨if U=∅ then some [] else none,1,C⟩
  | row::rows,d,U,C =>
    if (d,U)∈C then ⟨none,1,C⟩
    else if cut (row::rows) U then ⟨none,1,storeCompact cap (d,U) C⟩
    else
      let S := compactScan (fun c D =>
        let R := compactCapped cut cap rows (d-1) (U\c.2) D
        ⟨R.answer.map (c.1::·),R.nodes,R.cache⟩) row C
      ⟨S.answer,1+S.nodes,if S.answer.isNone then storeCompact cap (d,U) S.cache else S.cache⟩

theorem compactCapped_valid {n : ℕ} (cut : ResidualCut n) (S : SafeCut cut) (cap : ℕ)
    (root rows : List (TaggedRow n)) (R : rows <:+ root) (U : Finset (Fin n))
    (C : CompactCache n) (V : CacheBound root cap C) :
    let M := compactCapped cut cap rows rows.length U C
    M.answer=(residualPruned cut rows U).1 ∧ M.nodes≤(residualPruned cut rows U).2 ∧
      CacheBound root cap M.cache := by
  induction rows generalizing U C with
  | nil => exact ⟨rfl,le_rfl,V⟩
  | cons row rows I =>
    have Rtail : rows <:+ root := (List.suffix_cons row rows).trans R
    by_cases H : ((row::rows).length,U)∈C
    · rw [compactCapped,if_pos H]
      exact ⟨((residualPruned_eq cut S _ _).trans (V.2 _ _ R H)).symm,
        residualPruned_positive _ _ _,V⟩
    · by_cases T : cut (row::rows) U=true
      · rw [compactCapped,if_neg H,if_pos T,residualPruned,if_pos T]
        exact ⟨rfl,le_rfl,storeCompact_valid cap root (row::rows) R U C V (S _ _ T)⟩
      · rw [compactCapped,if_neg H,if_neg T,residualPruned,if_neg T]
        simp only [List.length_cons,Nat.add_sub_cancel]
        let f := fun (a : Fin n × Finset (Fin n)) D =>
          let M := compactCapped cut cap rows rows.length (U\a.2) D
          (⟨M.answer.map (a.1::·),M.nodes,M.cache⟩ : CompactResult n (List (Fin n)))
        let g := fun a : Fin n × Finset (Fin n) =>
          let M := residualPruned cut rows (U\a.2)
          (M.1.map (a.1::·),M.2)
        have ⟨P,Q,V'⟩ := compactScan_bound f g root cap row C V (fun a _ D DOK => by
          obtain ⟨X,Y,Z⟩ := I Rtail (U\a.2) D DOK
          exact ⟨congrArg (Option.map (a.1::·)) X,Y,Z⟩)
        refine ⟨P,Nat.add_le_add_left Q 1,?_⟩
        change CacheBound root cap (if (compactScan f row C).answer.isNone then
          storeCompact cap ((row::rows).length,U) (compactScan f row C).cache
          else (compactScan f row C).cache)
        cases E : (compactScan f row C).answer with
        | some xs => simpa [E] using V'
        | none =>
          have J : (residualPruned cut (row::rows) U).1=none := by
            rw [residualPruned,if_neg T]
            exact P.symm.trans E
          have B : residualSearch (row::rows) U=none :=
            (residualPruned_eq cut S _ _).symm.trans J
          simpa [E] using storeCompact_valid cap root (row::rows) R U _ V' B

def compactCappedRoot {n : ℕ} (cut : ResidualCut n) (cap : ℕ)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) : CompactResult n (List (Fin n)) :=
  compactCapped cut cap rows rows.length U []

theorem compactCappedRoot_report {n : ℕ} (cut : ResidualCut n) (S : SafeCut cut) (cap : ℕ)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    let R := compactCappedRoot cut cap rows U
    R.answer=residualSearch rows U ∧ R.nodes≤(residualPruned cut rows U).2 ∧ R.cache.length≤cap := by
  have ⟨E,N,T⟩ := compactCapped_valid cut S cap rows rows (by exact ⟨[],rfl⟩) U []
    (by simp [CacheBound,ScopedGood])
  exact ⟨E.trans (residualPruned_eq cut S _ _),N,T.1⟩

#print axioms compactCapped_valid
#print axioms compactCappedRoot_report
end BurningVerified.Volume
