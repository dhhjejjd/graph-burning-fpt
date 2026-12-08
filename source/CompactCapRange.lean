import CompactCapMonotone

namespace BurningVerified.Volume

theorem compactScan_nil_state {n : ℕ} {α β : Type}
    (f : α→CompactCache n→CompactResult n β) (g : α→Option β×ℕ) (xs : List α)
    (H : ∀ a∈xs,f a []=⟨(g a).1,(g a).2,[]⟩) :
    compactScan f xs []=⟨(measuredFirst g xs).1,(measuredFirst g xs).2,[]⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs I =>
    have R := H a (by simp)
    have S := I (fun x X => H x (by simp [X]))
    cases E : (g a).1 <;> simp [compactScan,measuredFirst,R,S,E]

/-- With capacity zero there are no cache hits. The precise comparator
    is the pruned search, not the unpruned search or the zero-node quota. -/
theorem compactCapped_zero {n : ℕ} (cut : ResidualCut n) (rows : List (TaggedRow n))
    (d : ℕ) (U : Finset (Fin n)) :
    compactCapped cut 0 rows d U []=⟨(residualPruned cut rows U).1,(residualPruned cut rows U).2,[]⟩ := by
  induction rows generalizing d U with
  | nil => rfl
  | cons row rows I =>
    by_cases T : cut (row::rows) U=true
    · simp [compactCapped,residualPruned,T,storeCompact]
    · simp only [compactCapped,residualPruned,List.not_mem_nil,if_false,if_neg T]
      let f := fun (a : Fin n × Finset (Fin n)) D =>
        let R := compactCapped cut 0 rows (d-1) (U\a.2) D
        (⟨R.answer.map (a.1::·),R.nodes,R.cache⟩ : CompactResult n (List (Fin n)))
      let g := fun a : Fin n × Finset (Fin n) =>
        let R := residualPruned cut rows (U\a.2)
        (R.1.map (a.1::·),R.2)
      have Q : compactScan f row []=⟨(measuredFirst g row).1,(measuredFirst g row).2,[]⟩ :=
        compactScan_nil_state f g row (fun a _ => by simp [f,g,I])
      change
        (⟨(compactScan f row []).answer,1+(compactScan f row []).nodes,
          if (compactScan f row []).answer.isNone then storeCompact 0 (d,U) (compactScan f row []).cache
          else (compactScan f row []).cache⟩ : CompactResult n (List (Fin n))) =
        ⟨(measuredFirst g row).1,1+(measuredFirst g row).2,[]⟩
      rw [Q]
      simp [storeCompact]

theorem compactCappedRoot_node_range {n : ℕ} (cut : ResidualCut n) (P : SafeCut cut)
    (cap : ℕ) (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    (compactMemoRoot cut rows U).nodes≤(compactCappedRoot cut cap rows U).nodes ∧
      (compactCappedRoot cut cap rows U).nodes≤(residualPruned cut rows U).2 := by
  let b := cap+(compactMemoRoot cut rows U).cache.length
  have T := (compactCappedRoot_exact_threshold cut P b rows U).mpr (Nat.le_add_left _ _)
  have L := compactCappedRoot_nodes_mono cut P cap b (Nat.le_add_right _ _) rows U
  rw [T] at L
  have Z := compactCappedRoot_nodes_mono cut P 0 cap (Nat.zero_le _) rows U
  have Q : (compactCappedRoot cut 0 rows U).nodes=(residualPruned cut rows U).2 :=
    congrArg CompactResult.nodes (compactCapped_zero cut rows rows.length U)
  exact ⟨L,Z.trans_eq Q⟩

#print axioms compactCapped_zero
#print axioms compactCappedRoot_node_range
end BurningVerified.Volume
