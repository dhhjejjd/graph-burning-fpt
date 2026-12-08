import CompactCap

namespace BurningVerified.Volume

theorem compactScan_cap_agree {n : ℕ} {α β : Type} (cap k : ℕ)
    (f g : α→CompactCache n→CompactResult n β) (xs : List α) (C : CompactCache n)
    (N : C.Nodup)
    (Frame : ∀ a∈xs,∀ D,D.Nodup → CompactFrame k D (g a D).cache ∧ (g a D).cache.Nodup)
    (Agree : ∀ a∈xs,∀ D,D.Nodup → (g a D).cache.length≤cap → f a D=g a D)
    (B : (compactScan g xs C).cache.length≤cap) :
    compactScan f xs C=compactScan g xs C := by
  induction xs generalizing C with
  | nil => rfl
  | cons a xs I =>
    obtain ⟨_,T⟩ := Frame a (by simp) C N
    cases E : (g a C).answer with
    | some w =>
      have U : (g a C).cache.length≤cap := by simpa [compactScan,E] using B
      simp [compactScan,Agree a (by simp) C N U,E]
    | none =>
      have J : (compactScan g xs (g a C).cache).cache.length≤cap := by
        simpa [compactScan,E] using B
      have ⟨P,_⟩ := compactScan_frame k g xs (g a C).cache T (fun x X => Frame x (by simp [X]))
      have U : (g a C).cache.length≤cap := P.1.length_le.trans J
      have Ne := I (g a C).cache T (fun x X => Frame x (by simp [X]))
        (fun x X => Agree x (by simp [X])) J
      simp [compactScan,Agree a (by simp) C N U,E,Ne]

theorem compactCapped_enough {n : ℕ} (cut : ResidualCut n) (cap : ℕ)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) (C : CompactCache n) (N : C.Nodup)
    (B : (compactMemo cut rows rows.length U C).cache.length≤cap) :
    compactCapped cut cap rows rows.length U C=compactMemo cut rows rows.length U C := by
  induction rows generalizing U C with
  | nil => rfl
  | cons row rows I =>
    let key : CompactKey n := ((row::rows).length,U)
    by_cases H : key∈C
    · rw [compactCapped,if_pos H,compactMemo,if_pos H]
    · by_cases T : cut (row::rows) U=true
      · rw [compactMemo,if_neg H,if_pos T] at B
        rw [compactCapped,if_neg H,if_pos T,compactMemo,if_neg H,if_pos T]
        exact congrArg (fun D => (⟨none,1,D⟩ : CompactResult n (List (Fin n))))
          (if_pos (show C.length<cap from B))
      · rw [compactMemo,if_neg H,if_neg T] at B
        rw [compactCapped,if_neg H,if_neg T,compactMemo,if_neg H,if_neg T]
        simp only [List.length_cons,Nat.add_sub_cancel] at B ⊢
        let f := fun (a : Fin n × Finset (Fin n)) D =>
          let S := compactCapped cut cap rows rows.length (U\a.2) D
          (⟨S.answer.map (a.1::·),S.nodes,S.cache⟩ : CompactResult n (List (Fin n)))
        let g := fun (a : Fin n × Finset (Fin n)) D =>
          let S := compactMemo cut rows rows.length (U\a.2) D
          (⟨S.answer.map (a.1::·),S.nodes,S.cache⟩ : CompactResult n (List (Fin n)))
        let Z := compactScan g row C
        change (if Z.answer.isNone then key::Z.cache else Z.cache).length≤cap at B
        have LB : Z.cache.length≤cap := by
          split at B
          · exact (Nat.le_succ _).trans B
          · exact B
        have E := compactScan_cap_agree cap rows.length f g row C N
          (fun a _ D N => compactMemo_frame cut rows (U\a.2) D N)
          (fun a _ D N K => by rw [show f a D=g a D from congrArg
            (fun R : CompactResult n (List (Fin n)) =>
              {R with answer := R.answer.map (a.1::·)}) (I (U\a.2) D N K)]) LB
        change (⟨(compactScan f row C).answer,1+(compactScan f row C).nodes,
          if (compactScan f row C).answer.isNone then storeCompact cap key (compactScan f row C).cache
            else (compactScan f row C).cache⟩ : CompactResult n (List (Fin n))) =
          ⟨Z.answer,1+Z.nodes,if Z.answer.isNone then key::Z.cache else Z.cache⟩
        rw [E]
        change (⟨Z.answer,1+Z.nodes,if Z.answer.isNone then storeCompact cap key Z.cache else Z.cache⟩ :
          CompactResult n (List (Fin n))) =
          ⟨Z.answer,1+Z.nodes,if Z.answer.isNone then key::Z.cache else Z.cache⟩
        split
        · rename_i Y
          rw [if_pos Y] at B
          simp [Y,storeCompact,show Z.cache.length<cap from B]
        · rename_i Y
          simp [Y]

theorem compactCappedRoot_exact_threshold {n : ℕ} (cut : ResidualCut n) (S : SafeCut cut)
    (cap : ℕ) (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    compactCappedRoot cut cap rows U=compactMemoRoot cut rows U ↔
      (compactMemoRoot cut rows U).cache.length≤cap := by
  constructor
  · intro E
    rw [← E]
    exact (compactCappedRoot_report cut S cap rows U).2.2
  · intro B
    exact compactCapped_enough cut cap rows U [] (by simp) B

#print axioms compactCapped_enough
#print axioms compactCappedRoot_exact_threshold
end BurningVerified.Volume
