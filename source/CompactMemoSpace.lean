import CompactMemo
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

namespace BurningVerified.Volume

/-- States are extended, not discarded; any inserted key has a depth in
    the stated range. The range excludes zero because leaves never insert. -/
def CompactFrame {n : ℕ} (ceil : ℕ) (C D : CompactCache n) : Prop :=
  C <:+ D ∧ ∀ key∈D,key∈C ∨ (0<key.1 ∧ key.1≤ceil)

theorem compactFrame_refl {n : ℕ} (ceil : ℕ) (C : CompactCache n) : CompactFrame ceil C C :=
  ⟨⟨[],rfl⟩,fun _ H => Or.inl H⟩

theorem CompactFrame.trans {n : ℕ} {k : ℕ} {A B C : CompactCache n}
    (H : CompactFrame k A B) (J : CompactFrame k B C) : CompactFrame k A C := by
  refine ⟨H.1.trans J.1,?_⟩
  intro x X
  rcases J.2 x X with Y|Y
  · exact H.2 x Y
  · exact Or.inr Y

theorem CompactFrame.weaken {n : ℕ} {k l : ℕ} {C D : CompactCache n}
    (H : CompactFrame k C D) (B : k≤l) : CompactFrame l C D := by
  refine ⟨H.1,?_⟩
  intro x X
  rcases H.2 x X with A|⟨A,T⟩
  · exact Or.inl A
  · exact Or.inr ⟨A,T.trans B⟩

theorem compactFrame_insert {n : ℕ} {k : ℕ} {C : CompactCache n}
    (key : CompactKey n) (H : 0<key.1 ∧ key.1≤k) : CompactFrame k C (key::C) := by
  refine ⟨List.suffix_cons _ _,?_⟩
  intro x X
  rcases List.mem_cons.mp X with rfl|Y
  · exact Or.inr H
  · exact Or.inl Y

theorem compactScan_frame {n : ℕ} {α β : Type} (k : ℕ)
    (f : α → CompactCache n → CompactResult n β) (xs : List α) (C : CompactCache n)
    (N : C.Nodup) (H : ∀ a∈xs,∀ D,D.Nodup →
      CompactFrame k D (f a D).cache ∧ (f a D).cache.Nodup) :
    CompactFrame k C (compactScan f xs C).cache ∧ (compactScan f xs C).cache.Nodup := by
  induction xs generalizing C with
  | nil => exact ⟨compactFrame_refl _ _,N⟩
  | cons a xs I =>
    obtain ⟨E,L⟩ := H a (by simp) C N
    cases T : (f a C).answer with
    | some b => simpa [compactScan,T] using And.intro E L
    | none =>
      obtain ⟨P,Q⟩ := I (f a C).cache L (fun x X => H x (by simp [X]))
      simpa [compactScan,T] using And.intro (E.trans P) Q

/-- An insertion is fresh: the current key missed initially, and the
    recursive children can only insert strictly smaller suffix depths. -/
theorem compactMemo_frame {n : ℕ} (cut : ResidualCut n)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) (C : CompactCache n) (N : C.Nodup) :
    let D := (compactMemo cut rows rows.length U C).cache
    CompactFrame rows.length C D ∧ D.Nodup := by
  induction rows generalizing U C with
  | nil => exact ⟨compactFrame_refl _ _,N⟩
  | cons row rows I =>
    let key : CompactKey n := ((row::rows).length,U)
    have K : 0<key.1 ∧ key.1≤(row::rows).length := ⟨by simp [key],le_rfl⟩
    by_cases M : key∈C
    · rw [compactMemo,if_pos M]
      exact ⟨compactFrame_refl _ _,N⟩
    · by_cases T : cut (row::rows) U=true
      · rw [compactMemo,if_neg M,if_pos T]
        exact ⟨compactFrame_insert key K,List.nodup_cons.mpr ⟨M,N⟩⟩
      · rw [compactMemo,if_neg M,if_neg T]
        simp only [List.length_cons,Nat.add_sub_cancel]
        let f := fun (c : Fin n × Finset (Fin n)) D =>
          let R := compactMemo cut rows rows.length (U\c.2) D
          (⟨R.answer.map (c.1::·),R.nodes,R.cache⟩ : CompactResult n (List (Fin n)))
        let S := compactScan f row C
        have ⟨F,G⟩ := compactScan_frame rows.length f row C N (fun c _ D Z => I _ _ Z)
        have J : CompactFrame rows.length C S.cache := F
        have Q : S.cache.Nodup := G
        have J' := J.weaken (Nat.le_succ _)
        change CompactFrame (row::rows).length C
          (if S.answer.isNone then key::S.cache else S.cache) ∧
          (if S.answer.isNone then key::S.cache else S.cache).Nodup
        cases E : S.answer with
        | some xs => simpa [E] using And.intro J' Q
        | none =>
          have Z : key∉S.cache := by
            intro H
            rcases J.2 key H with X|⟨_,X⟩
            · exact M X
            · exact (Nat.not_succ_le_self rows.length) X
          simpa [E] using
            And.intro (J'.trans (compactFrame_insert (C := S.cache) key K))
              (List.nodup_cons.mpr ⟨Z,Q⟩)

theorem compactMemoRoot_space {n : ℕ} (cut : ResidualCut n)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    (compactMemoRoot cut rows U).cache.length≤rows.length * 2^n := by
  let C := (compactMemoRoot cut rows U).cache
  obtain ⟨F,N⟩ := compactMemo_frame cut rows U [] (by simp)
  have N' : C.Nodup := N
  have F' : CompactFrame rows.length [] C := F
  let carrier : Finset (CompactKey n) :=
    (Finset.Icc 1 rows.length) ×ˢ (Finset.univ : Finset (Fin n)).powerset
  have B : C.toFinset⊆carrier := by
    intro key K
    have H : key∈C := by simpa using K
    rcases F'.2 key H with E|⟨P,Q⟩
    · cases E
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨P,Q⟩,Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
  have K : carrier.card=rows.length*2^n := by
    simp [carrier,Finset.card_product,Finset.card_powerset,Nat.card_Icc]
  calc
    C.length=C.toFinset.card := (List.toFinset_card_of_nodup N').symm
    _≤carrier.card := Finset.card_le_card B
    _=rows.length*2^n := K

#print axioms compactMemo_frame
#print axioms compactMemoRoot_space
end BurningVerified.Volume
