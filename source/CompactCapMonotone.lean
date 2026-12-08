import CompactCapExact

namespace BurningVerified.Volume

/-- Before the smaller cache fills, both cache lists are still identical.
    Afterwards the smaller one is a fixed subset of the larger one. -/
def CapCoupled {n : ℕ} (a : ℕ) (C D : CompactCache n) : Prop :=
  C ⊆ D ∧ (C.length<a → C=D)

theorem CapCoupled.store {n a b : ℕ} {C D : CompactCache n} (E : CapCoupled a C D)
    (H : a≤b) (key : CompactKey n) :
    CapCoupled a (storeCompact a key C) (storeCompact b key D) := by
  by_cases Z : C.length<a
  · have Q := E.2 Z
    subst D
    rw [storeCompact,if_pos Z,storeCompact,if_pos (Z.trans_le H)]
    exact ⟨fun _ M => M,fun _ => rfl⟩
  · rw [storeCompact,if_neg Z]
    refine ⟨?_,fun R => (Z R).elim⟩
    intro x X
    unfold storeCompact
    split
    · exact List.mem_cons_of_mem _ (E.1 X)
    · exact E.1 X

theorem compactScan_cache_fixed {n : ℕ} {α β : Type}
    (f : α→CompactCache n→CompactResult n β) (xs : List α) (C : CompactCache n)
    (H : ∀ a∈xs,(f a C).cache=C) : (compactScan f xs C).cache=C := by
  induction xs with
  | nil => rfl
  | cons a xs I =>
    have E := H a (by simp)
    cases T : (f a C).answer with
    | some b => simpa [compactScan,T] using E
    | none => simpa [compactScan,T,E] using I (fun x X => H x (by simp [X]))

theorem compactCapped_cache_full {n : ℕ} (cut : ResidualCut n) (cap : ℕ)
    (rows : List (TaggedRow n)) (d : ℕ) (U : Finset (Fin n)) (C : CompactCache n)
    (F : cap≤C.length) : (compactCapped cut cap rows d U C).cache=C := by
  induction rows generalizing d U with
  | nil => rfl
  | cons row rows I =>
    by_cases M : (d,U)∈C
    · simp [compactCapped,M]
    · by_cases T : cut (row::rows) U=true
      · simp [compactCapped,M,T,storeCompact,not_lt_of_ge F]
      · simp only [compactCapped,if_neg M,if_neg T]
        let f := fun (a : Fin n × Finset (Fin n)) D =>
          let R := compactCapped cut cap rows (d-1) (U\a.2) D
          (⟨R.answer.map (a.1::·),R.nodes,R.cache⟩ : CompactResult n (List (Fin n)))
        have E : (compactScan f row C).cache=C :=
          compactScan_cache_fixed f row C (fun a _ => I (d-1) (U\a.2))
        change (if (compactScan f row C).answer.isNone
          then storeCompact cap (d,U) (compactScan f row C).cache
          else (compactScan f row C).cache)=C
        rw [E]
        simp [storeCompact,not_lt_of_ge F]

theorem compactCapped_positive {n : ℕ} (cut : ResidualCut n) (cap : ℕ)
    (rows : List (TaggedRow n)) (d : ℕ) (U : Finset (Fin n)) (C : CompactCache n) :
    1≤(compactCapped cut cap rows d U C).nodes := by
  cases rows with
  | nil => exact le_rfl
  | cons row rows =>
    by_cases E : (d,U)∈C
    · simp [compactCapped,E]
    · by_cases Q : cut (row::rows) U=true <;> simp [compactCapped,E,Q]

theorem compactScan_cap_mono {n : ℕ} {α β : Type} (root : List (TaggedRow n)) (a b : ℕ)
    (f g : α→CompactCache n→CompactResult n β) (xs : List α)
    (C D : CompactCache n) (I : CacheBound root a C) (J : CacheBound root b D)
    (R : CapCoupled a C D)
    (H : ∀ x∈xs,∀ P Q,CacheBound root a P → CacheBound root b Q → CapCoupled a P Q →
      (f x P).answer=(g x Q).answer ∧ (g x Q).nodes≤(f x P).nodes ∧
        CapCoupled a (f x P).cache (g x Q).cache ∧
        CacheBound root a (f x P).cache ∧ CacheBound root b (g x Q).cache) :
    (compactScan f xs C).answer=(compactScan g xs D).answer ∧
      (compactScan g xs D).nodes≤(compactScan f xs C).nodes ∧
      CapCoupled a (compactScan f xs C).cache (compactScan g xs D).cache := by
  induction xs generalizing C D with
  | nil => exact ⟨rfl,le_rfl,R⟩
  | cons x xs IH =>
    obtain ⟨E,L,K,F,G⟩ := H x (by simp) C D I J R
    cases T : (g x D).answer with
    | some v =>
      simp only [compactScan,T,E]
      exact ⟨True.intro,L,K⟩
    | none =>
      have P : (f x C).answer=none := E.trans T
      obtain ⟨U,V,W⟩ := IH (f x C).cache (g x D).cache F G K (fun y Y => H y (by simp [Y]))
      simp only [compactScan,T,P]
      exact ⟨U,Nat.add_le_add L V,W⟩

theorem compactCapped_mono {n : ℕ} (cut : ResidualCut n) (P : SafeCut cut)
    (a b : ℕ) (AB : a≤b) (root rows : List (TaggedRow n)) (R : rows <:+ root)
    (U : Finset (Fin n)) (C D : CompactCache n)
    (I : CacheBound root a C) (J : CacheBound root b D) (K : CapCoupled a C D) :
    let X := compactCapped cut a rows rows.length U C
    let Y := compactCapped cut b rows rows.length U D
    X.answer=Y.answer ∧ Y.nodes≤X.nodes ∧ CapCoupled a X.cache Y.cache := by
  induction rows generalizing U C D with
  | nil => exact ⟨rfl,le_rfl,K⟩
  | cons row rows IH =>
    let q : CompactKey n := ((row::rows).length,U)
    have Rt : rows <:+ root := (List.suffix_cons row rows).trans R
    by_cases HC : q∈C
    · have HD : q∈D := K.1 HC
      rw [compactCapped,if_pos HC,compactCapped,if_pos HD]
      exact ⟨rfl,le_rfl,K⟩
    · by_cases HD : q∈D
      · have Full : a≤C.length := by
          exact Nat.le_of_not_gt (fun F => HC ((K.2 F).symm ▸ HD))
        have FC := compactCapped_cache_full cut a (row::rows) (row::rows).length U C Full
        have X := compactCapped_valid cut P a root (row::rows) R U C I
        have F : residualSearch (row::rows) U=none := J.2 _ _ R HD
        have XC : (compactCapped cut a (row::rows) (row::rows).length U C).answer=none :=
          X.1.trans ((residualPruned_eq cut P (row::rows) U).trans F)
        have CP := compactCapped_positive cut a (row::rows) (row::rows).length U C
        change (compactCapped cut a (row::rows) (row::rows).length U C).answer =
          (compactCapped cut b (row::rows) (row::rows).length U D).answer ∧
          (compactCapped cut b (row::rows) (row::rows).length U D).nodes ≤
            (compactCapped cut a (row::rows) (row::rows).length U C).nodes ∧
          CapCoupled a (compactCapped cut a (row::rows) (row::rows).length U C).cache
            (compactCapped cut b (row::rows) (row::rows).length U D).cache
        rw [show compactCapped cut b (row::rows) (row::rows).length U D=⟨none,1,D⟩ from
          by rw [compactCapped,if_pos HD],FC]
        exact ⟨XC,CP,K⟩
      · by_cases T : cut (row::rows) U=true
        · rw [compactCapped,if_neg HC,if_pos T,compactCapped,if_neg HD,if_pos T]
          exact ⟨rfl,le_rfl,K.store AB q⟩
        · rw [compactCapped,if_neg HC,if_neg T,compactCapped,if_neg HD,if_neg T]
          simp only [List.length_cons,Nat.add_sub_cancel]
          let f := fun (c : Fin n × Finset (Fin n)) D =>
            let M := compactCapped cut a rows rows.length (U\c.2) D
            (⟨M.answer.map (c.1::·),M.nodes,M.cache⟩ : CompactResult n (List (Fin n)))
          let g := fun (c : Fin n × Finset (Fin n)) D =>
            let M := compactCapped cut b rows rows.length (U\c.2) D
            (⟨M.answer.map (c.1::·),M.nodes,M.cache⟩ : CompactResult n (List (Fin n)))
          have ⟨E,L,W⟩ := compactScan_cap_mono root a b f g row C D I J K
            (fun c _ S T WS WT RST => by
              obtain ⟨E,L,W⟩ := IH Rt (U\c.2) S T WS WT RST
              have V := compactCapped_valid cut P a root rows Rt (U\c.2) S WS
              have X := compactCapped_valid cut P b root rows Rt (U\c.2) T WT
              exact ⟨congrArg (Option.map (c.1::·)) E,L,W,V.2.2,X.2.2⟩)
          refine ⟨E,Nat.add_le_add_left L 1,?_⟩
          change CapCoupled a
            (if (compactScan f row C).answer.isNone then storeCompact a q (compactScan f row C).cache
             else (compactScan f row C).cache)
            (if (compactScan g row D).answer.isNone then storeCompact b q (compactScan g row D).cache
             else (compactScan g row D).cache)
          rw [E]
          split
          · exact W.store AB q
          · exact W

theorem compactCappedRoot_nodes_mono {n : ℕ} (cut : ResidualCut n) (P : SafeCut cut)
    (a b : ℕ) (AB : a≤b) (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    (compactCappedRoot cut b rows U).nodes≤(compactCappedRoot cut a rows U).nodes :=
  (compactCapped_mono cut P a b AB rows rows (by exact ⟨[],rfl⟩) U [] []
    (by simp [CacheBound,ScopedGood]) (by simp [CacheBound,ScopedGood])
    (by simp [CapCoupled])).2.1

#print axioms compactCapped_cache_full
#print axioms compactCapped_mono
#print axioms compactCappedRoot_nodes_mono
end BurningVerified.Volume
