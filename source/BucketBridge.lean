import BucketSearch
import CompactCapRange

namespace BurningVerified.Volume

def ProbeRun.flat {n : ℕ} {β : Type} (R : ProbeRun (CompactCache n) β) : CompactResult n β :=
  ⟨R.answer,R.nodes,R.cache⟩

theorem probeScan_flat {n : ℕ} {α β : Type}
    (f : α→CompactCache n→ProbeRun (CompactCache n) β)
    (g : α→CompactCache n→CompactResult n β)
    (row : List α) (C : CompactCache n) (P : ∀ a∈row,∀ D,(f a D).flat=g a D) :
    (probeScan f row C).flat=compactScan g row C := by
  induction row generalizing C with
  | nil => rfl
  | cons a row I =>
    have X := P a (by simp) C
    have E : (f a C).answer=(g a C).answer := congrArg CompactResult.answer X
    cases Y : (g a C).answer with
    | some q => simpa only [probeScan,compactScan,Y,E.trans Y] using X
    | none =>
      have K : (f a C).cache=(g a C).cache := congrArg CompactResult.cache X
      have N : (f a C).nodes=(g a C).nodes := congrArg CompactResult.nodes X
      have Z := I (g a C).cache (fun b H => P b (by simp [H]))
      simp only [probeScan,compactScan,E.trans Y,Y,K,N]
      exact congrArg (fun R : CompactResult n β => {R with nodes := (g a C).nodes+R.nodes}) Z

theorem probeSearch_flat {n : ℕ} (cut : ResidualCut n) (cap : ℕ)
    (rows : List (TaggedRow n)) (d : ℕ) (U : Finset (Fin n)) (C : CompactCache n) :
    (probeSearch (flatProbeOps cap) cut rows d U C).flat=compactCapped cut cap rows d U C := by
  induction rows generalizing d U C with
  | nil => rfl
  | cons row rows I =>
    have H : ((flatProbeOps cap).lookup (d,U) C).1=true ↔ (d,U)∈C :=
      localProbe_hit _ _
    by_cases J : (d,U)∈C
    · simp [probeSearch,compactCapped,H.mpr J,J,ProbeRun.flat]
    · have A : ¬((flatProbeOps cap).lookup (d,U) C).1=true := fun X => J (H.mp X)
      by_cases E : cut (row::rows) U=true
      · simp only [probeSearch,compactCapped,if_neg A,if_neg J,if_pos E]; rfl
      · simp only [probeSearch,compactCapped,if_neg A,if_neg J,if_neg E]
        let f := fun (a : Fin n × Finset (Fin n)) D =>
          let R := probeSearch (flatProbeOps cap) cut rows (d-1) (U\a.2) D
          {R with answer := R.answer.map (a.1::·)}
        let g := fun (a : Fin n × Finset (Fin n)) D =>
          let R := compactCapped cut cap rows (d-1) (U\a.2) D
          (⟨R.answer.map (a.1::·),R.nodes,R.cache⟩ : CompactResult n (List (Fin n)))
        have X : (probeScan f row C).flat=compactScan g row C :=
          probeScan_flat f g row C (fun a _ D =>
            congrArg (fun R : CompactResult n (List (Fin n)) =>
              {R with answer := R.answer.map (a.1::·)}) (I (d-1) (U\a.2) D))
        exact congrArg (fun R : CompactResult n (List (Fin n)) => (⟨R.answer,1+R.nodes,
          if R.answer.isNone then storeCompact cap (d,U) R.cache else R.cache⟩ : CompactResult n (List (Fin n)))) X

theorem bucketRoot_reference {n : ℕ} (cut : ResidualCut n) (cap : ℕ) (rows : List (TaggedRow n))
    (U : Finset (Fin n)) :
    let R := bucketRoot cut cap rows U
    let S := compactCappedRoot cut cap rows U
    R.answer=S.answer ∧ R.nodes=S.nodes ∧ BucketRep rows.length R.cache S.cache := by
  have ⟨A,N,Z,_,_,_⟩ := bucketRoot_exact cut cap rows U
  have P := probeSearch_flat cut cap rows rows.length U []
  exact ⟨A.trans (congrArg CompactResult.answer P),N.trans (congrArg CompactResult.nodes P),
    (congrArg CompactResult.cache P) ▸ Z⟩

theorem bucketRoot_report {n : ℕ} (cut : ResidualCut n) (S : SafeCut cut) (cap : ℕ)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    let R := bucketRoot cut cap rows U
    R.answer=residualSearch rows U ∧ R.nodes≤(residualPruned cut rows U).2 ∧ R.cache.count≤cap := by
  have ⟨A,N,B⟩ := bucketRoot_reference cut cap rows U
  have ⟨H,J,K⟩ := compactCappedRoot_report cut S cap rows U
  exact ⟨A.trans H,N.trans_le J,B.2.1.trans_le K⟩

theorem bucketRoot_nodes_mono {n : ℕ} (cut : ResidualCut n) (S : SafeCut cut) (a b : ℕ)
    (H : a≤b) (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    (bucketRoot cut b rows U).nodes≤(bucketRoot cut a rows U).nodes := by
  rw [(bucketRoot_reference cut b rows U).2.1,(bucketRoot_reference cut a rows U).2.1]
  exact compactCappedRoot_nodes_mono cut S a b H rows U

#print axioms probeSearch_flat
#print axioms bucketRoot_reference
#print axioms bucketRoot_report
#print axioms bucketRoot_nodes_mono
end BurningVerified.Volume
